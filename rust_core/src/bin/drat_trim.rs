#![forbid(unsafe_code)]

use openclose_rust_core::cnf::{parse_dimacs_cnf_file, MAX_ALLOWED_VARS};
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::process;

#[derive(Debug, Clone)]
enum ProofStep {
    Add(Vec<i32>),
    Del(Vec<i32>),
}

/// Detect whether proof bytes are binary DRAT (`0x61` / `0x64` + LEB128 varints) or ASCII DRAT.
/// Rejects malformed binary prefixes, truncated LEB128 varints, and dangling trailing prefixes cleanly.
fn parse_drat_file(path: &Path) -> Result<Vec<ProofStep>, String> {
    let mut file = File::open(path).map_err(|e| format!("cannot open DRAT file {}: {}", path.display(), e))?;
    let mut data = Vec::new();
    file.read_to_end(&mut data)
        .map_err(|e| format!("I/O error reading DRAT file: {}", e))?;
    if data.is_empty() {
        return Err("empty DRAT proof".to_string());
    }

    // Binary DRAT detection:
    // Standard binary DRAT starts with `0x61` ('a') or `0x64` ('d') followed by non-whitespace/binary bytes or 0x00,
    // OR contains any non-ASCII-text byte (<0x09, 0x0e..0x1f, >=0x80, or 0x00).
    let has_non_ascii_control = data
        .iter()
        .any(|&b| b == 0 || (b < 0x09) || (b >= 0x0e && b < 0x20) || b >= 0x80);
    let looks_binary_start = (data[0] == b'a' && (data.len() == 1 || !data[1].is_ascii_whitespace()))
        || (data[0] == b'd' && (data.len() == 1 || (!data[1].is_ascii_whitespace() && !data[1].is_ascii_digit() && data[1] != b'-')));

    if has_non_ascii_control || looks_binary_start {
        parse_binary_drat(&data)
    } else {
        parse_ascii_drat(&data)
    }
}

fn parse_binary_drat(data: &[u8]) -> Result<Vec<ProofStep>, String> {
    let mut steps = Vec::new();
    let mut i = 0usize;
    let n = data.len();
    while i < n {
        let prefix = data[i];
        i += 1;
        let is_del = match prefix {
            b'a' => false,
            b'd' => true,
            _ => {
                return Err(format!(
                    "wrong binary prefix 0x{:02x} at byte offset {}",
                    prefix,
                    i - 1
                ));
            }
        };
        if i >= n {
            return Err("dangling binary prefix at EOF (missing clause terminator 0x00)".to_string());
        }
        let mut clause: Vec<i32> = Vec::new();
        let mut saw_zero = false;
        while i < n {
            let mut val: u64 = 0;
            let mut shift: u32 = 0;
            loop {
                if i >= n {
                    return Err("truncated LEB128 varint in binary DRAT proof".to_string());
                }
                let byte = data[i];
                i += 1;
                if shift >= 35 {
                    return Err("LEB128 varint overflow in binary DRAT proof".to_string());
                }
                val |= ((byte & 0x7f) as u64) << shift;
                if (byte & 0x80) == 0 {
                    break;
                }
                shift += 7;
            }
            if val == 0 {
                saw_zero = true;
                break;
            }
            let var = val >> 1;
            if var == 0 || var > (MAX_ALLOWED_VARS as u64) || var > (i32::MAX as u64) {
                return Err(format!("invalid binary DRAT variable index {}", var));
            }
            let lit = if (val & 1) == 1 {
                -(var as i32)
            } else {
                var as i32
            };
            clause.push(lit);
        }
        if !saw_zero {
            return Err("unterminated binary DRAT clause missing 0x00 terminator".to_string());
        }
        steps.push(if is_del {
            ProofStep::Del(clause)
        } else {
            ProofStep::Add(clause)
        });
    }
    Ok(steps)
}

fn parse_ascii_drat(data: &[u8]) -> Result<Vec<ProofStep>, String> {
    let mut steps = Vec::new();
    let reader = BufReader::new(data);
    for (line_idx, line_res) in reader.lines().enumerate() {
        let line = line_res.map_err(|e| format!("invalid UTF-8 on DRAT line {}: {}", line_idx + 1, e))?;
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('c') {
            continue;
        }
        let toks: Vec<&str> = trimmed.split_whitespace().collect();
        let (is_del, start_tok) = if toks[0] == "d" {
            (true, 1)
        } else if toks[0] == "a" {
            (false, 1)
        } else {
            (false, 0)
        };
        let mut clause = Vec::new();
        let mut saw_zero = false;
        let mut pos = start_tok;
        while pos < toks.len() {
            let tok = toks[pos];
            pos += 1;
            let v: i64 = tok
                .parse()
                .map_err(|_| format!("invalid literal '{}' on DRAT line {}", tok, line_idx + 1))?;
            if v == 0 {
                saw_zero = true;
                steps.push(if is_del {
                    ProofStep::Del(std::mem::take(&mut clause))
                } else {
                    ProofStep::Add(std::mem::take(&mut clause))
                });
                break;
            }
            let abs_v = v.unsigned_abs();
            if abs_v > (MAX_ALLOWED_VARS as u64) || v > (i32::MAX as i64) || v <= (i32::MIN as i64) {
                return Err(format!("literal {} out of range on DRAT line {}", v, line_idx + 1));
            }
            clause.push(v as i32);
        }
        if !saw_zero {
            return Err(format!("unterminated DRAT clause on line {}", line_idx + 1));
        }
        if pos != toks.len() {
            return Err(format!("unexpected trailing tokens after 0 on DRAT line {}", line_idx + 1));
        }
    }
    Ok(steps)
}

#[derive(Clone)]
struct ClauseRec {
    lits: Vec<i32>,
    active: bool,
}

struct DratEngine {
    /// 1-indexed clauses
    clauses: Vec<ClauseRec>,
    /// Map from canonical sorted clause -> stack of active clause IDs (for O(1) deletion lookup)
    clause_lookup: HashMap<Vec<i32>, Vec<usize>>,
    /// Two-watched-literals lists: `watches[lit_idx]` holds clause IDs watching `lit`
    watches: Vec<Vec<usize>>,
    /// Unit clauses (length 1) active in DB
    unit_clauses: Vec<usize>,
    /// Empty clause present in DB?
    has_empty_clause: bool,
    /// Assignment state: `val[var]` is 0 (unassigned), 1 (true), -1 (false)
    val: Vec<i8>,
    /// Reason clause ID for each variable assigned during BCP (0 = assumption)
    reason: Vec<usize>,
    /// Trail of assigned literals (true literals)
    trail: Vec<i32>,
    /// Queue head in trail for BCP
    qhead: usize,
    /// Num vars currently allocated
    num_vars: usize,
}

impl DratEngine {
    fn new(num_vars: usize) -> Self {
        let mut eng = Self {
            clauses: vec![ClauseRec {
                lits: Vec::new(),
                active: false,
            }],
            clause_lookup: HashMap::new(),
            watches: Vec::new(),
            unit_clauses: Vec::new(),
            has_empty_clause: false,
            val: Vec::new(),
            reason: Vec::new(),
            trail: Vec::with_capacity(256),
            qhead: 0,
            num_vars: 0,
        };
        eng.ensure_var(num_vars);
        eng
    }

    #[inline]
    fn lit_idx(lit: i32) -> usize {
        let v = lit.unsigned_abs() as usize;
        if lit > 0 {
            v * 2
        } else {
            v * 2 + 1
        }
    }

    fn ensure_var(&mut self, var: usize) {
        if var > self.num_vars {
            self.num_vars = var;
            self.val.resize(var + 1, 0);
            self.reason.resize(var + 1, 0);
            self.watches.resize_with((var + 1) * 2, Vec::new);
        }
    }

    #[inline]
    fn lit_val(&self, lit: i32) -> i8 {
        let v = lit.unsigned_abs() as usize;
        let av = self.val[v];
        if lit > 0 { av } else { -av }
    }

    #[inline]
    fn assign(&mut self, lit: i32, reason_cid: usize) -> bool {
        let lv = self.lit_val(lit);
        if lv == 1 {
            return true;
        }
        if lv == -1 {
            return false;
        }
        let v = lit.unsigned_abs() as usize;
        self.val[v] = if lit > 0 { 1 } else { -1 };
        self.reason[v] = reason_cid;
        self.trail.push(lit);
        true
    }

    #[inline]
    fn rollback(&mut self, cp: usize) {
        while self.trail.len() > cp {
            if let Some(lit) = self.trail.pop() {
                let v = lit.unsigned_abs() as usize;
                self.val[v] = 0;
                self.reason[v] = 0;
            }
        }
        if self.qhead > cp {
            self.qhead = cp;
        }
    }

    fn canonical_key(lits: &[i32]) -> Vec<i32> {
        let mut k = lits.to_vec();
        k.sort_unstable();
        k.dedup();
        k
    }

    fn add_clause(&mut self, raw_lits: Vec<i32>) -> usize {
        // Deduplicate while preserving first literal (RAT pivot)
        let mut lits = Vec::with_capacity(raw_lits.len());
        let mut taut = false;
        for lit in raw_lits {
            let v = lit.unsigned_abs() as usize;
            self.ensure_var(v);
            if lits.contains(&(-lit)) {
                taut = true;
            }
            if !lits.contains(&lit) {
                lits.push(lit);
            }
        }
        let cid = self.clauses.len();
        if taut {
            // Store inactive so clause IDs remain monotonic
            self.clauses.push(ClauseRec { lits, active: false });
            return cid;
        }
        let key = Self::canonical_key(&lits);
        if lits.is_empty() {
            self.has_empty_clause = true;
        } else if lits.len() == 1 {
            self.unit_clauses.push(cid);
        } else {
            let w0 = Self::lit_idx(lits[0]);
            let w1 = Self::lit_idx(lits[1]);
            self.watches[w0].push(cid);
            self.watches[w1].push(cid);
        }
        self.clause_lookup.entry(key).or_default().push(cid);
        self.clauses.push(ClauseRec { lits, active: true });
        cid
    }

    fn delete_clause(&mut self, raw_lits: &[i32]) -> Option<usize> {
        let key = Self::canonical_key(raw_lits);
        if let Some(ids) = self.clause_lookup.get_mut(&key) {
            while let Some(cid) = ids.pop() {
                if self.clauses[cid].active {
                    self.clauses[cid].active = false;
                    return Some(cid);
                }
            }
        }
        None
    }

    /// Run 2WL BCP from current trail & active unit clauses.
    /// Returns `Some(conflict_cid)` if conflict reached, `None` otherwise.
    fn propagate(&mut self) -> Option<usize> {
        if self.has_empty_clause {
            // Find active empty clause
            for (cid, cl) in self.clauses.iter().enumerate().skip(1) {
                if cl.active && cl.lits.is_empty() {
                    return Some(cid);
                }
            }
        }
        // First propagate active unit clauses
        let mut ui = 0;
        while ui < self.unit_clauses.len() {
            let cid = self.unit_clauses[ui];
            if !self.clauses[cid].active {
                self.unit_clauses.swap_remove(ui);
                continue;
            }
            ui += 1;
            let ulit = self.clauses[cid].lits[0];
            let lv = self.lit_val(ulit);
            if lv == -1 {
                return Some(cid);
            }
            if lv == 0 {
                self.assign(ulit, cid);
            }
        }

        // Standard 2WL propagation
        while self.qhead < self.trail.len() {
            let true_lit = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = -true_lit;
            let w_idx = Self::lit_idx(false_lit);

            let mut wi = 0;
            while wi < self.watches[w_idx].len() {
                let cid = self.watches[w_idx][wi];
                if !self.clauses[cid].active {
                    self.watches[w_idx].swap_remove(wi);
                    continue;
                }
                // Make sure false_lit is at lits[1]
                if self.clauses[cid].lits[0] == false_lit {
                    self.clauses[cid].lits.swap(0, 1);
                }
                let first = self.clauses[cid].lits[0];
                if self.lit_val(first) == 1 {
                    wi += 1;
                    continue;
                }
                // Look for replacement watch in lits[2..]
                let mut found_repl = false;
                let clen = self.clauses[cid].lits.len();
                for k in 2..clen {
                    let cand = self.clauses[cid].lits[k];
                    if self.lit_val(cand) != -1 {
                        self.clauses[cid].lits.swap(1, k);
                        self.watches[w_idx].swap_remove(wi);
                        self.watches[Self::lit_idx(cand)].push(cid);
                        found_repl = true;
                        break;
                    }
                }
                if found_repl {
                    continue;
                }
                // No replacement watch: clause is unit or conflict!
                wi += 1;
                if self.lit_val(first) == -1 {
                    return Some(cid);
                }
                self.assign(first, cid);
            }
        }
        None
    }

    /// Collect exact LRAT unit-propagation hint sequence (dependency-ordered) leading to `conflict_cid`.
    fn collect_hints(&self, conflict_cid: usize, start_cp: usize) -> Vec<usize> {
        let mut needed: Vec<bool> = vec![false; self.trail.len()];
        let mut var_to_pos: HashMap<usize, usize> = HashMap::new();
        for (pos, &lit) in self.trail.iter().enumerate() {
            var_to_pos.insert(lit.unsigned_abs() as usize, pos);
        }
        let mut stack: Vec<usize> = Vec::new();
        for &lit in &self.clauses[conflict_cid].lits {
            if let Some(&pos) = var_to_pos.get(&(lit.unsigned_abs() as usize)) {
                if pos >= start_cp && !needed[pos] {
                    needed[pos] = true;
                    stack.push(pos);
                }
            }
        }
        while let Some(pos) = stack.pop() {
            let v = self.trail[pos].unsigned_abs() as usize;
            let rcid = self.reason[v];
            if rcid != 0 {
                for &lit in &self.clauses[rcid].lits {
                    if let Some(&p2) = var_to_pos.get(&(lit.unsigned_abs() as usize)) {
                        if p2 >= start_cp && !needed[p2] {
                            needed[p2] = true;
                            stack.push(p2);
                        }
                    }
                }
            }
        }
        let mut hints = Vec::new();
        for pos in start_cp..self.trail.len() {
            if needed[pos] {
                let rcid = self.reason[self.trail[pos].unsigned_abs() as usize];
                if rcid != 0 {
                    hints.push(rcid);
                }
            }
        }
        hints.push(conflict_cid);
        hints
    }

    /// Verify candidate clause `lits` by RUP, falling back to full RAT on `lits[0]`.
    /// Returns `Ok(lrat_hints)` on success, `Err(reason)` on failure.
    fn check_rup_or_rat(&mut self, lits: &[i32], want_lrat: bool) -> Result<Vec<i64>, String> {
        for &l in lits {
            self.ensure_var(l.unsigned_abs() as usize);
        }
        self.rollback(0);

        // Assume ¬l for every l in C
        for &l in lits {
            if !self.assign(-l, 0) {
                // Tautological lemma (contains both l and -l): vacuously valid, no RAT needed
                self.rollback(0);
                return Ok(Vec::new());
            }
        }

        if let Some(conf_cid) = self.propagate() {
            let hints = if want_lrat {
                self.collect_hints(conf_cid, 0).into_iter().map(|h| h as i64).collect()
            } else {
                Vec::new()
            };
            self.rollback(0);
            return Ok(hints);
        }

        if lits.is_empty() {
            self.rollback(0);
            return Err("empty clause failed RUP check".to_string());
        }

        // Fallback: full RAT check on pivot = lits[0]
        let pivot = lits[0];
        let neg_pivot = -pivot;
        let post_rup_cp = self.trail.len();
        let rup_trail_reasons: Vec<i64> = if want_lrat {
            self.trail
                .iter()
                .filter_map(|&lit| {
                    let r = self.reason[lit.unsigned_abs() as usize];
                    if r != 0 { Some(r as i64) } else { None }
                })
                .collect()
        } else {
            Vec::new()
        };

        // Find all active clauses containing `-pivot`
        let mut rat_candidates: Vec<usize> = Vec::new();
        for (cid, cl) in self.clauses.iter().enumerate().skip(1) {
            if cl.active && cl.lits.contains(&neg_pivot) {
                rat_candidates.push(cid);
            }
        }

        let mut all_hints = rup_trail_reasons;
        for cid in rat_candidates {
            self.rollback(post_rup_cp);
            let r_lits = self.clauses[cid].lits.clone();
            let mut blocked = false;
            for rl in r_lits {
                if rl == neg_pivot {
                    continue;
                }
                if !self.assign(-rl, 0) {
                    blocked = true;
                    break;
                }
            }
            if blocked {
                continue;
            }
            if let Some(conf_cid) = self.propagate() {
                if want_lrat {
                    all_hints.push(-(cid as i64));
                    for h in self.collect_hints(conf_cid, post_rup_cp) {
                        all_hints.push(h as i64);
                    }
                }
            } else {
                self.rollback(0);
                return Err(format!(
                    "RAT check failed on pivot {} against clause {}",
                    pivot, cid
                ));
            }
        }
        self.rollback(0);
        Ok(all_hints)
    }
}

fn run_drat(cnf_path: &Path, drat_path: &Path, lrat_out: Option<&Path>) -> Result<(), String> {
    let formula = parse_dimacs_cnf_file(cnf_path)?;
    println!(
        "c parsed a formula with {} variables and {} clauses",
        formula.num_vars, formula.num_clauses
    );

    let steps = parse_drat_file(drat_path)?;
    let mut eng = DratEngine::new(formula.num_vars);
    for cl in formula.clauses.into_iter().skip(1) {
        eng.add_clause(cl);
    }

    let want_lrat = lrat_out.is_some();
    let mut lrat_lines: Vec<String> = Vec::new();
    let mut derived_empty = false;

    for (idx, step) in steps.into_iter().enumerate() {
        match step {
            ProofStep::Del(lits) => {
                if let Some(did) = eng.delete_clause(&lits) {
                    if want_lrat {
                        let cur_id = eng.clauses.len() - 1;
                        lrat_lines.push(format!("{} d {} 0", cur_id, did));
                    }
                }
            }
            ProofStep::Add(raw_lits) => {
                // Deduplicate literals while preserving first literal (RAT pivot) and detect tautologies.
                let mut lits: Vec<i32> = Vec::with_capacity(raw_lits.len());
                let mut is_taut = false;
                for l in raw_lits {
                    if lits.contains(&(-l)) {
                        is_taut = true;
                        break;
                    }
                    if !lits.contains(&l) {
                        lits.push(l);
                    }
                }
                if is_taut {
                    // Tautological DRAT lemma is vacuously valid; omit from LRAT so lrat-check stays clean.
                    continue;
                }
                let hints = eng
                    .check_rup_or_rat(&lits, want_lrat)
                    .map_err(|e| format!("step {}: {}", idx + 1, e))?;
                let is_empty = lits.is_empty();
                let new_cid = eng.add_clause(lits.clone());
                if want_lrat {
                    let mut parts = vec![new_cid.to_string()];
                    for l in &lits {
                        parts.push(l.to_string());
                    }
                    parts.push("0".to_string());
                    for h in &hints {
                        parts.push(h.to_string());
                    }
                    parts.push("0".to_string());
                    lrat_lines.push(parts.join(" "));
                }
                if is_empty {
                    derived_empty = true;
                    break;
                }
            }
        }
    }

    if !derived_empty {
        return Err("DRAT proof ended without deriving the empty clause".to_string());
    }

    if let Some(out_p) = lrat_out {
        let f = File::create(out_p)
            .map_err(|e| format!("cannot create LRAT output {}: {}", out_p.display(), e))?;
        let mut w = BufWriter::new(f);
        for ln in &lrat_lines {
            writeln!(w, "{}", ln).map_err(|e| format!("I/O error writing LRAT output: {}", e))?;
        }
    }

    println!("s VERIFIED");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: {} <cnf-file> <drat-file> [-l <lrat-out>]", args[0]);
        process::exit(1);
    }
    let cnf_path = Path::new(&args[1]);
    let drat_path = Path::new(&args[2]);
    let mut lrat_out: Option<&Path> = None;
    let mut i = 3;
    while i < args.len() {
        if args[i] == "-l" || args[i] == "-L" {
            if i + 1 >= args.len() {
                eprintln!("c ERROR: missing argument for {}", args[i]);
                process::exit(1);
            }
            lrat_out = Some(Path::new(&args[i + 1]));
            i += 2;
        } else {
            // Accept optional standard flags like -f / -b / -t <sec> cleanly
            if args[i] == "-t" && i + 1 < args.len() {
                i += 2;
            } else {
                i += 1;
            }
        }
    }

    match run_drat(cnf_path, drat_path, lrat_out) {
        Ok(()) => process::exit(0),
        Err(msg) => {
            println!("c ERROR: {}", msg);
            println!("s NOT VERIFIED");
            process::exit(1);
        }
    }
}
