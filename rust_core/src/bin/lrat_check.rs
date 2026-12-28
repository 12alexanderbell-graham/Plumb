#![forbid(unsafe_code)]

use openclose_rust_core::cnf::{parse_dimacs_cnf_file, MAX_ALLOWED_VARS};
use std::collections::HashSet;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process;

struct AssignState {
    /// Positive value = lit > 0 assigned true at generation `gen`, negative = lit < 0 assigned true.
    /// Encoded per literal `idx = lit_to_idx(lit)`: `marks[idx] == cur_gen` means `lit` is FALSE (falsified).
    marks: Vec<u64>,
    trail: Vec<usize>,
    cur_gen: u64,
}

impl AssignState {
    fn new(num_vars: usize) -> Self {
        Self {
            marks: vec![0; (num_vars + 1) * 2],
            trail: Vec::with_capacity(256),
            cur_gen: 1,
        }
    }

    #[inline]
    fn ensure_var(&mut self, var: usize) -> Result<(), String> {
        if var > MAX_ALLOWED_VARS {
            return Err(format!("variable index {} exceeds safety bound {}", var, MAX_ALLOWED_VARS));
        }
        let need = (var + 1) * 2;
        if need > self.marks.len() {
            self.marks.resize(need, 0);
        }
        Ok(())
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

    #[inline]
    fn neg_idx(lit: i32) -> usize {
        Self::lit_idx(-lit)
    }

    #[inline]
    fn reset(&mut self) {
        self.trail.clear();
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 {
            self.marks.fill(0);
            self.cur_gen = 1;
        }
    }

    /// True if `lit` is currently assigned FALSE.
    #[inline]
    fn is_false(&self, lit: i32) -> bool {
        let idx = Self::lit_idx(lit);
        idx < self.marks.len() && self.marks[idx] == self.cur_gen
    }

    /// True if `lit` is currently assigned TRUE (i.e. `-lit` is FALSE).
    #[inline]
    fn is_true(&self, lit: i32) -> bool {
        let idx = Self::neg_idx(lit);
        idx < self.marks.len() && self.marks[idx] == self.cur_gen
    }

    /// Mark `lit` as FALSE. Returns `Err(())` if `lit` is already TRUE (contradiction).
    #[inline]
    fn set_false(&mut self, lit: i32) -> Result<(), ()> {
        if self.is_true(lit) {
            return Err(());
        }
        let idx = Self::lit_idx(lit);
        if self.marks[idx] != self.cur_gen {
            self.marks[idx] = self.cur_gen;
            self.trail.push(idx);
        }
        Ok(())
    }

    /// Mark `lit` as TRUE (equivalent to setting `-lit` FALSE).
    #[inline]
    fn set_true(&mut self, lit: i32) -> Result<(), ()> {
        self.set_false(-lit)
    }

    #[inline]
    fn checkpoint(&self) -> usize {
        self.trail.len()
    }

    #[inline]
    fn rollback(&mut self, cp: usize) {
        while self.trail.len() > cp {
            if let Some(idx) = self.trail.pop() {
                self.marks[idx] = 0;
            }
        }
    }
}

/// Propagate a slice of positive hint clause IDs.
/// Returns `Ok(true)` if a conflict was reached, `Ok(false)` if all hints were valid unit propagations without conflict,
/// or `Err(msg)` if a hint referenced a missing/deleted clause or was neither unit nor falsified.
fn propagate_hints(
    hints: &[usize],
    clauses: &[Option<Vec<i32>>],
    state: &mut AssignState,
) -> Result<bool, String> {
    for &hid in hints {
        let cl = match clauses.get(hid).and_then(|o| o.as_ref()) {
            Some(c) => c,
            None => return Err(format!("hint references inactive or unknown clause id {}", hid)),
        };
        let mut unassigned_lit: i32 = 0;
        let mut unassigned_count: usize = 0;
        let mut satisfied = false;
        for &lit in cl {
            if state.is_true(lit) {
                satisfied = true;
                break;
            }
            if !state.is_false(lit) {
                unassigned_lit = lit;
                unassigned_count += 1;
                if unassigned_count > 1 {
                    break;
                }
            }
        }
        if satisfied {
            return Err(format!("hint clause {} is already satisfied (not unit or conflict)", hid));
        }
        if unassigned_count == 0 {
            return Ok(true); // Conflict!
        }
        if unassigned_count == 1 {
            if state.set_true(unassigned_lit).is_err() {
                return Ok(true);
            }
        } else {
            return Err(format!(
                "hint clause {} has >=2 unassigned literals (not unit under current assignment)",
                hid
            ));
        }
    }
    Ok(false)
}

fn verify_lrat(cnf_path: &Path, lrat_path: &Path) -> Result<(), String> {
    let formula = parse_dimacs_cnf_file(cnf_path)?;
    println!(
        "c parsed a formula with {} variables and {} clauses",
        formula.num_vars, formula.num_clauses
    );

    let mut clauses: Vec<Option<Vec<i32>>> = Vec::with_capacity(formula.num_clauses * 2 + 16);
    clauses.push(None); // 0 unused
    for c in formula.clauses.into_iter().skip(1) {
        clauses.push(Some(c));
    }

    // Track active clause occurrences per literal for exact RAT verification
    let mut occ: Vec<HashSet<usize>> = vec![HashSet::new(); (formula.num_vars + 1) * 2];
    for (cid, opt_cl) in clauses.iter().enumerate().skip(1) {
        if let Some(cl) = opt_cl {
            for &lit in cl {
                occ[AssignState::lit_idx(lit)].insert(cid);
            }
        }
    }

    let mut state = AssignState::new(formula.num_vars);
    let mut last_id: usize = formula.num_clauses;

    let file = File::open(lrat_path).map_err(|e| format!("cannot open LRAT file {}: {}", lrat_path.display(), e))?;
    let mut reader = BufReader::with_capacity(1 << 16, file);
    let mut line = String::new();
    let mut line_no: usize = 0;
    let mut derived_empty = false;

    loop {
        line.clear();
        let nread = reader
            .read_line(&mut line)
            .map_err(|e| format!("I/O error reading LRAT line {}: {}", line_no + 1, e))?;
        if nread == 0 {
            break;
        }
        line_no += 1;
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('c') {
            continue;
        }

        let toks: Vec<&str> = trimmed.split_whitespace().collect();
        if toks.len() < 2 {
            return Err(format!("malformed LRAT line {}: '{}'", line_no, trimmed));
        }

        let step_id_i64: i64 = toks[0]
            .parse()
            .map_err(|_| format!("invalid step id '{}' on LRAT line {}", toks[0], line_no))?;
        if step_id_i64 <= 0 {
            return Err(format!("non-positive step id {} on LRAT line {}", step_id_i64, line_no));
        }
        let step_id = step_id_i64 as usize;

        if toks[1] == "d" {
            // Deletion line: <step_id> d <id1> <id2> ... 0
            let mut saw_zero = false;
            let mut pos = 2;
            while pos < toks.len() {
                let tok = toks[pos];
                pos += 1;
                let did_i64: i64 = tok
                    .parse()
                    .map_err(|_| format!("invalid delete id '{}' on LRAT line {}", tok, line_no))?;
                if did_i64 == 0 {
                    saw_zero = true;
                    break;
                }
                if did_i64 < 0 {
                    return Err(format!("negative delete id {} on LRAT line {}", did_i64, line_no));
                }
                let did = did_i64 as usize;
                if let Some(slot) = clauses.get_mut(did) {
                    if let Some(old_cl) = slot.take() {
                        for lit in old_cl {
                            let idx = AssignState::lit_idx(lit);
                            if idx < occ.len() {
                                occ[idx].remove(&did);
                            }
                        }
                    }
                }
            }
            if !saw_zero {
                return Err(format!("unterminated deletion line {} missing trailing 0", line_no));
            }
            if pos != toks.len() {
                return Err(format!("unexpected trailing tokens after deletion terminator on LRAT line {}", line_no));
            }
            continue;
        }

        // Addition line: <new_id> <lit1> ... <litk> 0 <hint1> ... 0
        if step_id <= last_id {
            return Err(format!(
                "clause id {} on LRAT line {} must strictly exceed previous max id {}",
                step_id, line_no, last_id
            ));
        }
        if step_id > last_id + 1_000_000 || step_id > 50_000_000 {
            return Err(format!("clause id {} on LRAT line {} exceeds safety cap", step_id, line_no));
        }

        let mut pos = 1;
        let mut new_clause: Vec<i32> = Vec::new();
        let mut saw_clause_zero = false;
        while pos < toks.len() {
            let v: i64 = toks[pos]
                .parse()
                .map_err(|_| format!("invalid literal '{}' on LRAT line {}", toks[pos], line_no))?;
            pos += 1;
            if v == 0 {
                saw_clause_zero = true;
                break;
            }
            if v > (i32::MAX as i64) || v <= (i32::MIN as i64) {
                return Err(format!("literal {} out of i32 range on LRAT line {}", v, line_no));
            }
            let lit = v as i32;
            let var = lit.unsigned_abs() as usize;
            state.ensure_var(var)?;
            let need_occ = (var + 1) * 2;
            if need_occ > occ.len() {
                occ.resize_with(need_occ, HashSet::new);
            }
            if !new_clause.contains(&lit) {
                new_clause.push(lit);
            }
        }
        if !saw_clause_zero {
            return Err(format!("unterminated clause on LRAT line {}", line_no));
        }

        // Parse hints: initial positive hints followed by optional RAT blocks (`-rat_id pos_hints...`) terminated by 0
        let mut rup_hints: Vec<usize> = Vec::new();
        let mut rat_blocks: Vec<(usize, Vec<usize>)> = Vec::new();
        let mut saw_hint_zero = false;
        while pos < toks.len() {
            let h: i64 = toks[pos]
                .parse()
                .map_err(|_| format!("invalid hint '{}' on LRAT line {}", toks[pos], line_no))?;
            pos += 1;
            if h == 0 {
                saw_hint_zero = true;
                break;
            }
            if h > 0 {
                let hid = h as usize;
                if let Some(last_blk) = rat_blocks.last_mut() {
                    last_blk.1.push(hid);
                } else {
                    rup_hints.push(hid);
                }
            } else {
                let neg_h = h
                    .checked_neg()
                    .ok_or_else(|| format!("hint {} out of range on LRAT line {}", h, line_no))?;
                let rid = neg_h as usize;
                rat_blocks.push((rid, Vec::new()));
            }
        }
        if !saw_hint_zero {
            return Err(format!("unterminated hints on LRAT line {}", line_no));
        }
        if pos != toks.len() {
            return Err(format!("unexpected trailing tokens after hints on LRAT line {}", line_no));
        }

        // Verify RUP or RAT
        state.reset();
        let mut tautology = false;
        for &lit in &new_clause {
            if state.set_false(lit).is_err() {
                tautology = true;
                break;
            }
        }
        if tautology {
            return Err(format!("tautological lemma on LRAT line {}", line_no));
        }

        let rup_conflict = propagate_hints(&rup_hints, &clauses, &mut state)
            .map_err(|e| format!("LRAT line {} (id {}): {}", line_no, step_id, e))?;

        if !rup_conflict {
            if new_clause.is_empty() {
                return Err(format!(
                    "LRAT line {} (id {}): empty clause failed RUP verification",
                    line_no, step_id
                ));
            }
            // Full RAT verification on pivot = new_clause[0] (including vacuously-blocked / pure-literal RAT when rat_blocks is empty)
            let pivot = new_clause[0];
            let neg_pivot = -pivot;
            let post_rup_cp = state.checkpoint();
            let mut verified_rat_ids: HashSet<usize> = HashSet::new();

            for (rid, r_hints) in &rat_blocks {
                let r_cl = match clauses.get(*rid).and_then(|o| o.as_ref()) {
                    Some(c) => c,
                    None => {
                        return Err(format!(
                            "LRAT line {} (id {}): RAT hint references inactive clause {}",
                            line_no, step_id, rid
                        ));
                    }
                };
                if !r_cl.contains(&neg_pivot) {
                    return Err(format!(
                        "LRAT line {} (id {}): RAT candidate clause {} does not contain negated pivot {}",
                        line_no, step_id, rid, neg_pivot
                    ));
                }
                state.rollback(post_rup_cp);
                let mut blocked_or_conflict = false;
                for &rlit in r_cl {
                    if rlit == neg_pivot {
                        continue;
                    }
                    if state.set_false(rlit).is_err() {
                        // Resolvent is tautological / already contradicted under current assignment
                        blocked_or_conflict = true;
                        break;
                    }
                }
                if !blocked_or_conflict {
                    let rc = propagate_hints(r_hints, &clauses, &mut state).map_err(|e| {
                        format!(
                            "LRAT line {} (id {}) RAT clause {}: {}",
                            line_no, step_id, rid, e
                        )
                    })?;
                    if !rc {
                        return Err(format!(
                            "LRAT line {} (id {}): RAT resolvent with clause {} did not reach conflict",
                            line_no, step_id, rid
                        ));
                    }
                }
                verified_rat_ids.insert(*rid);
                state.rollback(post_rup_cp);
            }

            // Ensure EVERY active clause containing `-pivot` is either tautological under post-RUP or verified in `rat_blocks`!
            state.rollback(post_rup_cp);
            let neg_idx = AssignState::lit_idx(neg_pivot);
            for &cand_id in &occ[neg_idx] {
                if verified_rat_ids.contains(&cand_id) {
                    continue;
                }
                if let Some(cand_cl) = clauses.get(cand_id).and_then(|o| o.as_ref()) {
                    let mut already_blocked = false;
                    for &rlit in cand_cl {
                        if rlit != neg_pivot && state.is_true(rlit) {
                            already_blocked = true;
                            break;
                        }
                    }
                    if !already_blocked {
                        return Err(format!(
                            "LRAT line {} (id {}): missing RAT hint for active clause {} containing {}",
                            line_no, step_id, cand_id, neg_pivot
                        ));
                    }
                }
            }
        }

        // Commit verified clause
        if step_id >= clauses.len() {
            clauses.resize(step_id + 1, None);
        }
        if new_clause.is_empty() {
            derived_empty = true;
        } else {
            for &lit in &new_clause {
                occ[AssignState::lit_idx(lit)].insert(step_id);
            }
        }
        clauses[step_id] = Some(new_clause);
        last_id = step_id;

        if derived_empty {
            break;
        }
    }

    if derived_empty {
        println!("s VERIFIED");
        Ok(())
    } else {
        Err("proof ended without deriving the empty clause".to_string())
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("Usage: {} <cnf-file> <lrat-file>", args[0]);
        process::exit(1);
    }
    match verify_lrat(Path::new(&args[1]), Path::new(&args[2])) {
        Ok(()) => process::exit(0),
        Err(msg) => {
            println!("c ERROR: {}", msg);
            println!("s NOT VERIFIED");
            process::exit(1);
        }
    }
}
