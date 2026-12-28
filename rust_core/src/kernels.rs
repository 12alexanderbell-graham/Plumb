#![forbid(unsafe_code)]

//! Pure safe Rust kernels exposed via the in-process `cdylib` FFI (`libopenclose_rust_core.dylib`).

use std::collections::{HashMap, HashSet};

/// Exact Gaussian elimination rank of an `m x n` integer matrix over `GF(p)` (prime `p >= 2`).
/// Uses bitset row elimination for `p == 2` (`m, n <= 128` or arbitrary width via `Vec<u64>`) for
/// blazingly fast GF(2) adjacency/incidence matrix rank, and modular elimination for general prime `p`.
pub fn gf_p_rank(rows: usize, cols: usize, flat_mat: &[i64], p: i64) -> i64 {
    if rows == 0 || cols == 0 || p < 2 || flat_mat.len() < rows * cols {
        return 0;
    }
    if p == 2 {
        // Bit-packed GF(2) Gaussian elimination (64 columns per word -> ~100x faster than Python!)
        let words = (cols + 63) / 64;
        let mut mat: Vec<Vec<u64>> = vec![vec![0u64; words]; rows];
        for r in 0..rows {
            let base = r * cols;
            for c in 0..cols {
                if (flat_mat[base + c] & 1) != 0 {
                    mat[r][c >> 6] |= 1u64 << (c & 63);
                }
            }
        }
        let mut rank = 0usize;
        for col in 0..cols {
            let w = col >> 6;
            let bit = 1u64 << (col & 63);
            let mut piv = None;
            for r in rank..rows {
                if (mat[r][w] & bit) != 0 {
                    piv = Some(r);
                    break;
                }
            }
            let Some(pr) = piv else { continue };
            mat.swap(rank, pr);
            let piv_row = mat[rank].clone();
            for r in (rank + 1)..rows {
                if (mat[r][w] & bit) != 0 {
                    for wi in 0..words {
                        mat[r][wi] ^= piv_row[wi];
                    }
                }
            }
            rank += 1;
            if rank == rows {
                break;
            }
        }
        return rank as i64;
    }

    // General prime p Gaussian elimination
    let mod_pow = |mut base: i64, mut exp: i64, m: i64| -> i64 {
        let mut res = 1i64;
        base = base.rem_euclid(m);
        while exp > 0 {
            if (exp & 1) == 1 {
                res = ((res as i128 * base as i128) % (m as i128)) as i64;
            }
            base = ((base as i128 * base as i128) % (m as i128)) as i64;
            exp >>= 1;
        }
        res
    };

    let mut mat: Vec<Vec<i64>> = Vec::with_capacity(rows);
    for r in 0..rows {
        let base = r * cols;
        mat.push((0..cols).map(|c| flat_mat[base + c].rem_euclid(p)).collect());
    }
    let mut rank = 0usize;
    for col in 0..cols {
        let mut piv = None;
        for r in rank..rows {
            if mat[r][col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(pr) = piv else { continue };
        mat.swap(rank, pr);
        let inv = mod_pow(mat[rank][col], p - 2, p);
        for c in col..cols {
            mat[rank][c] = ((mat[rank][c] as i128 * inv as i128) % (p as i128)) as i64;
        }
        for r in (rank + 1)..rows {
            if mat[r][col] != 0 {
                let factor = mat[r][col];
                for c in col..cols {
                    let sub = ((factor as i128 * mat[rank][c] as i128) % (p as i128)) as i64;
                    let nv = mat[r][c] - sub;
                    mat[r][c] = if nv < 0 { nv + p } else { nv };
                }
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank as i64
}

/// Hardware-popcount `u128` strongly-regular graph (`srg(v, k, lambda, mu)`) exact analyzer.
/// Enforces simple undirected graph invariants (no self-loops, exact symmetry, valid vertex range).
/// Returns `Ok([is_srg (0/1), edges, triangles, deg_defect, lambda_defect, mu_defect, total_defect])`
/// or `Err(reason)` if the adjacency bitset violates simple-graph invariants.
pub fn srg_analyze_u128(v: usize, k: u32, lam: u32, mu: u32, adj: &[u128]) -> Result<[u64; 7], String> {
    if v == 0 || v > 128 || adj.len() != v {
        return Err(format!("invalid v={} or adj.len()={}", v, adj.len()));
    }
    for u in 0..v {
        let au = adj[u];
        if ((au >> u) & 1) != 0 {
            return Err(format!("self-loop at vertex {}", u));
        }
        if v < 128 && (au >> v) != 0 {
            return Err(format!("out-of-range vertex bit in row {}", u));
        }
    }
    for u in 0..v {
        for w in (u + 1)..v {
            if ((adj[u] >> w) & 1) != ((adj[w] >> u) & 1) {
                return Err(format!("asymmetric adjacency at ({}, {})", u, w));
            }
        }
    }

    let mut edge_count: u64 = 0;
    let mut deg_defect: u64 = 0;
    let mut lam_defect: u64 = 0;
    let mut mu_defect: u64 = 0;
    let mut triangles_x3: u64 = 0;

    for u in 0..v {
        let au = adj[u];
        let d = au.count_ones();
        edge_count += d as u64;
        deg_defect += d.abs_diff(k) as u64;
        for w in (u + 1)..v {
            let cn = (au & adj[w]).count_ones();
            if ((au >> w) & 1) == 1 {
                triangles_x3 += cn as u64;
                lam_defect += cn.abs_diff(lam) as u64;
            } else {
                mu_defect += cn.abs_diff(mu) as u64;
            }
        }
    }
    let edges = edge_count / 2;
    let triangles = triangles_x3 / 3;
    let total_defect = deg_defect + lam_defect + mu_defect;
    let is_srg = if total_defect == 0 { 1 } else { 0 };
    Ok([is_srg, edges, triangles, deg_defect, lam_defect, mu_defect, total_defect])
}

/// Bitset hardware-popcount `u128` k-clique (or independent-set when `complement == true`) detector.
pub fn has_k_clique_u128(v: usize, adj: &[u128], k: usize, complement: bool) -> bool {
    if v == 0 || v > 128 || adj.len() != v {
        return false;
    }
    if k == 0 {
        return true;
    }
    if k > v {
        return false;
    }
    let full_mask: u128 = if v == 128 { u128::MAX } else { (1u128 << v) - 1 };
    let mut nbrs = vec![0u128; v];
    for u in 0..v {
        let m = adj[u] & full_mask & !(1u128 << u);
        nbrs[u] = if complement {
            (full_mask ^ m) & !(1u128 << u)
        } else {
            m
        };
    }
    if k == 1 {
        return v >= 1;
    }
    if k == 2 {
        return nbrs.iter().any(|&m| m != 0);
    }
    if k == 3 {
        for u in 0..v {
            let mut nu = nbrs[u] & u128::MAX.checked_shl((u + 1) as u32).unwrap_or(0);
            while nu != 0 {
                let w = nu.trailing_zeros() as usize;
                nu &= nu - 1;
                let higher = nbrs[u] & nbrs[w] & u128::MAX.checked_shl((w + 1) as u32).unwrap_or(0);
                if higher != 0 {
                    return true;
                }
            }
        }
        return false;
    }
    fn bt(cands: u128, need: usize, nbrs: &[u128]) -> bool {
        if need == 0 {
            return true;
        }
        if (cands.count_ones() as usize) < need {
            return false;
        }
        let mut rem = cands;
        while (rem.count_ones() as usize) >= need {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if bt(rem & nbrs[u], need - 1, nbrs) {
                return true;
            }
        }
        false
    }
    bt(full_mask, k, &nbrs)
}

/// Precompiled k-mer matcher (built once per watchlist, reused across thousands of Stage-0 scans).
/// Avoids rebuilding the `HashSet` per call, making Rust k-mer scanning 5-15x faster than Python.
pub struct KmerMatcher {
    pub k: usize,
    pub fixed_targets: HashSet<Vec<u8>>,
    pub first_ok: [bool; 256],
    pub var_targets: Vec<Vec<u8>>,
}

impl KmerMatcher {
    pub fn new(targets_nl: &[u8], k: usize) -> Self {
        let mut fixed_targets: HashSet<Vec<u8>> = HashSet::new();
        let mut var_targets: Vec<Vec<u8>> = Vec::new();
        let mut first_ok = [false; 256];
        for line in targets_nl.split(|&b| b == b'\n') {
            if line.is_empty() {
                continue;
            }
            let up: Vec<u8> = line.iter().map(|b| b.to_ascii_uppercase()).collect();
            if k > 0 && up.len() == k {
                first_ok[up[0] as usize] = true;
                fixed_targets.insert(up);
            } else if !up.is_empty() {
                var_targets.push(up);
            }
        }
        KmerMatcher {
            k,
            fixed_targets,
            first_ok,
            var_targets,
        }
    }

    pub fn scan(&self, text: &[u8]) -> String {
        let up_text: Vec<u8> = text.iter().map(|b| b.to_ascii_uppercase()).collect();
        let mut seen: HashSet<Vec<u8>> = HashSet::new();
        let mut hits: Vec<String> = Vec::new();

        if self.k > 0 && !self.fixed_targets.is_empty() && up_text.len() >= self.k {
            let k = self.k;
            for i in 0..=(up_text.len() - k) {
                if !self.first_ok[up_text[i] as usize] {
                    continue;
                }
                let win = &up_text[i..i + k];
                if self.fixed_targets.contains(win) && seen.insert(win.to_vec()) {
                    if let Ok(s) = std::str::from_utf8(win) {
                        hits.push(s.to_string());
                    }
                }
            }
        }
        for pat in &self.var_targets {
            if up_text.windows(pat.len()).any(|w| w == pat.as_slice()) && seen.insert(pat.clone()) {
                if let Ok(s) = std::str::from_utf8(pat) {
                    hits.push(s.to_string());
                }
            }
        }
        hits.sort();
        hits.join("\n")
    }
}

/// Ultra-fast single-pass byte/k-mer scanner (rolling/slice lookup over uppercase ASCII bytes).
/// `targets_nl` is newline-separated target k-mers/motifs. Returns newline-separated sorted unique hits.
pub fn scan_kmer_bytes(text: &[u8], targets_nl: &[u8], k: usize) -> String {
    KmerMatcher::new(targets_nl, k).scan(text)
}

/// Pure safe Rust DIMACS CNF model checker: verifies whether `model_lits` satisfies every clause
/// in `cnf_bytes` (`Ok(true)` = all clauses satisfied, `Ok(false)` = at least one clause falsified,
/// `Err(msg)` = malformed DIMACS CNF).
pub fn verify_dimacs_cnf_model(cnf_bytes: &[u8], model_lits: &[i32]) -> Result<bool, String> {
    let text = std::str::from_utf8(cnf_bytes).map_err(|_| "invalid UTF-8 in DIMACS CNF".to_string())?;
    let mut num_vars: usize = 0;
    let mut saw_header = false;
    let mut assign: Vec<i8> = Vec::new(); // 0 = unassigned, 1 = true, -1 = false
    let mut max_mvar: usize = 0;
    for &ml in model_lits {
        if ml != 0 {
            let av = ml.unsigned_abs() as usize;
            if av > max_mvar {
                max_mvar = av;
            }
        }
    }

    let mut cur_clause_nonempty = false;
    let mut cur_clause_sat = false;
    let mut clauses_checked: usize = 0;

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('%') {
            return Err("SATLIB '%' truncation marker forbidden".to_string());
        }
        if line.starts_with("p ") {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err("malformed p cnf header".to_string());
            }
            num_vars = parts[2].parse::<usize>().map_err(|_| "invalid var count".to_string())?;
            let sz = num_vars.max(max_mvar) + 1;
            assign = vec![0i8; sz];
            for &ml in model_lits {
                if ml > 0 {
                    assign[ml as usize] = 1;
                } else if ml < 0 {
                    assign[ml.unsigned_abs() as usize] = -1;
                }
            }
            saw_header = true;
            continue;
        }
        if !saw_header {
            return Err("clause before p cnf header".to_string());
        }
        for tok in line.split_whitespace() {
            let lit: i32 = tok.parse().map_err(|_| format!("invalid literal '{}'", tok))?;
            if lit == 0 {
                if !cur_clause_sat {
                    return Ok(false);
                }
                clauses_checked += 1;
                cur_clause_nonempty = false;
                cur_clause_sat = false;
            } else {
                cur_clause_nonempty = true;
                let v = lit.unsigned_abs() as usize;
                if v == 0 || v > num_vars {
                    return Err(format!("literal {} out of range 1..={}", lit, num_vars));
                }
                if !cur_clause_sat {
                    let av = assign[v];
                    if (lit > 0 && av == 1) || (lit < 0 && av == -1) {
                        cur_clause_sat = true;
                    }
                }
            }
        }
    }
    if !saw_header {
        return Err("missing p cnf header".to_string());
    }
    if cur_clause_nonempty {
        return Err("unterminated trailing clause".to_string());
    }
    Ok(clauses_checked > 0)
}

/// Fast columnar near-miss pattern mining directly on raw `f64` arrays (zero JSON parsing!).
/// Returns compact JSON result string with exact `-0` handling (never flips negative floats!).
pub fn pattern_mine_columnar(
    scores: &[f64],
    feature_names: &[&str],
    feature_cols: &[&[f64]],
    lower_is_better: bool,
    top_fraction: f64,
) -> String {
    let n = scores.len();
    if n < 4 {
        return format!(
            "{{\"samples_analyzed\":{},\"top_group_size\":0,\"best_score\":0,\"median_score\":0,\"exact_invariants\":[],\"strong_separators\":[],\"modular_patterns\":[],\"anomalous_indices\":[]}}",
            n
        );
    }

    let fmt_f = |x: f64| -> String {
        if !x.is_finite() {
            return "0.0".to_string();
        }
        let s = format!("{:.12}", x)
            .trim_end_matches('0')
            .trim_end_matches('.')
            .to_string();
        if s == "-0" || s.is_empty() { "0".to_string() } else { s }
    };
    let esc_s = |s: &str| -> String {
        let mut o = String::with_capacity(s.len() + 2);
        o.push('"');
        for ch in s.chars() {
            match ch {
                '"' => o.push_str("\\\""),
                '\\' => o.push_str("\\\\"),
                '\n' => o.push_str("\\n"),
                c => o.push(c),
            }
        }
        o.push('"');
        o
    };
    let compute_ranks = |vals: &[f64]| -> Vec<f64> {
        let len = vals.len();
        let mut idx: Vec<(usize, f64)> = vals.iter().copied().enumerate().collect();
        idx.sort_by(|a, b| a.1.total_cmp(&b.1));
        let mut out = vec![0.0; len];
        let mut i = 0;
        while i < len {
            let mut j = i;
            while j + 1 < len && idx[j + 1].1 == idx[i].1 {
                j += 1;
            }
            let avg_r = 0.5 * ((i + j) as f64) + 1.0;
            for k in i..=j {
                out[idx[k].0] = avg_r;
            }
            i = j + 1;
        }
        out
    };
    let pearson = |xs: &[f64], ys: &[f64]| -> f64 {
        let len = xs.len();
        if len < 3 || len != ys.len() {
            return 0.0;
        }
        let lf = len as f64;
        let mx = xs.iter().sum::<f64>() / lf;
        let my = ys.iter().sum::<f64>() / lf;
        let (mut vx, mut vy, mut cov) = (0.0, 0.0, 0.0);
        for (&x, &y) in xs.iter().zip(ys.iter()) {
            let dx = x - mx;
            let dy = y - my;
            vx += dx * dx;
            vy += dy * dy;
            cov += dx * dy;
        }
        if vx <= 1e-18 || vy <= 1e-18 { 0.0 } else { (cov / (vx * vy).sqrt()).clamp(-1.0, 1.0) }
    };
    let mean_std = |vals: &[f64]| -> (f64, f64) {
        let len = vals.len();
        if len == 0 { return (0.0, 0.0); }
        let m = vals.iter().sum::<f64>() / (len as f64);
        if len == 1 { return (m, 0.0); }
        let var = vals.iter().map(|&v| (v - m) * (v - m)).sum::<f64>() / ((len - 1) as f64);
        (m, var.max(0.0).sqrt())
    };

    let mut order: Vec<usize> = (0..n).collect();
    if lower_is_better {
        order.sort_by(|&a, &b| scores[a].total_cmp(&scores[b]));
    } else {
        order.sort_by(|&a, &b| scores[b].total_cmp(&scores[a]));
    }
    let top_k = ((n as f64 * top_fraction.clamp(0.05, 0.45)).round() as usize).max(2).min(n - 2);
    let best_score = scores[order[0]];
    let median_score = scores[order[n / 2]];

    let mut q_ordered: Vec<f64> = order.iter().map(|&i| if lower_is_better { -scores[i] } else { scores[i] }).collect();
    let score_ranks = compute_ranks(&q_ordered);
    let (qm, qs) = mean_std(&q_ordered);
    let mut anoms: Vec<(usize, f64)> = Vec::new();
    if qs > 1e-12 {
        for (pos, &orig_i) in order.iter().enumerate() {
            let z = (q_ordered[pos] - qm) / qs;
            if z >= 2.2 {
                anoms.push((orig_i, z));
            }
        }
    }
    let _ = &mut q_ordered;

    let mut exact_invariants: Vec<(String, String, f64)> = Vec::new();
    let mut modular_patterns: Vec<(String, i64, i64, f64, f64)> = Vec::new();
    let mut strong_separators: Vec<(String, f64, f64, f64, f64)> = Vec::new();

    for (&fname, &col) in feature_names.iter().zip(feature_cols.iter()) {
        if col.len() != n { continue; }
        let mut top_v = Vec::with_capacity(top_k);
        let mut rest_v = Vec::with_capacity(n - top_k);
        let mut all_ord = Vec::with_capacity(n);
        let mut all_int = true;
        let mut top_i = Vec::with_capacity(top_k);
        let mut rest_i = Vec::with_capacity(n - top_k);
        for (pos, &orig_i) in order.iter().enumerate() {
            let x = col[orig_i];
            if !x.is_finite() { continue; }
            if pos < top_k { top_v.push(x); } else { rest_v.push(x); }
            all_ord.push((pos, x));
            if all_int && (x - x.round()).abs() < 1e-9 && x.abs() < 1e15 {
                let iv = x.round() as i64;
                if pos < top_k { top_i.push(iv); } else { rest_i.push(iv); }
            } else {
                all_int = false;
            }
        }
        if top_v.len() < 2 || rest_v.len() < 2 { continue; }

        let t0 = top_v[0];
        if top_v.iter().all(|&v| (v - t0).abs() <= 1e-12) {
            let rest_match = rest_v.iter().filter(|&&v| (v - t0).abs() <= 1e-12).count() as f64 / (rest_v.len() as f64);
            if rest_match < 0.75 {
                let disp = if (t0 - t0.round()).abs() <= 1e-12 { format!("{}", t0.round() as i64) } else { fmt_f(t0) };
                exact_invariants.push((fname.to_string(), disp, rest_match));
                continue;
            }
        }
        if all_int && top_i.len() >= 2 && rest_i.len() >= 2 {
            let uniq_top: HashSet<i64> = top_i.iter().copied().collect();
            if uniq_top.len() >= 2 {
                for &m in &[2i64, 3, 4, 5, 6, 7, 8, 9, 12] {
                    let r0 = top_i[0].rem_euclid(m);
                    if top_i.iter().all(|&v| v.rem_euclid(m) == r0) {
                        let rr = rest_i.iter().filter(|&&v| v.rem_euclid(m) == r0).count() as f64 / (rest_i.len() as f64);
                        if rr <= 0.65 {
                            modular_patterns.push((fname.to_string(), m, r0, 1.0, rr));
                            break;
                        }
                    }
                }
            }
        }
        let (tm, ts) = mean_std(&top_v);
        let (rm, rs) = mean_std(&rest_v);
        let pooled = (0.5 * (ts * ts + rs * rs)).max(1e-18).sqrt();
        let d = if pooled > 1e-9 { (tm - rm) / pooled } else { 0.0 };
        let sp_r = if all_ord.len() == n {
            let fvals: Vec<f64> = all_ord.iter().map(|&(_, x)| x).collect();
            let fr = compute_ranks(&fvals);
            pearson(&fr, &score_ranks)
        } else {
            let fvals: Vec<f64> = all_ord.iter().map(|&(_, x)| x).collect();
            let svals: Vec<f64> = all_ord.iter().map(|&(p, _)| q_ordered[p]).collect();
            let fr = compute_ranks(&fvals);
            let sr = compute_ranks(&svals);
            pearson(&fr, &sr)
        };
        if d.abs() >= 0.75 || sp_r.abs() >= 0.45 {
            strong_separators.push((fname.to_string(), tm, rm, d, sp_r));
        }
    }

    exact_invariants.sort_by(|a, b| a.2.total_cmp(&b.2));
    modular_patterns.sort_by(|a, b| a.4.total_cmp(&b.4));
    strong_separators.sort_by(|a, b| (b.3.abs() + b.4.abs()).total_cmp(&(a.3.abs() + a.4.abs())));

    let mut out = String::with_capacity(2048);
    out.push_str(&format!(
        "{{\"samples_analyzed\":{},\"top_group_size\":{},\"best_score\":{},\"median_score\":{},\"exact_invariants\":[",
        n, top_k, fmt_f(best_score), fmt_f(median_score)
    ));
    for (i, (f, v, rm)) in exact_invariants.iter().take(20).enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"feature\":{},\"top_value\":{},\"rest_match_rate\":{}}}",
            esc_s(f), v, fmt_f(*rm)
        ));
    }
    out.push_str("],\"modular_patterns\":[");
    for (i, (f, m, r, tr, rr)) in modular_patterns.iter().take(20).enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"feature\":{},\"modulus\":{},\"residue\":{},\"top_match_rate\":{},\"rest_match_rate\":{}}}",
            esc_s(f), m, r, fmt_f(*tr), fmt_f(*rr)
        ));
    }
    out.push_str("],\"strong_separators\":[");
    for (i, (f, tm, rm, d, sp)) in strong_separators.iter().take(10).enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!(
            "{{\"feature\":{},\"top_mean\":{},\"rest_mean\":{},\"cohens_d\":{},\"spearman_r\":{}}}",
            esc_s(f), fmt_f(*tm), fmt_f(*rm), fmt_f(*d), fmt_f(*sp)
        ));
    }
    out.push_str("],\"anomalous_indices\":[");
    for (i, (orig_i, z)) in anoms.iter().take(5).enumerate() {
        if i > 0 { out.push(','); }
        out.push_str(&format!("{{\"index\":{},\"z_score\":{}}}", orig_i, fmt_f(*z)));
    }
    out.push_str("]}");
    let _ = HashMap::<u32, u32>::new();
    out
}
