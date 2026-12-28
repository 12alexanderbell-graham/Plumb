//! Thin C-ABI FFI bindings for `libopenclose_rust_core.dylib` loaded in-process via Python `ctypes`.
//! All computational logic lives in `#![forbid(unsafe_code)]` `crate::kernels`.

use crate::kernels::{
    gf_p_rank, has_k_clique_u128, pattern_mine_columnar, scan_kmer_bytes, srg_analyze_u128,
    verify_dimacs_cnf_model, KmerMatcher,
};
use std::slice;

fn return_string_buf(s: String, out_ptr: *mut *mut u8, out_len: *mut usize) -> i32 {
    if out_ptr.is_null() || out_len.is_null() {
        return -1;
    }
    let mut b = s.into_bytes().into_boxed_slice();
    let len = b.len();
    let ptr = b.as_mut_ptr();
    std::mem::forget(b);
    unsafe {
        *out_ptr = ptr;
        *out_len = len;
    }
    0
}

#[no_mangle]
pub extern "C" fn oc_free_buf(ptr: *mut u8, len: usize) {
    if !ptr.is_null() && len > 0 {
        unsafe {
            let _ = Box::from_raw(slice::from_raw_parts_mut(ptr, len));
        }
    }
}

#[no_mangle]
pub extern "C" fn oc_gf_p_rank(rows: usize, cols: usize, flat_mat: *const i64, p: i64) -> i64 {
    if flat_mat.is_null() || rows == 0 || cols == 0 {
        return 0;
    }
    let mat = unsafe { slice::from_raw_parts(flat_mat, rows.saturating_mul(cols)) };
    gf_p_rank(rows, cols, mat, p)
}

#[no_mangle]
pub extern "C" fn oc_srg_analyze_u128(
    v: u32,
    k: u32,
    lam: u32,
    mu: u32,
    adj_lo: *const u64,
    adj_hi: *const u64,
    out_stats: *mut u64,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || adj_lo.is_null() || adj_hi.is_null() || out_stats.is_null() {
        return -1;
    }
    let lo = unsafe { slice::from_raw_parts(adj_lo, vn) };
    let hi = unsafe { slice::from_raw_parts(adj_hi, vn) };
    let mut adj = vec![0u128; vn];
    for i in 0..vn {
        adj[i] = (lo[i] as u128) | ((hi[i] as u128) << 64);
    }
    let stats = match srg_analyze_u128(vn, k, lam, mu, &adj) {
        Ok(s) => s,
        Err(_) => return -2,
    };
    let out = unsafe { slice::from_raw_parts_mut(out_stats, 7) };
    out.copy_from_slice(&stats);
    0
}

#[no_mangle]
pub extern "C" fn oc_srg_analyze_dense_u8(
    v: u32,
    k: u32,
    lam: u32,
    mu: u32,
    dense_u8: *const u8,
    out_stats: *mut u64,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || dense_u8.is_null() || out_stats.is_null() {
        return -1;
    }
    let mat = unsafe { slice::from_raw_parts(dense_u8, vn.saturating_mul(vn)) };
    let mut adj = vec![0u128; vn];
    for u in 0..vn {
        let row = &mat[u * vn..(u + 1) * vn];
        if row[u] != 0 {
            return -2;
        }
        let mut bits = 0u128;
        for w in 0..vn {
            if row[w] != 0 {
                bits |= 1u128 << w;
            }
        }
        adj[u] = bits;
    }
    let stats = match srg_analyze_u128(vn, k, lam, mu, &adj) {
        Ok(s) => s,
        Err(_) => return -2,
    };
    let out = unsafe { slice::from_raw_parts_mut(out_stats, 7) };
    out.copy_from_slice(&stats);
    0
}

#[no_mangle]
pub extern "C" fn oc_has_k_clique_u128(
    v: u32,
    adj_lo: *const u64,
    adj_hi: *const u64,
    k: u32,
    complement: i32,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || adj_lo.is_null() || adj_hi.is_null() {
        return -1;
    }
    let lo = unsafe { slice::from_raw_parts(adj_lo, vn) };
    let hi = unsafe { slice::from_raw_parts(adj_hi, vn) };
    let mut adj = vec![0u128; vn];
    for i in 0..vn {
        adj[i] = (lo[i] as u128) | ((hi[i] as u128) << 64);
    }
    if has_k_clique_u128(vn, &adj, k as usize, complement != 0) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn oc_has_k_clique_dense_u8(
    v: u32,
    dense_u8: *const u8,
    k: u32,
    complement: i32,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || dense_u8.is_null() {
        return -1;
    }
    let mat = unsafe { slice::from_raw_parts(dense_u8, vn.saturating_mul(vn)) };
    let mut adj = vec![0u128; vn];
    for u in 0..vn {
        let row = &mat[u * vn..(u + 1) * vn];
        let mut bits = 0u128;
        for w in 0..vn {
            if w != u && row[w] != 0 {
                bits |= 1u128 << w;
            }
        }
        adj[u] = bits;
    }
    if has_k_clique_u128(vn, &adj, k as usize, complement != 0) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn oc_scan_kmer_fast(
    text_ptr: *const u8,
    text_len: usize,
    targets_ptr: *const u8,
    targets_len: usize,
    k: usize,
    out_ptr: *mut *mut u8,
    out_len: *mut usize,
) -> i32 {
    if text_ptr.is_null() || targets_ptr.is_null() {
        return -1;
    }
    let text = unsafe { slice::from_raw_parts(text_ptr, text_len) };
    let targets = unsafe { slice::from_raw_parts(targets_ptr, targets_len) };
    let hits = scan_kmer_bytes(text, targets, k);
    return_string_buf(hits, out_ptr, out_len)
}

#[no_mangle]
pub extern "C" fn oc_pattern_mine_columnar(
    n_samples: usize,
    scores_ptr: *const f64,
    n_features: usize,
    names_nl_ptr: *const u8,
    names_nl_len: usize,
    flat_features_ptr: *const f64,
    lower_is_better: i32,
    top_fraction: f64,
    out_ptr: *mut *mut u8,
    out_len: *mut usize,
) -> i32 {
    if scores_ptr.is_null() || names_nl_ptr.is_null() || (n_features > 0 && flat_features_ptr.is_null()) {
        return -1;
    }
    let scores = unsafe { slice::from_raw_parts(scores_ptr, n_samples) };
    let names_bytes = unsafe { slice::from_raw_parts(names_nl_ptr, names_nl_len) };
    let names_str = match std::str::from_utf8(names_bytes) {
        Ok(s) => s,
        Err(_) => return -2,
    };
    let names: Vec<&str> = if names_str.is_empty() { Vec::new() } else { names_str.split('\n').collect() };
    if names.len() != n_features {
        return -3;
    }
    let flat = if n_features > 0 {
        unsafe { slice::from_raw_parts(flat_features_ptr, n_features.saturating_mul(n_samples)) }
    } else {
        &[]
    };
    let mut cols: Vec<&[f64]> = Vec::with_capacity(n_features);
    for fi in 0..n_features {
        cols.push(&flat[fi * n_samples..(fi + 1) * n_samples]);
    }
    let res = pattern_mine_columnar(scores, &names, &cols, lower_is_better != 0, top_fraction);
    return_string_buf(res, out_ptr, out_len)
}

#[no_mangle]
pub extern "C" fn oc_kmer_matcher_new(targets_ptr: *const u8, targets_len: usize, k: usize) -> *mut KmerMatcher {
    if targets_ptr.is_null() {
        return std::ptr::null_mut();
    }
    let targets = unsafe { slice::from_raw_parts(targets_ptr, targets_len) };
    Box::into_raw(Box::new(KmerMatcher::new(targets, k)))
}

#[no_mangle]
pub extern "C" fn oc_kmer_matcher_scan(
    matcher: *const KmerMatcher,
    text_ptr: *const u8,
    text_len: usize,
    out_ptr: *mut *mut u8,
    out_len: *mut usize,
) -> i32 {
    if matcher.is_null() || text_ptr.is_null() {
        return -1;
    }
    let m = unsafe { &*matcher };
    let text = unsafe { slice::from_raw_parts(text_ptr, text_len) };
    let hits = m.scan(text);
    return_string_buf(hits, out_ptr, out_len)
}

#[no_mangle]
pub extern "C" fn oc_kmer_matcher_free(matcher: *mut KmerMatcher) {
    if !matcher.is_null() {
        unsafe {
            let _ = Box::from_raw(matcher);
        }
    }
}

#[no_mangle]
pub extern "C" fn oc_srg_analyze_edges(
    v: u32,
    k: u32,
    lam: u32,
    mu: u32,
    edges_uv: *const i32,
    num_edges: usize,
    out_stats: *mut u64,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || out_stats.is_null() || (num_edges > 0 && edges_uv.is_null()) {
        return -1;
    }
    let mut adj = vec![0u128; vn];
    if num_edges > 0 {
        let pairs = unsafe { slice::from_raw_parts(edges_uv, num_edges.saturating_mul(2)) };
        for i in 0..num_edges {
            let u = pairs[2 * i];
            let w = pairs[2 * i + 1];
            if u < 0 || w < 0 || (u as usize) >= vn || (w as usize) >= vn || u == w {
                return -2;
            }
            adj[u as usize] |= 1u128 << (w as usize);
            adj[w as usize] |= 1u128 << (u as usize);
        }
    }
    let stats = match srg_analyze_u128(vn, k, lam, mu, &adj) {
        Ok(s) => s,
        Err(_) => return -2,
    };
    let out = unsafe { slice::from_raw_parts_mut(out_stats, 7) };
    out.copy_from_slice(&stats);
    0
}

#[no_mangle]
pub extern "C" fn oc_has_k_clique_edges(
    v: u32,
    edges_uv: *const i32,
    num_edges: usize,
    k: u32,
    complement: i32,
) -> i32 {
    let vn = v as usize;
    if vn == 0 || vn > 128 || (num_edges > 0 && edges_uv.is_null()) {
        return -1;
    }
    let mut adj = vec![0u128; vn];
    if num_edges > 0 {
        let pairs = unsafe { slice::from_raw_parts(edges_uv, num_edges.saturating_mul(2)) };
        for i in 0..num_edges {
            let u = pairs[2 * i];
            let w = pairs[2 * i + 1];
            if u < 0 || w < 0 || (u as usize) >= vn || (w as usize) >= vn || u == w {
                return -2;
            }
            adj[u as usize] |= 1u128 << (w as usize);
            adj[w as usize] |= 1u128 << (u as usize);
        }
    }
    if has_k_clique_u128(vn, &adj, k as usize, complement != 0) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn oc_verify_cnf_assignment(
    cnf_ptr: *const u8,
    cnf_len: usize,
    model_ptr: *const i32,
    model_len: usize,
) -> i32 {
    if cnf_ptr.is_null() || (model_len > 0 && model_ptr.is_null()) {
        return -1;
    }
    let cnf = unsafe { slice::from_raw_parts(cnf_ptr, cnf_len) };
    let model = if model_len > 0 {
        unsafe { slice::from_raw_parts(model_ptr, model_len) }
    } else {
        &[]
    };
    match verify_dimacs_cnf_model(cnf, model) {
        Ok(true) => 1,
        Ok(false) => 0,
        Err(_) => -2,
    }
}
