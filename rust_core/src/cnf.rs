#![forbid(unsafe_code)]

use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

pub const MAX_ALLOWED_VARS: usize = 50_000_000;
pub const MAX_HEADER_LINE_BYTES: usize = 4095;

#[derive(Debug, Clone)]
pub struct CnfFormula {
    pub num_vars: usize,
    pub num_clauses: usize,
    /// 1-indexed clauses (`clauses[0]` is empty placeholder).
    pub clauses: Vec<Vec<i32>>,
}

/// Strictly parse a DIMACS CNF file with zero UB, zero silent truncation, and no line-buffer limits on comments.
/// Rejects:
/// - SATLIB `%` truncation markers
/// - Duplicate or missing `p cnf <vars> <clauses>` header
/// - Header lines exceeding 4095 bytes
/// - Negative/out-of-range variable indices (`|lit| > num_vars`)
/// - Unterminated trailing clauses missing `0`
/// - Declared clause count mismatch
pub fn parse_dimacs_cnf_file(path: &Path) -> Result<CnfFormula, String> {
    let file = File::open(path).map_err(|e| format!("cannot open CNF file {}: {}", path.display(), e))?;
    let mut reader = BufReader::with_capacity(1 << 16, file);

    let mut saw_header = false;
    let mut num_vars: usize = 0;
    let mut declared_clauses: usize = 0;
    let mut clauses: Vec<Vec<i32>> = vec![Vec::new()]; // 1-indexed
    let mut cur_clause: Vec<i32> = Vec::new();
    let mut line_buf = Vec::new();
    let mut line_no: usize = 0;

    loop {
        line_buf.clear();
        let nread = reader
            .read_until(b'\n', &mut line_buf)
            .map_err(|e| format!("I/O error reading CNF line {}: {}", line_no + 1, e))?;
        if nread == 0 {
            break;
        }
        line_no += 1;

        // Trim leading ASCII whitespace for quick comment check without failing on arbitrary comment lengths
        let mut start = 0;
        while start < line_buf.len() && line_buf[start].is_ascii_whitespace() {
            start += 1;
        }
        if start == line_buf.len() {
            continue;
        }
        if line_buf[start] == b'c' && (start + 1 == line_buf.len() || line_buf[start + 1].is_ascii_whitespace()) {
            continue;
        }

        let line_str = std::str::from_utf8(&line_buf[start..])
            .map_err(|_| format!("invalid UTF-8 on CNF line {}", line_no))?
            .trim();
        if line_str.is_empty() {
            continue;
        }
        if line_str.contains('%') {
            return Err(format!("SATLIB '%' truncation marker forbidden on CNF line {}", line_no));
        }

        if line_str.starts_with("p ") || line_str == "p" {
            if line_buf.len() > MAX_HEADER_LINE_BYTES {
                return Err(format!("CNF header line {} exceeds {} bytes", line_no, MAX_HEADER_LINE_BYTES));
            }
            if saw_header {
                return Err(format!("duplicate 'p cnf' header on line {}", line_no));
            }
            let parts: Vec<&str> = line_str.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err(format!("malformed 'p cnf' header on line {}: {}", line_no, line_str));
            }
            let nv: i64 = parts[2]
                .parse()
                .map_err(|_| format!("invalid var count '{}' on line {}", parts[2], line_no))?;
            let nc: i64 = parts[3]
                .parse()
                .map_err(|_| format!("invalid clause count '{}' on line {}", parts[3], line_no))?;
            if nv < 0 || (nv as usize) > MAX_ALLOWED_VARS || nc <= 0 {
                return Err(format!("invalid CNF header bounds: vars={}, clauses={}", nv, nc));
            }
            num_vars = nv as usize;
            declared_clauses = nc as usize;
            clauses.reserve(declared_clauses);
            saw_header = true;
            continue;
        }

        if !saw_header {
            return Err(format!("clause literal before 'p cnf' header on line {}", line_no));
        }

        for tok in line_str.split_whitespace() {
            let lit: i64 = tok
                .parse()
                .map_err(|_| format!("non-integer literal '{}' on CNF line {}", tok, line_no))?;
            if lit == 0 {
                clauses.push(std::mem::take(&mut cur_clause));
            } else {
                let abs_l = lit.unsigned_abs();
                if abs_l > (num_vars as u64) || lit > (i32::MAX as i64) || lit <= (i32::MIN as i64) {
                    return Err(format!(
                        "literal {} out of declared variable range 1..={} on CNF line {}",
                        lit, num_vars, line_no
                    ));
                }
                let l_i32 = lit as i32;
                if !cur_clause.contains(&l_i32) {
                    cur_clause.push(l_i32);
                }
            }
        }
    }

    if !saw_header {
        return Err("missing 'p cnf' header".to_string());
    }
    if !cur_clause.is_empty() {
        return Err("unterminated clause missing trailing '0' at EOF".to_string());
    }
    let parsed_clauses = clauses.len() - 1;
    if parsed_clauses != declared_clauses {
        return Err(format!(
            "CNF declared {} clauses but parsed {}",
            declared_clauses, parsed_clauses
        ));
    }

    Ok(CnfFormula {
        num_vars,
        num_clauses: parsed_clauses,
        clauses,
    })
}
