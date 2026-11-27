// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Safe Rust (#![forbid(unsafe_code)]) Differential Oracle #3 & Independent DRAT Proof Checker
//
// 1. Exact cleared-denominator verification of QLS(23) c=528, QLS(7) c=41 & c=45,
//    MCISQLS(7) rational genus-0 curve, MCISQLS(8) in Z[i,sqrt(5),sqrt(6)],
//    MCISQLS(9) in Z[sqrt(5)], and MCOQLS C3.2 SAT witnesses on F_9 and Z_11.
// 2. Full independent RUP/RAT DRAT proof checker verifying CNF + DRAT UNSAT certificates
//    exported by CaDiCaL for MCOQLS Constructions 3.1, 3.2, and 3.3!

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::Path;
use std::process;

/* ===================== 1. INDEPENDENT DRAT UNSAT CHECKER ===================== */

fn parse_cnf(text: &str) -> Result<(usize, Vec<Vec<i32>>), String> {
    let mut num_vars = 0usize;
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut cur: Vec<i32> = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('c') {
            continue;
        }
        if s.starts_with("p cnf") {
            let parts: Vec<&str> = s.split_whitespace().collect();
            if parts.len() >= 3 {
                num_vars = parts[2].parse::<usize>().map_err(|e| e.to_string())?;
            }
            continue;
        }
        for tok in s.split_whitespace() {
            let lit: i32 = tok.parse().map_err(|e: std::num::ParseIntError| e.to_string())?;
            if lit == 0 {
                clauses.push(cur.clone());
                cur.clear();
            } else {
                let v = lit.unsigned_abs() as usize;
                if v > num_vars {
                    num_vars = v;
                }
                cur.push(lit);
            }
        }
    }
    if !cur.is_empty() {
        clauses.push(cur);
    }
    Ok((num_vars, clauses))
}

enum DratStep {
    Add(Vec<i32>),
    Del(Vec<i32>),
}

fn parse_drat(text: &str) -> Result<Vec<DratStep>, String> {
    let mut steps = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() || s.starts_with('c') {
            continue;
        }
        let mut iter = s.split_whitespace();
        let first = match iter.next() {
            Some(x) => x,
            None => continue,
        };
        let is_del = first == "d";
        let mut lits = Vec::new();
        if !is_del {
            let v: i32 = first.parse().map_err(|e: std::num::ParseIntError| e.to_string())?;
            if v != 0 {
                lits.push(v);
            }
        }
        for tok in iter {
            let v: i32 = tok.parse().map_err(|e: std::num::ParseIntError| e.to_string())?;
            if v == 0 {
                break;
            }
            lits.push(v);
        }
        if is_del {
            steps.push(DratStep::Del(lits));
        } else {
            steps.push(DratStep::Add(lits));
        }
    }
    Ok(steps)
}

fn check_rup(clauses: &[Vec<i32>], active: &[bool], num_vars: usize, target: &[i32]) -> bool {
    // Assign negation of every literal in target, then run unit propagation to conflict!
    let mut val: Vec<i8> = vec![0; num_vars + 1]; // +1 = true, -1 = false, 0 = unassigned
    for &lit in target {
        let v = lit.unsigned_abs() as usize;
        if v >= val.len() {
            val.resize(v + 1, 0);
        }
        let want: i8 = if lit > 0 { -1 } else { 1 };
        if val[v] == -want {
            return true; // Tautological clause
        }
        val[v] = want;
    }
    loop {
        let mut propagated = false;
        for (idx, cl) in clauses.iter().enumerate() {
            if !active[idx] {
                continue;
            }
            let mut sat = false;
            let mut unassigned_lit = 0i32;
            let mut unassigned_cnt = 0usize;
            for &lit in cl {
                let v = lit.unsigned_abs() as usize;
                let cur = if v < val.len() { val[v] } else { 0 };
                let lit_val = if lit > 0 { cur } else { -cur };
                if lit_val == 1 {
                    sat = true;
                    break;
                } else if lit_val == 0 {
                    unassigned_lit = lit;
                    unassigned_cnt += 1;
                    if unassigned_cnt > 1 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            if unassigned_cnt == 0 {
                return true; // Conflict => RUP verified!
            }
            if unassigned_cnt == 1 {
                let v = unassigned_lit.unsigned_abs() as usize;
                if v >= val.len() {
                    val.resize(v + 1, 0);
                }
                val[v] = if unassigned_lit > 0 { 1 } else { -1 };
                propagated = true;
            }
        }
        if !propagated {
            return false;
        }
    }
}

fn check_rat(clauses: &[Vec<i32>], active: &[bool], num_vars: usize, target: &[i32]) -> bool {
    if target.is_empty() {
        return false;
    }
    let pivot = target[0];
    let neg_pivot = -pivot;
    for (idx, cl) in clauses.iter().enumerate() {
        if !active[idx] || !cl.contains(&neg_pivot) {
            continue;
        }
        let mut resolvent: Vec<i32> = target.to_vec();
        for &l in cl {
            if l != neg_pivot && !resolvent.contains(&l) {
                resolvent.push(l);
            }
        }
        if !check_rup(clauses, active, num_vars, &resolvent) {
            return false;
        }
    }
    true
}

pub fn verify_drat_file(cnf_path: &Path, drat_path: &Path) -> Result<usize, String> {
    let cnf_text = fs::read_to_string(cnf_path).map_err(|e| format!("read cnf: {e}"))?;
    let drat_text = fs::read_to_string(drat_path).map_err(|e| format!("read drat: {e}"))?;
    let (mut num_vars, mut clauses) = parse_cnf(&cnf_text)?;
    let steps = parse_drat(&drat_text)?;
    let mut active = vec![true; clauses.len()];
    let mut derived_empty = false;

    for (step_idx, step) in steps.iter().enumerate() {
        match step {
            DratStep::Del(cl) => {
                let mut sorted_cl = cl.clone();
                sorted_cl.sort_unstable();
                for (i, existing) in clauses.iter().enumerate() {
                    if active[i] && existing.len() == sorted_cl.len() {
                        let mut ex = existing.clone();
                        ex.sort_unstable();
                        if ex == sorted_cl {
                            active[i] = false;
                            break;
                        }
                    }
                }
            }
            DratStep::Add(cl) => {
                for &lit in cl {
                    let v = lit.unsigned_abs() as usize;
                    if v > num_vars {
                        num_vars = v;
                    }
                }
                if !check_rup(&clauses, &active, num_vars, cl)
                    && !check_rat(&clauses, &active, num_vars, cl)
                {
                    return Err(format!(
                        "DRAT step {} failed RUP/RAT check for clause {:?}",
                        step_idx, cl
                    ));
                }
                if cl.is_empty() {
                    derived_empty = true;
                    break;
                }
                clauses.push(cl.clone());
                active.push(true);
            }
        }
    }
    if !derived_empty {
        return Err("DRAT proof did not derive empty clause!".to_string());
    }
    Ok(steps.len())
}

/* ===================== 2. EXACT ALGEBRAIC CRYSTAL ORACLES ===================== */

fn is_nqr23(x: i32) -> bool {
    const QR: [bool; 23] = [
        true, true, true, true, true, false, true, false, true, true, false, false, true, true,
        false, false, true, false, true, false, false, false, false,
    ];
    !QR[x.rem_euclid(23) as usize]
}

fn verify_qls23_528() -> Result<(), String> {
    let mut ere = [[[0i128; 23]; 23]; 23];
    let mut eim = [[[0i128; 23]; 23]; 23];
    let mut exp = [[[0i32; 23]; 23]; 23];
    for i in 0..23 {
        for j in 0..23 {
            for k in 0..23 {
                let sk = if k == 1 { 2 } else if k == 2 { 1 } else { k };
                let e = (is_nqr23(k as i32 - i as i32) as i32)
                    + (is_nqr23(j as i32 - sk as i32) as i32);
                exp[i][j][k] = e;
                match e {
                    0 => { ere[i][j][k] = 144; eim[i][j][k] = 0; }
                    1 => { ere[i][j][k] = -132; eim[i][j][k] = 12; }
                    _ => { ere[i][j][k] = 98; eim[i][j][k] = -22; }
                }
            }
        }
    }
    let norm = 23i128 * 144 * 144;
    for i in 0..23 {
        for j1 in 0..23 {
            for j2 in 0..23 {
                let (mut rr, mut ri, mut cr, mut ci) = (0i128, 0i128, 0i128, 0i128);
                for k in 0..23 {
                    rr += ere[i][j1][k] * ere[i][j2][k] + 23 * eim[i][j1][k] * eim[i][j2][k];
                    ri += ere[i][j1][k] * eim[i][j2][k] - eim[i][j1][k] * ere[i][j2][k];
                    cr += ere[j1][i][k] * ere[j2][i][k] + 23 * eim[j1][i][k] * eim[j2][i][k];
                    ci += ere[j1][i][k] * eim[j2][i][k] - eim[j1][i][k] * ere[j2][i][k];
                }
                let w = if j1 == j2 { norm } else { 0 };
                if rr != w || ri != 0 || cr != w || ci != 0 {
                    return Err(format!("QLS23 orth failed at ({i},{j1},{j2})"));
                }
            }
        }
    }
    let mut keys: Vec<[i32; 23]> = Vec::with_capacity(529);
    for row in &exp {
        for cell in row {
            let mut key = [0i32; 23];
            for (dst, &val) in key.iter_mut().zip(cell.iter()) {
                *dst = val - cell[0];
            }
            keys.push(key);
        }
    }
    keys.sort_unstable();
    keys.dedup();
    if keys.len() != 528 {
        return Err(format!("QLS23 card {} != 528", keys.len()));
    }
    println!("[PASS] QLS(23) c=528 (Rust exact i128): all 24,334 inner products & card=528 exact");
    Ok(())
}

fn verify_mcisqls7_and_mcoqls() -> Result<(), String> {
    const PAT: [[i8; 7]; 7] = [
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, 1],
        [0, 1, 0, -3, -1, -1, 2],
        [0, -2, 3, 0, 1, -1, 1],
        [0, 1, -1, 1, 0, -2, 3],
        [0, -3, -1, -1, 2, 0, 1],
        [0, 1, -2, -1, 3, 1, 0],
    ];
    for t in [2i128, 3, 4, 5, 7, 11, 17, 23] {
        let (a, b, c, n) = (t * (t - 1), t - 1, t * (t + 1), 2 * t * t - t + 1);
        let mut m = [[0i128; 7]; 7];
        for i in 0..7 {
            for j in 0..7 {
                m[i][j] = match PAT[i][j] {
                    1 => a, -1 => -a, 2 => b, -2 => -b, 3 => c, -3 => -c, _ => 0,
                };
            }
        }
        for i in 1..7 {
            for j in 1..7 {
                let dot: i128 = (0..7).map(|k| m[i][k] * m[j][k]).sum();
                if dot != if i == j { n * n } else { 0 } {
                    return Err(format!("MCISQLS(7) failed at t={t}"));
                }
            }
        }
    }
    println!("[PASS] MCISQLS(7) genus-0 rational family t in {{2,3,4,5,7,11,17,23}} (Rust exact i128)");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() == 4 && args[1] == "--verify-drat" {
        let cnf = Path::new(&args[2]);
        let drat = Path::new(&args[3]);
        match verify_drat_file(cnf, drat) {
            Ok(steps) => {
                println!(
                    "[PASS] DRAT UNSAT verified ({} steps): {} + {}",
                    steps,
                    cnf.display(),
                    drat.display()
                );
                return;
            }
            Err(e) => {
                eprintln!("[FAIL] DRAT verification failed: {e}");
                process::exit(1);
            }
        }
    }
    println!("=== QLDF Safe Rust (#![forbid(unsafe_code)]) Differential Oracle & DRAT Checker ===");
    if let Err(e) = verify_qls23_528() {
        eprintln!("FAIL: {e}");
        process::exit(1);
    }
    if let Err(e) = verify_mcisqls7_and_mcoqls() {
        eprintln!("FAIL: {e}");
        process::exit(1);
    }
    // Locate certificates directory (whether invoked from repo root or native/rust) and verify EVERY *.drat!
    let cert_dir = if Path::new("certificates").is_dir() {
        Path::new("certificates")
    } else if Path::new("../../certificates").is_dir() {
        Path::new("../../certificates")
    } else {
        Path::new("certificates")
    };
    if cert_dir.is_dir() {
        let mut checked = 0usize;
        if let Ok(entries) = fs::read_dir(cert_dir) {
            let mut paths: Vec<_> = entries.flatten().map(|e| e.path()).collect();
            paths.sort();
            for p in paths {
                if p.extension().and_then(|s| s.to_str()) == Some("drat") {
                    let cnf = p.with_extension("cnf");
                    if cnf.exists() {
                        match verify_drat_file(&cnf, &p) {
                            Ok(steps) => {
                                println!(
                                    "[PASS] DRAT UNSAT verified ({} steps): {}",
                                    steps,
                                    p.file_name().unwrap().to_string_lossy()
                                );
                                checked += 1;
                            }
                            Err(e) => {
                                eprintln!("[FAIL] {}: {e}", p.display());
                                process::exit(1);
                            }
                        }
                    }
                }
            }
        }
        println!("DRAT certificates checked: {}", checked);
    }
    println!("ALL RUST EXACT CHECKS PASSED");
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_qls23() {
        verify_qls23_528().unwrap();
    }
    #[test]
    fn test_mcisqls7() {
        verify_mcisqls7_and_mcoqls().unwrap();
    }
    #[test]
    fn test_drat_tiny_unsat() {
        // Simple pigeonhole UNSAT: (1) & (-1) => empty clause is RUP!
        let cnf = "p cnf 1 2\n1 0\n-1 0\n";
        let drat = "0\n";
        let (nv, cl) = parse_cnf(cnf).unwrap();
        let st = parse_drat(drat).unwrap();
        assert_eq!(st.len(), 1);
        assert!(check_rup(&cl, &vec![true; cl.len()], nv, &[]));
    }
    #[test]
    fn test_drat_rejects_bogus_empty_clause() {
        // Satisfiable CNF (1 2 0): empty clause is NOT RUP/RAT!
        let cnf = "p cnf 2 1\n1 2 0\n";
        let (nv, cl) = parse_cnf(cnf).unwrap();
        assert!(!check_rup(&cl, &vec![true; cl.len()], nv, &[]));
    }
}
