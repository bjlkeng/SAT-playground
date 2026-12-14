//! The symmetry pass's lex-leader mode (bead SAT-playground-d96.31.10, option
//! `structsymlex`, off by default). Binary pigeonhole formulas (pigeon i's hole
//! a number of a few bits, as bphp_p23_h22 of the 2024 track) without a model
//! are refuted with a proof the gate accepts, with a model keep a model of the
//! input that names no helper variable; flipped literals are read; a tampered
//! proof is rejected; where the fixings are units (pigeonhole written one-hot)
//! the pass is the pass without the mode; a formula without rows sees the same
//! search; a matrix the mode declines leaves the pass as it was, the work
//! higher by the mode's own exactly; the mode keeps to the tick limit; and
//! under real memory limits a megabyte apart a run with the mode answers
//! wherever the run without it does.

mod common;

use common::{assert_same_trajectory, php, random_3sat, run, run_shipped, solver_bin, Fixture};
use std::io::Write as _;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("python3")
        .arg(root.join("tools/proof_gate.py"))
        .arg(cnf)
        .arg(proof)
        .output()
        .expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// Binary pigeonhole: pigeon i's hole is a number of `bits` bits, variables
/// bits*i+1 .. bits*i+bits (the first the most significant); a clause forbids
/// every value from `holes` up, and for every two pigeons and every hole a
/// clause says they do not both take it. With `flip` a fixed half of the
/// variables is negated throughout. No model when pigeons > holes.
fn bphp(pigeons: usize, holes: usize, bits: usize, flip: bool) -> (i64, Vec<Vec<i64>>) {
    let var = |i: usize, k: usize| (bits * i + k + 1) as i64;
    let lit = |v: i64| if flip && (v.wrapping_mul(0x9E37_79B9) >> 7) & 1 == 1 { -v } else { v };
    let is_not = |i: usize, value: usize| -> Vec<i64> { (0..bits).map(|k| if (value >> (bits - 1 - k)) & 1 == 1 { -lit(var(i, k)) } else { lit(var(i, k)) }).collect() };
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for i in 0..pigeons {
        for value in holes..(1 << bits) {
            clauses.push(is_not(i, value));
        }
    }
    for i in 0..pigeons {
        for j in i + 1..pigeons {
            for value in 0..holes {
                let mut c = is_not(i, value);
                c.extend(is_not(j, value));
                clauses.push(c);
            }
        }
    }
    ((pigeons * bits) as i64, clauses)
}

fn write_cnf(path: &Path, vars: i64, clauses: &[Vec<i64>]) {
    let mut f = std::fs::File::create(path).expect("create cnf");
    writeln!(f, "p cnf {} {}", vars, clauses.len()).unwrap();
    for c in clauses {
        for l in c {
            write!(f, "{} ", l).unwrap();
        }
        writeln!(f, "0").unwrap();
    }
}

/// The binary with `shipped` (its own defaults) or the stock path plus the
/// symmetry pass, then `options`, the model printed, with or without a proof
/// file and a tick limit: (stdout, exit code).
fn solve(cnf: &Path, shipped: bool, options: &[&str], proof: Option<&Path>, limit: Option<u64>) -> (String, i32) {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if let Some(l) = limit {
        cmd.env("SAT_LIMIT_TICKS", l.to_string());
    }
    if !shipped {
        cmd.args(common::STOCK_PATH).arg("--structsym=1");
    }
    cmd.args(options).arg(cnf);
    if let Some(p) = proof {
        cmd.arg(p);
    }
    let out = cmd.output().expect("run sat-solver");
    (String::from_utf8_lossy(&out.stdout).into_owned(), out.status.code().unwrap_or(-1))
}

fn status(stdout: &str) -> String {
    stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default()
}

/// The mode's line, `c structsymlex ...`, as key=value fields.
fn lex_line(stdout: &str) -> Option<std::collections::BTreeMap<String, String>> {
    stdout.lines().find_map(|l| l.strip_prefix("c structsymlex ")).map(|rest| {
        rest.split_whitespace().filter_map(|t| t.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect()
    })
}

fn field(stdout: &str, key: &str) -> u64 {
    let line = lex_line(stdout).unwrap_or_else(|| panic!("no structsymlex line:\n{}", stdout));
    line.get(key).unwrap_or_else(|| panic!("no {} in the line {:?}", key, line)).parse().unwrap()
}

fn conflicts(stdout: &str) -> u64 {
    stdout.lines().find_map(|l| l.strip_prefix("c conflicts:")).and_then(|r| r.split_whitespace().next()).and_then(|v| v.parse().ok()).unwrap_or(u64::MAX)
}

fn work(stdout: &str) -> u64 {
    stdout
        .lines()
        .find_map(|l| l.strip_prefix("c workclock ").and_then(|r| r.split_whitespace().find_map(|t| t.strip_prefix("work=")).and_then(|v| v.parse().ok())))
        .expect("work= on the workclock line")
}

/// Every clause has a literal the printed model makes true, and the model
/// names no variable past the input's.
fn model_checks(stdout: &str, vars: i64, clauses: &[Vec<i64>]) {
    let mut lits: std::collections::HashSet<i64> = std::collections::HashSet::new();
    for line in stdout.lines().filter(|l| l.starts_with("v ")) {
        for tok in line[2..].split_whitespace() {
            let l: i64 = tok.parse().unwrap();
            if l != 0 {
                assert!(l.abs() <= vars, "the model names variable {}, past the input's {}", l.abs(), vars);
                lits.insert(l);
            }
        }
    }
    for c in clauses {
        assert!(c.iter().any(|l| lits.contains(l)), "clause {:?} is not satisfied by the model", c);
    }
}

#[test]
fn the_mode_is_off_by_default() {
    let fx = Fixture::new("symlex_off");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, false);
    write_cnf(&cnf, vars, &clauses);
    let plain = run_shipped(&cnf, &[], &[]);
    let zero = run_shipped(&cnf, &["--structsymlex=0"], &[]);
    assert_same_trajectory(&plain, &zero, "the binary's defaults against --structsymlex=0");
    assert!(!plain.stdout.contains("c structsymlex"), "a line of the mode with the option off");
    assert!(!plain.stdout.contains("lex-leader chains for"), "chains with the option off");
}

#[test]
fn binary_pigeonhole_without_a_model_is_refuted_with_a_checked_proof() {
    let fx = Fixture::new("symlex_refute");
    for (p, h, bits) in [(12usize, 11usize, 4usize), (23, 22, 5)] {
        let cnf = fx.path(&format!("bphp_{}_{}.cnf", p, h));
        let (vars, clauses) = bphp(p, h, bits, false);
        write_cnf(&cnf, vars, &clauses);
        for shipped in [false, true] {
            let proof = fx.path(&format!("bphp_{}_{}_{}.drat", p, h, shipped));
            let (out, _) = solve(&cnf, shipped, &["--structsymlex=1"], Some(&proof), None);
            assert_eq!(status(&out), "UNSATISFIABLE", "bphp({},{}) shipped {}:\n{}", p, h, shipped, out);
            let line = lex_line(&out).expect("the mode's line");
            assert_eq!(line["status"], "added", "bphp({},{}) shipped {}: {:?}", p, h, shipped, line);
            assert!(field(&out, "chains") >= (p - 2) as u64, "bphp({},{}) shipped {}: {:?}", p, h, shipped, line);
            assert!(conflicts(&out) < 5_000, "bphp({},{}) shipped {}: {} conflicts", p, h, shipped, conflicts(&out));
            assert_eq!(gate(&cnf, &proof), "ok", "bphp({},{}) shipped {}", p, h, shipped);
        }
    }
}

#[test]
fn the_chains_cut_the_search() {
    // 12 pigeons in 11 holes of 4 bits: the pass without the mode derives
    // "pigeon i is not in hole h" eleven times and the search needs tens of
    // thousands of conflicts; with the chains the numbers must be sorted, and
    // twelve sorted numbers do not fit into 0..10
    let fx = Fixture::new("symlex_cut");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, false);
    write_cnf(&cnf, vars, &clauses);
    let (without, _) = solve(&cnf, false, &[], None, None);
    let (with, _) = solve(&cnf, false, &["--structsymlex=1"], None, None);
    assert_eq!(status(&without), "UNSATISFIABLE");
    assert_eq!(status(&with), "UNSATISFIABLE");
    assert!(conflicts(&without) > 10_000, "the pass alone: {} conflicts", conflicts(&without));
    assert!(conflicts(&with) < 1_000, "with the chains: {} conflicts", conflicts(&with));
}

#[test]
fn binary_pigeonhole_with_a_model_keeps_a_model_of_the_input() {
    let fx = Fixture::new("symlex_model");
    for (p, h, bits) in [(12usize, 12usize, 4usize), (23, 23, 5), (6, 8, 3)] {
        let cnf = fx.path(&format!("bphp_{}_{}.cnf", p, h));
        let (vars, clauses) = bphp(p, h, bits, false);
        write_cnf(&cnf, vars, &clauses);
        for shipped in [false, true] {
            let (out, code) = solve(&cnf, shipped, &["--structsymlex=1"], None, None);
            assert_eq!(code, 10, "bphp({},{}) shipped {}:\n{}", p, h, shipped, out);
            model_checks(&out, vars, &clauses);
        }
    }
}

#[test]
fn flipped_literals_are_read() {
    let fx = Fixture::new("symlex_flip");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, true);
    write_cnf(&cnf, vars, &clauses);
    assert!(clauses.iter().flatten().any(|&l| l < 0 && clauses.iter().flatten().any(|&m| m == -l)), "both signs occur");
    let proof = fx.path("flip.drat");
    let (out, _) = solve(&cnf, false, &["--structsymlex=1"], Some(&proof), None);
    assert_eq!(status(&out), "UNSATISFIABLE", "{}", out);
    assert_eq!(lex_line(&out).unwrap()["status"], "added");
    assert!(conflicts(&out) < 1_000, "{} conflicts", conflicts(&out));
    assert_eq!(gate(&cnf, &proof), "ok");
    let sat = fx.path("bphp_sat.cnf");
    let (vars, clauses) = bphp(12, 12, 4, true);
    write_cnf(&sat, vars, &clauses);
    let (out, code) = solve(&sat, false, &["--structsymlex=1"], None, None);
    assert_eq!(code, 10, "{}", out);
    model_checks(&out, vars, &clauses);
}

#[test]
fn a_tampered_proof_is_rejected() {
    let fx = Fixture::new("symlex_tamper");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, false);
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("p.drat");
    let (out, _) = solve(&cnf, false, &["--structsymlex=1"], Some(&proof), None);
    assert_eq!(status(&out), "UNSATISFIABLE");
    assert_eq!(gate(&cnf, &proof), "ok");
    // the first dom step's witness sends its first variable to the wrong row
    let pbp = fx.path("p.drat.pbp");
    let text = std::fs::read_to_string(&pbp).unwrap();
    let at = text.find("\ndom ").expect("a dom step");
    let line_end = at + 1 + text[at + 1..].find('\n').unwrap();
    let line = &text[at + 1..line_end];
    let colon = line.find(" : ").unwrap();
    let witness = &line[colon + 3..];
    let first = witness.split(" -> ").nth(1).unwrap().split_whitespace().next().unwrap();
    let bad = if first.starts_with('~') { first[1..].to_string() } else { format!("~{}", first) };
    let tampered_line = format!("{} : {}", &line[..colon], witness.replacen(first, &bad, 1));
    let tampered = format!("{}{}{}", &text[..at + 1], tampered_line, &text[line_end..]);
    assert_ne!(tampered, text);
    std::fs::write(&pbp, tampered).unwrap();
    assert_ne!(gate(&cnf, &proof), "ok", "a wrong witness passed the gate");
}

#[test]
fn unit_fixings_come_first() {
    // pigeonhole written one-hot: every fixing is a unit and the pass refutes
    // the formula by itself, so the mode's point is never reached and the
    // run is the run without the mode
    let fx = Fixture::new("symlex_units");
    let cnf = fx.path("php7.cnf");
    php(7, &cnf);
    let plain = run(&cnf, &["--structsym=1"], &[]);
    let lex = run(&cnf, &["--structsym=1", "--structsymlex=1"], &[]);
    assert_eq!(plain.status, "UNSATISFIABLE");
    assert_same_trajectory(&plain, &lex, "one-hot pigeonhole, the mode on");
    let line = lex_line(&lex.stdout).expect("the mode's line");
    assert_eq!(line["status"], "none", "{:?}", line);
    assert_eq!(line["work"], "0", "{:?}", line);
}

#[test]
fn a_formula_without_rows_sees_the_same_search() {
    let fx = Fixture::new("symlex_norows");
    let cnf = fx.path("r.cnf");
    random_3sat(200, 4.2, 7, &cnf);
    let plain = run_shipped(&cnf, &[], &[]);
    let lex = run_shipped(&cnf, &["--structsymlex=1"], &[]);
    assert_same_trajectory(&plain, &lex, "random 3-SAT, the mode on");
    assert_eq!(lex_line(&lex.stdout).expect("the mode's line")["status"], "none");
}

#[test]
fn a_declined_matrix_leaves_the_pass_as_it_was() {
    // with room for two variables in the order no row of 4 bits fits: the
    // mode declines, and the pass goes on with its longer fixings as without
    // the mode; the search is the same and the work is higher by the mode's
    // own, exactly. Also under a limit of the pass so tight that the mode's
    // work would cut a fixing off if the pass's limits did not move on by it
    // (Codex review round 3: one clause instead of two, another search)
    let fx = Fixture::new("symlex_declined");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, false);
    write_cnf(&cnf, vars, &clauses);
    for tight in [&[][..], &["--structticks=2648", "--structmore=0"][..], &["--structticks=2660", "--structmore=0"][..]] {
        let mut off: Vec<&str> = vec!["--structsym=1"];
        off.extend_from_slice(tight);
        let mut on = off.clone();
        on.extend_from_slice(&["--structsymlex=1", "--structsymlexvars=2"]);
        let plain = run(&cnf, &off, &[]);
        let lex = run(&cnf, &on, &[]);
        let line = lex_line(&lex.stdout).expect("the mode's line");
        assert_eq!(line["status"], "declined", "{:?}: {:?}", tight, line);
        let own: u64 = line["work"].parse().unwrap();
        assert!(own > 0, "{:?}", line);
        let notes = |out: &str| out.lines().filter(|l| l.contains("structure pass: symmetry:")).map(|l| l.to_string()).collect::<Vec<_>>();
        assert_eq!(notes(&plain.stdout), notes(&lex.stdout), "{:?}: the pass derived something else", tight);
        assert_eq!(plain.status, lex.status, "{:?}", tight);
        for key in ["conflicts", "decisions", "propagations"] {
            assert_eq!(plain.stats.get(key), lex.stats.get(key), "{:?}: {}", tight, key);
        }
        assert_eq!(plain.workclock["ticks"] + own, lex.workclock["ticks"], "{:?}: the ticks differ by more than the mode's work", tight);
        assert_eq!(plain.work() + own, lex.work(), "{:?}: the work clock differs by more than the mode's work", tight);
    }
}

#[test]
fn the_mode_keeps_to_the_tick_limit() {
    // stopped at fractions of the run's own total, with and without a proof
    // file: no limit is passed by more than 10%, and every answer stands
    let fx = Fixture::new("symlex_limits");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(23, 22, 5, false);
    write_cnf(&cnf, vars, &clauses);
    for with_proof in [false, true] {
        let proof = fx.path("l.drat");
        let p = if with_proof { Some(proof.as_path()) } else { None };
        let (out, _) = solve(&cnf, false, &["--structsymlex=1"], p, None);
        assert_eq!(status(&out), "UNSATISFIABLE");
        let total = work(&out);
        for frac in [2u64, 5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95, 99] {
            let limit = total * frac / 100;
            let (st, _) = solve(&cnf, false, &["--structsymlex=1"], p, Some(limit));
            let w = work(&st);
            assert!(w <= limit + limit / 10, "proof {}: limit {} of {}: work {} ({})", with_proof, limit, total, w, status(&st));
            if status(&st) == "UNSATISFIABLE" && with_proof {
                assert_eq!(gate(&cnf, &proof), "ok", "limit {} of {}", limit, total);
            }
        }
    }
}

/// The run under a real address-space limit of `kb` kilobytes: (stdout,
/// stderr, exit code).
fn under(cnf: &Path, shipped: bool, options: &[&str], kb: u64) -> (String, String, i32) {
    under_with_proof(cnf, shipped, options, kb, None)
}

/// `under` with a proof file.
fn under_with_proof(cnf: &Path, shipped: bool, options: &[&str], kb: u64, proof: Option<&Path>) -> (String, String, i32) {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if !shipped {
        cmd.args(common::STOCK_PATH).arg("--structsym=1");
    }
    cmd.arg("--time=60").args(options).arg(cnf);
    if let Some(p) = proof {
        cmd.arg(p);
    }
    let bytes = kb << 10;
    unsafe {
        cmd.pre_exec(move || {
            let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
            if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let out = cmd.output().expect("run sat-solver");
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned(), out.status.code().unwrap_or(-1))
}

/// The least limit (megabytes) under which the binary starts and answers a
/// formula of one clause: below it the loader has no room for the program.
fn least_start(fx: &Fixture, shipped: bool) -> u64 {
    let one = fx.path("one.cnf");
    std::fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let starts = |mb: u64| under(&one, shipped, &[], mb << 10).2 == 10;
    let (mut low, mut high) = (1u64, 256u64);
    assert!(starts(high), "the solver starts under 256 MB");
    while high - low > 1 {
        let mid = (low + high) / 2;
        if starts(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    high
}

fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

#[test]
fn the_mode_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // under real limits a megabyte apart, on the stock path with the
    // symmetry pass and on the binary's own defaults: the run with the mode
    // either answers, and right, or dies outside every step (the search
    // itself, which the memory rules allow, and only below an eighth above
    // the least limit under which the run without the mode answers); from
    // there up it answers at every limit, until both runs have had all the
    // room they want four limits in a row. Twelve pigeons in eleven holes,
    // which both runs refute (23 in 22 has no answer without the mode)
    let fx = Fixture::new("symlex_room");
    let cnf = fx.path("bphp.cnf");
    let (vars, clauses) = bphp(12, 11, 4, false);
    write_cnf(&cnf, vars, &clauses);
    let _ = (vars, &clauses);
    // the third run asks for room for an order of 4,096 variables, swept
    // 128 KB apart
    for (shipped, extra, step_kb) in [(false, &[][..], 1024u64), (true, &[][..], 1024), (false, &["--structsymlexvars=4096"][..], 128)] {
        let mut with_mode: Vec<&str> = vec!["--structsymlex=1"];
        with_mode.extend_from_slice(extra);
        // the least limit under which the run without the mode answers
        let answers = |mb: u64| under(&cnf, shipped, &[], mb << 10).2 == 20;
        let (mut low, mut high) = (1u64, 2048u64);
        assert!(answers(high), "shipped {}: no answer under 2 GB", shipped);
        while high - low > 1 {
            let mid = (low + high) / 2;
            if answers(mid) {
                high = mid;
            } else {
                low = mid;
            }
        }
        let floor = high;
        let mut kb = least_start(&fx, shipped) << 10;
        let mut quiet = 0;
        let mut stood_aside = 0;
        while quiet < 4 {
            assert!(kb < 2048 << 10, "shipped {}: still short of room at 2 GB", shipped);
            let (on, on_err, code) = under(&cnf, shipped, &with_mode, kb);
            let here = format!("shipped {} {:?} under {} KB (the run without the mode answers from {} MB)", shipped, extra, kb, floor);
            match code {
                20 => assert!(on.lines().any(|l| l == "s UNSATISFIABLE"), "{}: no UNSATISFIABLE line", here),
                10 => panic!("{}: a model of a formula without one", here),
                _ => {
                    let step = on.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).map(|r| r.split_whitespace().next().unwrap_or("").to_string());
                    assert_eq!(step.as_deref(), Some("none"), "{}: died in a step, or not on memory:\n{}", here, on_err);
                    assert!(kb < (floor + floor / 8 + 1) << 10, "{}: died:\n{}", here, on_err);
                }
            }
            stood_aside += on.contains("c structsymlex status=no-room") as u32;
            let room = on.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room") || l.contains("status=short-of-room"));
            quiet = if code == 20 && !room && on.contains("c structsymlex status=added") { quiet + 1 } else { 0 };
            kb += step_kb;
        }
        // (the stage asks for room for its passes before they run, a quarter
        // of the limit on top of its tables, and on a formula this small that
        // covers the mode's question: it stands aside at few limits or none)
        eprintln!("shipped {} {:?}: the run without the mode answers from {} MB, the mode stood aside for lack of room at {} limits", shipped, extra, floor, stood_aside);
    }
}

/// The AND network y_rc = a_r and b_c over `rows` by `cols`, the y's numbered
/// first, row by row (any two rows, a_r with its y's, can be exchanged, and
/// any two columns, b_c with its y's: two matrices that share the y's), and
/// with `random` a part of random three-literal clauses over other variables
/// that has no model (seven clauses a variable) and no symmetry.
fn and_grid(rows: usize, cols: usize, random: usize) -> (i64, Vec<Vec<i64>>) {
    let y = |r: usize, c: usize| (r * cols + c + 1) as i64;
    let a = |r: usize| (rows * cols + r + 1) as i64;
    let b = |c: usize| (rows * cols + rows + c + 1) as i64;
    let nv = (rows * cols + rows + cols) as i64;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for r in 0..rows {
        for c in 0..cols {
            clauses.push(vec![-y(r, c), a(r)]);
            clauses.push(vec![-y(r, c), b(c)]);
            clauses.push(vec![y(r, c), -a(r), -b(c)]);
        }
    }
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = |bound: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % bound
    };
    for _ in 0..7 * random {
        let mut vs: Vec<i64> = Vec::new();
        while vs.len() < 3 {
            let v = nv + 1 + next(random as u64) as i64;
            if !vs.contains(&v) {
                vs.push(v);
            }
        }
        clauses.push(vs.iter().map(|&v| if next(2) == 0 { v } else { -v }).collect());
    }
    (nv + random as i64, clauses)
}

#[test]
fn the_order_is_final_before_any_chain_is_written() {
    // two matrices that share variables, the first cut by the cap: the
    // second places variables the first one's exchanges move, and every
    // chain's dom step needs a term for each of them (Codex review round 1:
    // the chains of the first matrix were built before, and VeriPB rejected
    // the proof). A random part without a model makes the proof be checked
    let fx = Fixture::new("symlex_overlap");
    let cnf = fx.path("grid.cnf");
    let (vars, clauses) = and_grid(5, 3, 40);
    write_cnf(&cnf, vars, &clauses);
    for cap in ["8", "11", "1024"] {
        let proof = fx.path(&format!("grid_{}.drat", cap));
        let opt = format!("--structsymlexvars={}", cap);
        let (out, _) = solve(&cnf, false, &["--structsymlex=1", &opt], Some(&proof), None);
        assert_eq!(status(&out), "UNSATISFIABLE", "cap {}:\n{}", cap, out);
        let line = lex_line(&out).expect("the mode's line");
        assert_eq!(line["status"], "added", "cap {}: {:?}", cap, line);
        assert_eq!(line["matrices"], "2", "cap {}: {:?}", cap, line);
        assert_eq!(gate(&cnf, &proof), "ok", "cap {}", cap);
    }
}

#[test]
fn a_large_order_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // four rows of 1,024 AND gates: an order of 4,096 variables (the cap's
    // largest value), its powers of two up to 1,233 digits, with a proof file
    // and without one (Codex review rounds 1 and 2: with a proof the block
    // took more than the mode had asked for; without one the powers were
    // built and not asked for; in both, runs died in the stage where the run
    // without the mode answered). Under real limits a megabyte apart the run
    // with the mode answers wherever the run without it does, but for a death
    // outside every step below an eighth above the least limit of the run
    // without it
    let fx = Fixture::new("symlex_bigorder");
    let cnf = fx.path("grid.cnf");
    let (vars, clauses) = and_grid(4, 1024, 0);
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("p.drat");
    let with_mode = ["--structsymlex=1", "--structsymlexvars=4096"];
    for p in [Some(proof.as_path()), None] {
        let (free, _, code) = under_with_proof(&cnf, false, &with_mode, 4 << 20, p);
        assert_eq!(code, 10, "proof {}: no answer under 4 GB:\n{}", p.is_some(), free);
        model_checks(&free, vars, &clauses);
        assert_eq!(lex_line(&free).expect("the mode's line")["vars"], "4096", "{}", free);
        let answers = |mb: u64| under_with_proof(&cnf, false, &[], mb << 10, p).2 == 10;
        let (mut low, mut high) = (1u64, 2048u64);
        assert!(answers(high));
        while high - low > 1 {
            let mid = (low + high) / 2;
            if answers(mid) {
                high = mid;
            } else {
                low = mid;
            }
        }
        let floor = high;
        let mut mb = least_start(&fx, false);
        let mut quiet = 0;
        while quiet < 4 {
            assert!(mb < 2048, "proof {}: still short of room at 2 GB", p.is_some());
            let (on, on_err, code) = under_with_proof(&cnf, false, &with_mode, mb << 10, p);
            let here = format!("proof {} under {} MB (the run without the mode answers from {} MB)", p.is_some(), mb, floor);
            if code == 10 {
                model_checks(&on, vars, &clauses);
            } else {
                let step = on.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).map(|r| r.split_whitespace().next().unwrap_or("").to_string());
                assert_eq!(step.as_deref(), Some("none"), "{}: died in a step, or not on memory:\n{}\n{}", here, tail(&on), on_err);
                assert!(mb < floor + floor / 8 + 1, "{}: died:\n{}", here, on_err);
            }
            quiet = if code == 10 && on.contains("c structsymlex status=added") { quiet + 1 } else { 0 };
            mb += 1;
        }
    }
}

fn tail(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(12)..].join("\n")
}

/// The stock path plus the symmetry pass and the parity engine, then
/// `options`, stopped at the first conflict: the number of XOR constraints
/// the engine reads ("c parity engine: N XOR constraints"), 0 when none.
fn xors_read(cnf: &Path, options: &[&str]) -> u64 {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    cmd.args(common::STOCK_PATH).arg("--structsym=1").arg("--gauss=1").arg("--conflicts=0").args(options).arg(cnf);
    let out = String::from_utf8_lossy(&cmd.output().expect("run sat-solver").stdout).into_owned();
    out.lines().find_map(|l| l.strip_prefix("c parity engine: ")).and_then(|r| r.split_whitespace().next()).and_then(|v| v.parse().ok()).unwrap_or(0)
}

#[test]
fn the_xor_reading_keeps_its_allowance_after_a_decline() {
    // the XOR reading for the parity engine comes after the symmetry pass and
    // has the stage's base limit: where the mode works and writes nothing,
    // that limit moves on by the mode's work, so the reading gets what it
    // would have had without the mode (Codex review round 4: 80 constraints
    // read without the mode, none with it). Twelve pigeons in eleven holes
    // and 80 XOR constraints over 60 other variables; around the least limit
    // under which the reading takes them all, the mode makes no difference
    let fx = Fixture::new("symlex_xors");
    let cnf = fx.path("bx.cnf");
    let (vars, mut clauses) = bphp(12, 11, 4, false);
    let mut seed: u64 = 3;
    let mut next = |bound: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) % bound
    };
    for _ in 0..80 {
        let mut vs: Vec<i64> = Vec::new();
        while vs.len() < 3 {
            let v = vars + 1 + next(60) as i64;
            if !vs.contains(&v) {
                vs.push(v);
            }
        }
        let parity = next(2);
        for m in 0..8u64 {
            let c: Vec<i64> = (0..3).map(|k| if (m >> k) & 1 == 1 { vs[k] } else { -vs[k] }).collect();
            if c.iter().filter(|&&l| l < 0).count() as u64 % 2 == parity {
                clauses.push(c);
            }
        }
    }
    write_cnf(&cnf, vars + 60, &clauses);
    let full = xors_read(&cnf, &[]);
    assert_eq!(full, 80, "the reading takes all 80 constraints with the default limit");
    let at = |k: u64| xors_read(&cnf, &[&format!("--structticks={}", k), "--structsymlexvars=2"]);
    let (mut low, mut high) = (1u64, 1_000_000u64);
    assert_eq!(at(high), full);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if at(mid) == full {
            high = mid;
        } else {
            low = mid;
        }
    }
    for k in high.saturating_sub(8)..=high + 8 {
        let limit = format!("--structticks={}", k);
        let off = xors_read(&cnf, &[&limit, "--structsymlexvars=2"]);
        let on = xors_read(&cnf, &[&limit, "--structsymlexvars=2", "--structsymlex=1"]);
        assert_eq!(off, on, "under {}K: {} constraints read without the mode, {} with it", k, off, on);
    }
}

#[test]
fn a_question_the_mode_is_refused_ends_the_mode_alone() {
    // a "no" to one of the mode's questions about memory ends the mode and
    // nothing else: the symmetry pass goes on with the fixings it makes
    // without the mode (Codex review round 4: the "no" raised the stage's
    // stop flag, and the pass ended after one fixing of three). Four rows of
    // 1,024 AND gates, and for every two rows a clause (a_r | a_s | w), whose
    // fixings have two literals; a proof file, and the solver's own memory
    // limit (`--memlimit`) from where the stage runs to where the mode has
    // room for its order of 4,096 variables
    let fx = Fixture::new("symlex_refused");
    let cnf = fx.path("grid.cnf");
    let (vars, mut clauses) = and_grid(4, 1024, 0);
    let w = vars + 1;
    for r in 0..4i64 {
        for s in r + 1..4 {
            clauses.push(vec![4 * 1024 + r + 1, 4 * 1024 + s + 1, w]);
        }
    }
    write_cnf(&cnf, w, &clauses);
    let notes = |out: &str| out.lines().filter(|l| l.contains("structure pass: symmetry:") && !l.contains("lex-leader")).map(|l| l.to_string()).collect::<Vec<_>>();
    let mut refused = 0;
    for mb in (16..=64).step_by(2) {
        let limit = format!("--memlimit={}", mb);
        let proof = fx.path(&format!("p{}.drat", mb));
        let (off, off_code) = solve(&cnf, false, &[&limit], Some(&proof), None);
        let (on, on_code) = solve(&cnf, false, &[&limit, "--structsymlex=1", "--structsymlexvars=4096"], Some(&proof), None);
        assert_eq!(off_code, 10, "under {} MB without the mode:\n{}", mb, off);
        assert_eq!(on_code, 10, "under {} MB with the mode:\n{}", mb, on);
        model_checks(&on, w, &clauses);
        if on.contains("c structsymlex status=no-room") {
            refused += 1;
            assert_eq!(notes(&off), notes(&on), "under {} MB: the pass derived something else after the mode's \"no\"", mb);
        }
    }
    assert!(refused > 0, "no limit where the mode was refused");
}
