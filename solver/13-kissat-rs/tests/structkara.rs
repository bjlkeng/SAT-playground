//! The two steps behind the arithmetic pass (bead SAT-playground-skz.28),
//! both on by default since 2026-12-04 (bead SAT-playground-ayv.2; the stock
//! path of the test helpers names them off, so each test here turns on what
//! it tests).
//!
//! The Karatsuba step (`structkara`, `src/structkara.rs`): a check of the
//! generator's Karatsuba multiplier against a plain one is refuted with a
//! proof the two-stage gate accepts, whatever the plain design, the word
//! lengths and the variables' names; a Karatsuba side with a fault gets the
//! stock answer; the step is all or nothing under any work limit.
//!
//! The un-fuse step (`structarithunfuse`): two half adders in a row that
//! the cell finder reads as one full adder are taken apart, and the pass
//! then settles the 11 x 10 `lec_mult` check it declined.
//!
//! The formulas come from `tools/karatsuba_toy.py gen`, the step's mirror.

mod common;

use common::{run, solver_bin, Fixture};
use std::path::Path;
use std::process::Command;

fn root() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn gate(cnf: &Path, proof: &Path) -> String {
    let out = Command::new("python3").arg(root().join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// A formula of the toy generator.
fn toy(path: &Path, args: &[&str]) {
    let out = Command::new("python3")
        .arg(root().join("tools/karatsuba_toy.py"))
        .arg("gen")
        .args(&args[..2])
        .arg(path)
        .args(&args[2..])
        .output()
        .expect("run karatsuba_toy.py");
    assert!(out.status.success(), "karatsuba_toy.py gen {:?}: {}", args, String::from_utf8_lossy(&out.stderr));
}

/// The stock path plus the arithmetic pass and the given options, with a proof file.
fn run_with_proof(cnf: &Path, proof: &Path, options: &[&str]) -> String {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.arg("-n").args(common::STOCK_PATH).arg("--structarith=1").args(options).arg(cnf).arg(proof).output().expect("run sat-solver");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn status(stdout: &str) -> &str {
    stdout.lines().find(|l| l.starts_with("s ")).unwrap_or("s NONE")
}

#[test]
fn karatsuba_toys_are_refuted_with_checked_proofs() {
    let fx = Fixture::new("structkara_toys");
    // (sizes: one split; two levels; unequal lengths, the result cut to n + m
    // bits as the competition's files have it; the size of the smallest real
    // file. Each against another plain design, most with the variables renamed.)
    let cases: [(&str, &[&str], usize); 6] = [
        ("k4", &["4", "4"], 1),
        ("k6", &["6", "6", "--other", "wallace", "--renumber", "5"], 2),
        ("k76", &["7", "6", "--cut", "--other", "dadda", "--renumber", "7"], 4),
        ("k55", &["5", "5", "--other", "dadda", "--renumber", "12"], 2),
        ("k86", &["8", "6", "--cut", "--other", "wallace", "--renumber", "9"], 5),
        ("k1110", &["11", "10", "--cut", "--renumber", "3"], 9),
    ];
    for (name, args, splits) in cases {
        let cnf = fx.path(&format!("{}.cnf", name));
        let proof = fx.path(&format!("{}.proof", name));
        toy(&cnf, args);
        let out = run_with_proof(&cnf, &proof, &["--structkara=1"]);
        assert_eq!(status(&out), "s UNSATISFIABLE", "{}", name);
        let line = out.lines().find(|l| l.contains("structure pass: karatsuba:")).unwrap_or_else(|| panic!("{}: the step did not fire:\n{}", name, out));
        assert!(line.contains(&format!("of {} splits", splits)), "{}: {}", name, line);
        assert_eq!(gate(&cnf, &proof), "ok", "{}", name);
        // without the option the pass declines as it always did
        let off = run(&cnf, &["--structarith=1", "--conflicts=1"], &[]);
        assert!(off.stdout.contains("arithmetic: no adder miter") && !off.stdout.contains("karatsuba"), "{}", name);
    }
}

#[test]
fn a_faulty_karatsuba_side_gets_the_stock_answer() {
    let fx = Fixture::new("structkara_faults");
    // a small product left out, a small product doubled, a bit of a sum of
    // halves turned round, one gate changed: the two sides differ
    let cases: [(&str, &[&str]); 6] = [
        ("drop", &["6", "6", "--fault", "drop"]),
        ("dup", &["6", "6", "--fault", "dup", "--other", "wallace"]),
        ("invert", &["6", "6", "--fault", "invert", "--at", "1", "--renumber", "4"]),
        ("gate", &["6", "6", "--fault", "gate", "--at", "11", "--renumber", "2"]),
        ("gate2", &["7", "6", "--cut", "--fault", "gate", "--at", "5", "--other", "dadda"]),
        ("drop2", &["5", "5", "--fault", "drop", "--at", "7", "--renumber", "8"]),
    ];
    for (name, args) in cases {
        let cnf = fx.path(&format!("{}.cnf", name));
        toy(&cnf, args);
        let stock = run(&cnf, &[], &[]);
        let on = run(&cnf, &["--structarith=1", "--structkara=1", "--structarithunfuse=1"], &[]);
        assert_eq!(stock.status, "SATISFIABLE", "{}: the fault did not make the sides differ", name);
        assert_eq!(on.status, stock.status, "{}", name);
        assert!(!on.stdout.contains("karatsuba:"), "{}: the step fired on a faulty side", name);
    }
}

#[test]
fn the_karatsuba_step_is_all_or_nothing_under_a_work_limit() {
    let fx = Fixture::new("structkara_limit");
    let cnf = fx.path("k6.cnf");
    toy(&cnf, &["6", "6", "--other", "wallace", "--renumber", "5"]);
    // the pass's own limit swept across where the step starts and where it
    // ends: the answer is the same at every limit, a refutation the step
    // made passes the gate, and both outcomes are seen
    let (mut fired, mut declined) = (0, 0);
    let mut k = 1500;
    while k <= 2600 {
        let proof = fx.path(&format!("k6-{}.proof", k));
        let out = run_with_proof(&cnf, &proof, &["--structkara=1", &format!("--structarithticks={}", k)]);
        assert_eq!(status(&out), "s UNSATISFIABLE", "limit {}K", k);
        if out.contains("structure pass: karatsuba:") {
            fired += 1;
            assert_eq!(gate(&cnf, &proof), "ok", "limit {}K", k);
        } else {
            declined += 1;
        }
        k += if (1750..2150).contains(&k) { 10 } else { 50 };
    }
    assert!(fired > 0 && declined > 0, "the sweep saw {} runs with the step and {} without", fired, declined);
}

/// The formula at `from` with a chain of `length` gates on top of one of its
/// compared outputs, written to `to`. Every gate of the chain is "the gate
/// below it, and one input of the output's own gate", so each computes the
/// output once more and none is a copy of another. The top of the chain has
/// the smallest new number, the gate next to the output the largest.
fn with_a_chain(from: &Path, to: &Path, length: usize) {
    let text = std::fs::read_to_string(from).unwrap();
    let mut vars = 0i64;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("p cnf ") {
            vars = rest.split_whitespace().next().unwrap().parse().unwrap();
        } else if !line.starts_with('c') && !line.trim().is_empty() {
            let mut c: Vec<i64> = line.split_whitespace().map(|t| t.parse().unwrap()).collect();
            assert_eq!(c.pop(), Some(0), "one clause a line");
            clauses.push(c);
        }
    }
    let pairs: std::collections::HashSet<(i64, i64)> = clauses.iter().filter(|c| c.len() == 2).map(|c| (c[0].min(c[1]), c[0].max(c[1]))).collect();
    let implies = |o: i64, x: i64| pairs.contains(&((-o).min(x), (-o).max(x)));
    // "o is the and of a and b": the clauses (-o a), (-o b), (o -a -b)
    let gate_of = |o: i64| -> Option<(i64, i64)> {
        clauses.iter().filter(|c| c.len() == 3 && c.contains(&o)).find_map(|c| {
            let rest: Vec<i64> = c.iter().filter(|&&l| l != o).map(|&l| -l).collect();
            (implies(o, rest[0]) && implies(o, rest[1])).then(|| (rest[0], rest[1]))
        })
    };
    // a compared output: a variable that stands in three-literal clauses
    // with a variable of the one long clause, and is a gate itself
    let long: Vec<i64> = clauses.iter().find(|c| c.len() > 3).expect("the long clause").iter().map(|l| l.abs()).collect();
    let (out, (side, _)) = long
        .iter()
        .rev()
        .flat_map(|&x| clauses.iter().filter(move |c| c.len() == 3 && c.iter().any(|l| l.abs() == x)).flat_map(move |c| c.iter().map(|l| l.abs()).filter(move |&v| v != x)))
        .find_map(|v| gate_of(v).map(|g| (v, g)))
        .expect("a compared output that is a gate");
    let chain = |k: usize| vars + 1 + k as i64; // k = 0 is the top
    for k in 0..length {
        let (o, below) = (chain(k), if k + 1 < length { chain(k + 1) } else { out });
        clauses.push(vec![-o, below]);
        clauses.push(vec![-o, side]);
        clauses.push(vec![o, -below, -side]);
    }
    let mut text = format!("p cnf {} {}\n", vars + length as i64, clauses.len());
    for c in &clauses {
        for l in c {
            text.push_str(&l.to_string());
            text.push(' ');
        }
        text.push_str("0\n");
    }
    std::fs::write(to, text).unwrap();
}

#[test]
fn a_long_chain_of_gates_is_not_followed_to_its_end() {
    // 180,000 gates in a row above one compared output, each the output once
    // more. They have the output's values on every pattern, so each is tried
    // as the signal of that output's cell, the top of the chain first. A
    // cone is looked at 64 gates deep and no further: the step has to count
    // the gates before it goes down, on a list of its own and not on the
    // stack (it once followed the chain to its end and the run died there).
    let fx = Fixture::new("structkara_chain");
    let (small, cnf) = (fx.path("k4.cnf"), fx.path("k4-chain.cnf"));
    toy(&small, &["4", "4"]);
    let length = 180_000;
    with_a_chain(&small, &cnf, length);
    // the stack a process has by default: 8 MiB. The limit of the pass's
    // work is raised: the arithmetic pass in front needs 1.4G to decline
    // this formula, and the step runs in what is left.
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    cmd.env("SAT_STRUCT_DEBUG", "1");
    cmd.arg("-n").args(common::STOCK_PATH).args(["--structarith=1", "--structarithticks=100000000", "--structkara=1"]).arg(&cnf);
    unsafe {
        use std::os::unix::process::CommandExt;
        cmd.pre_exec(|| {
            let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            if libc::getrlimit(libc::RLIMIT_STACK, &mut r) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            r.rlim_cur = if r.rlim_max == libc::RLIM_INFINITY { 8 << 20 } else { r.rlim_max.min(8 << 20) };
            if libc::setrlimit(libc::RLIMIT_STACK, &r) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let out = cmd.output().expect("run sat-solver");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
    assert_eq!((out.status.code().unwrap_or(-1), status(&stdout)), (20, "s UNSATISFIABLE"), "the run did not end with an answer (-1: a signal ended it)");
    // the step came as far as laying its circuit over the file and stepped
    // aside there: the output has two signals now, itself and the nearest
    // gates of the chain
    assert!(!stdout.contains("karatsuba:"), "the step fired with two signals for one output");
    assert!(stderr.contains("structkara: no Karatsuba side of 4 by 4 bits"), "the step did not come to the chain:\n{}", stderr.lines().filter(|l| l.starts_with("structkara")).collect::<Vec<_>>().join("\n"));
    // the same formula without the chain is the step's
    let plain = run(&small, &["--structarith=1", "--structkara=1"], &[]);
    assert!(plain.stdout.contains("structure pass: karatsuba:"), "the toy without the chain");
}

#[test]
fn the_steps_leave_other_formulas_alone() {
    let fx = Fixture::new("structkara_other");
    // a pigeonhole formula and a plain-against-plain check: no Karatsuba
    // side, the same answer and the same pass line with the step on
    let php = fx.path("php.cnf");
    common::php(6, &php);
    let a = run(&php, &["--structarith=1"], &[]);
    let b = run(&php, &["--structarith=1", "--structkara=1", "--structarithunfuse=1"], &[]);
    assert_eq!(a.status, b.status);
    assert!(!b.stdout.contains("karatsuba"));
    let plain = fx.path("wc.cnf");
    toy(&plain, &["6", "6", "--first", "wallace", "--other", "column"]);
    let a = run(&plain, &["--structarith=1"], &[]);
    let b = run(&plain, &["--structarith=1", "--structkara=1", "--structarithunfuse=1"], &[]);
    assert_eq!(a.status, "UNSATISFIABLE");
    assert_eq!(b.status, "UNSATISFIABLE");
    let line = |r: &common::Run| r.stdout.lines().find(|l| l.contains("structure pass: arithmetic:")).map(str::to_string);
    assert_eq!(line(&a), line(&b));
    assert_eq!(a.work(), b.work(), "the pass fired by itself: the steps must not have run");
}

#[test]
fn two_half_adders_in_a_row_are_taken_apart() {
    // the 2024 track's lec_mult_DvW_11x10 (tests/fixtures): in its Wallace
    // side two half adders stand in a row, and the next cell holds a gate
    // "neither carry" that reads as the majority of the three
    let cnf = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lec_mult_DvW_11x10.cnf");
    let fx = Fixture::new("structarith_unfuse");
    let off = run(&cnf, &["--structarith=1", "--conflicts=1"], &[]);
    assert!(off.stdout.contains("arithmetic: no adder miter"), "{}", off.stdout);
    let same = run(&cnf, &["--structarith=1", "--structarithunfuse=0", "--conflicts=1"], &[]);
    assert_eq!(off.work(), same.work());
    let proof = fx.path("dvw.proof");
    let out = run_with_proof(&cnf, &proof, &["--structarithunfuse=1"]);
    assert_eq!(status(&out), "s UNSATISFIABLE");
    assert!(out.contains("arithmetic: two adder networks"), "{}", out);
    assert_eq!(gate(&cnf, &proof), "ok");
}

/// The binary's own defaults with the given options and a proof file.
fn shipped_with_proof(cnf: &Path, proof: &Path, options: &[&str]) -> String {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.arg("-n").args(options).arg(cnf).arg(proof).output().expect("run sat-solver");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn both_steps_are_on_by_default() {
    // (since 2026-12-04, the owner's call after the confirming run; bead
    // SAT-playground-ayv.2)  With no option at all a Karatsuba check and the
    // 11 x 10 check are refuted by the steps, with the answer, the stage's
    // lines, the work and the proof files of a run that is given the two
    // options; with both set to 0 the pass declines as it did.
    let fx = Fixture::new("structkara_default");
    let kara = fx.path("k6.cnf");
    toy(&kara, &["6", "6", "--other", "wallace", "--renumber", "5"]);
    let dvw = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lec_mult_DvW_11x10.cnf");
    let told = |out: &str| -> Vec<String> {
        out.lines().filter(|l| l.starts_with("s ") || l.contains("structure pass:") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    for (name, cnf, mark) in [("k6", kara.as_path(), "structure pass: karatsuba:"), ("dvw", dvw.as_path(), "arithmetic: two adder networks")] {
        let (plain, given) = (fx.path(&format!("{}.plain.proof", name)), fx.path(&format!("{}.given.proof", name)));
        let a = shipped_with_proof(cnf, &plain, &[]);
        let b = shipped_with_proof(cnf, &given, &["--structkara=1", "--structarithunfuse=1"]);
        assert_eq!(status(&a), "s UNSATISFIABLE", "{}", name);
        assert!(a.contains(mark), "{}: the step did not fire with no option:\n{}", name, a);
        assert!(told(&a).iter().any(|l| l.starts_with("c workclock ")), "{}: no work-clock line", name);
        assert_eq!(told(&a), told(&b), "{}", name);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| std::fs::read(format!("{}{}", p.display(), tail)).ok();
            assert!(!tail.is_empty() || file(&plain).is_some(), "{}: no proof file", name);
            assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", name, tail);
        }
        assert_eq!(gate(cnf, &plain), "ok", "{}", name);
        let off = common::run_shipped(cnf, &["--structkara=0", "--structarithunfuse=0", "--conflicts=1"], &[]);
        assert!(off.stdout.contains("arithmetic: no adder miter") && !off.stdout.contains("karatsuba"), "{}:\n{}", name, off.stdout);
    }
}
