//! The cutting-planes engine (bead SAT-playground-d96.31.1, src/cuts.rs,
//! `--cuts`, off by default): recovered cardinality constraints held in the
//! search, a second conflict analysis by generalized resolution, and the
//! cardinality constraints it learns kept and propagated.
//!
//! What must hold: pigeons in too few holes, written with pair clauses, are
//! refuted in a number of conflicts that grows with the holes and not
//! exponentially; the answer with the engine is the answer without it on
//! random formulas with and without a model; every constraint the engine
//! learns holds in a model of the formula; with the option off, or with
//! nothing recovered, or with a proof file, the search is the one without
//! the engine, step for step.

mod common;

use common::{assert_same_trajectory, php, random_3sat, run, solver_bin, Fixture, STOCK_PATH};
use std::fs;
use std::io::Write as _;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn write_cnf(path: &Path, vars: usize, clauses: &[Vec<i64>]) {
    let mut out = std::io::BufWriter::new(fs::File::create(path).expect("create cnf"));
    writeln!(out, "p cnf {} {}", vars, clauses.len()).unwrap();
    for c in clauses {
        writeln!(out, "{} 0", c.iter().map(|l| l.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    }
}

/// The engine's exit line as (key, value) pairs; empty when there is none.
fn engine_line(stdout: &str) -> std::collections::BTreeMap<String, u64> {
    let mut m = std::collections::BTreeMap::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("c cuts recovered=") {
            for tok in format!("recovered={}", rest).split_whitespace() {
                if let Some((k, v)) = tok.split_once('=') {
                    if let Ok(v) = v.parse::<u64>() {
                        m.insert(k.to_string(), v);
                    }
                }
            }
        }
    }
    m
}

/// The model of a run that printed its `v` lines.
fn model_of(stdout: &str) -> Vec<i64> {
    let mut m = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                let l: i64 = tok.parse().unwrap();
                if l != 0 {
                    m.push(l);
                }
            }
        }
    }
    m
}

fn satisfies(clauses: &[Vec<i64>], model: &[i64]) -> bool {
    let set: std::collections::HashSet<i64> = model.iter().copied().collect();
    clauses.iter().all(|c| c.iter().any(|l| set.contains(l)))
}

/// A run on the stock path that prints the model (the helpers pass `-n`).
fn run_model(cnf: &Path, options: &[&str], env: &[(&str, &str)]) -> (String, String, i32) {
    let mut cmd = Command::new(solver_bin());
    cmd.args(STOCK_PATH);
    for o in options {
        cmd.arg(o);
    }
    cmd.arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout, out.status.code().unwrap_or(-1))
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, per_cent: u64) -> bool {
        self.below(100) < per_cent
    }
}

/// Items and slots: each item needs one or two of a subset of the slots, a
/// slot holds at most one item (pair clauses) or at most two (a clause for
/// every three), and a few random short clauses on top. About half have a
/// model.
fn seating(seed: u64) -> (usize, Vec<Vec<i64>>) {
    let mut r = Lcg(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let p = 4 + r.below(6) as usize;
    let h = 3 + r.below(7) as usize;
    let x = |i: usize, j: usize| (i * h + j + 1) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for i in 0..p {
        let mut slots: Vec<usize> = (0..h).filter(|_| r.chance(85)).collect();
        if slots.is_empty() {
            slots.push(r.below(h as u64) as usize);
        }
        let lits: Vec<i64> = slots.iter().map(|&j| x(i, j)).collect();
        if lits.len() >= 3 && r.chance(40) {
            for skip in 0..lits.len() {
                cl.push(lits.iter().enumerate().filter(|(k, _)| *k != skip).map(|(_, &l)| l).collect());
            }
        } else {
            cl.push(lits);
        }
    }
    for j in 0..h {
        if r.chance(80) {
            for a in 0..p {
                for b in a + 1..p {
                    cl.push(vec![-x(a, j), -x(b, j)]);
                }
            }
        } else {
            for a in 0..p {
                for b in a + 1..p {
                    for c in b + 1..p {
                        cl.push(vec![-x(a, j), -x(b, j), -x(c, j)]);
                    }
                }
            }
        }
    }
    let n = p * h;
    for _ in 0..r.below(n as u64 / 2 + 1) {
        let k = 2 + r.below(2) as usize;
        let mut c: Vec<i64> = Vec::new();
        while c.len() < k.min(n) {
            let v = 1 + r.below(n as u64) as i64;
            if !c.iter().any(|l: &i64| l.abs() == v) {
                c.push(if r.chance(50) { v } else { -v });
            }
        }
        cl.push(c);
    }
    (n, cl)
}

#[test]
fn pigeons_are_refuted_in_a_number_of_conflicts_that_does_not_explode() {
    let fx = Fixture::new("cuts-php");
    // 12 pigeons in 11 holes: about 150,000 conflicts for the stock path at
    // 11 in 10, and more than a test should wait for at 12 in 11
    for n in [8usize, 11, 14] {
        let cnf = fx.path(&format!("php{}.cnf", n));
        php(n, &cnf);
        let with = run(&cnf, &["--cuts=1"], &[]);
        assert_eq!(with.status, "UNSATISFIABLE", "php {}", n);
        let e = engine_line(&with.stdout);
        assert_eq!(e.get("recovered").copied(), Some(n as u64), "php {}: one constraint a hole", n);
        assert!(e["kept"] >= 1, "php {}: the engine learned nothing", n);
        assert!(with.stats["conflicts"] <= 4 * n as u64, "php {}: {} conflicts", n, with.stats["conflicts"]);
        // the engine's work is on the clock when the run ends, however short
        // the run (review round 1: work under a threshold was never charged)
        assert!(e["ticks"] >= e["summed"], "php {}: {} ticks for {} literals summed", n, e["ticks"], e["summed"]);
        assert!(with.workclock["work"] >= e["ticks"]);
    }
    let cnf = fx.path("php8.cnf");
    let without = run(&cnf, &["--cuts=0"], &[]);
    assert_eq!(without.status, "UNSATISFIABLE");
    assert!(without.stats["conflicts"] > 1000, "the stock path needs thousands of conflicts for php 8");
}

#[test]
fn the_answer_is_the_one_without_the_engine_and_what_it_learns_holds_in_a_model() {
    let fx = Fixture::new("cuts-seating");
    let (mut sat, mut unsat, mut kept, mut forced) = (0, 0, 0u64, 0u64);
    for seed in 1..=120u64 {
        let (n, cl) = seating(seed);
        let cnf = fx.path(&format!("s{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        let (s0, out0, _) = run_model(&cnf, &["--cuts=0"], &[]);
        let (s1, out1, _) = run_model(&cnf, &["--cuts=1"], &[]);
        assert_eq!(s0, s1, "seed {}: the answers differ", seed);
        let e = engine_line(&out1);
        kept += e.get("kept").copied().unwrap_or(0);
        forced += e.get("propagations").copied().unwrap_or(0);
        assert_eq!(e.get("pending").copied().unwrap_or(0), 0, "seed {}: work of the engine that is not on the clock", seed);
        if s0 == "SATISFIABLE" {
            sat += 1;
            let m0 = model_of(&out0);
            assert!(satisfies(&cl, &m0), "seed {}: the model without the engine", seed);
            assert!(satisfies(&cl, &model_of(&out1)), "seed {}: the model with the engine", seed);
            // every constraint the engine holds or learns, against that model
            let mp = fx.path(&format!("s{}.model", seed));
            fs::write(&mp, m0.iter().map(|l| l.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
            let (s2, out2, code) = run_model(&cnf, &["--cuts=1"], &[("SAT_CUTS_MODEL", mp.to_str().unwrap())]);
            assert_ne!(code, 99, "seed {}: a learned constraint is broken by a model", seed);
            assert!(!out2.contains("BROKEN"), "seed {}", seed);
            assert_eq!(s2, "SATISFIABLE", "seed {}", seed);
            if let Some(line) = out2.lines().find(|l| l.contains("cuts model check:")) {
                assert!(line.contains(" 0 of "), "seed {}: a recovered constraint is broken: {}", seed, line);
            }
        } else {
            assert_eq!(s0, "UNSATISFIABLE", "seed {}", seed);
            unsat += 1;
        }
    }
    // the test tests something: both answers occur and the engine learned and forced
    assert!(sat >= 20 && unsat >= 20, "{} with a model, {} without", sat, unsat);
    assert!(kept >= 100 && forced >= 100, "{} constraints kept, {} literals forced", kept, forced);
}

#[test]
fn off_or_with_nothing_recovered_the_search_is_the_one_before() {
    let fx = Fixture::new("cuts-off");
    // nothing to recover in random 3-SAT: the option on changes nothing
    let cnf = fx.path("r.cnf");
    random_3sat(200, 4.26, 7, &cnf);
    let plain = run(&cnf, &[], &[]);
    let off = run(&cnf, &["--cuts=0"], &[]);
    assert_same_trajectory(&plain, &off, "random 3-SAT, the option off");
    // the engine takes its constraints from the count engine's readers, which
    // the shipped defaults run anyway (--card=1): beside them the option adds
    // no work when they recover nothing
    let readers = run(&cnf, &["--card=1"], &[]);
    let on = run(&cnf, &["--card=1", "--cuts=1"], &[]);
    assert_same_trajectory(&readers, &on, "random 3-SAT, the option on, nothing recovered");
    assert!(engine_line(&on.stdout).is_empty(), "no exit line when nothing was recovered");
    // without them the option runs the readers: their work is on the clock,
    // and the search is the same
    let alone = run(&cnf, &["--cuts=1"], &[]);
    assert_eq!(plain.status, alone.status);
    assert_eq!(plain.stats, alone.stats, "the -s counters differ");
    assert!(alone.workclock["work"] >= plain.workclock["work"]);
    assert_eq!(plain.workclock["search_ticks"], alone.workclock["search_ticks"]);
    // pigeons: the option off is the stock path
    let cnf = fx.path("php7.cnf");
    php(7, &cnf);
    let plain = run(&cnf, &[], &[]);
    let off = run(&cnf, &["--cuts=0"], &[]);
    assert_same_trajectory(&plain, &off, "php 7, the option off");
}

#[test]
fn with_a_proof_file_the_engine_does_not_attach() {
    let fx = Fixture::new("cuts-proof");
    let cnf = fx.path("php7.cnf");
    php(7, &cnf);
    let run_proof = |options: &[&str], name: &str| {
        let proof = fx.path(name);
        let mut cmd = Command::new(solver_bin());
        cmd.arg("-n").arg("-s").args(STOCK_PATH).args(options).arg(&cnf).arg(&proof);
        for key in common::SOLVER_ENV_VARS {
            cmd.env_remove(key);
        }
        let out = cmd.output().expect("run sat-solver");
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let bytes = fs::read(&proof).unwrap_or_default();
        (stdout, bytes)
    };
    let (plain, proof_plain) = run_proof(&[], "plain.drat");
    let (on, proof_on) = run_proof(&["--cuts=1"], "on.drat");
    assert!(plain.contains("s UNSATISFIABLE") && on.contains("s UNSATISFIABLE"));
    assert!(on.contains("not attached, the run writes a proof"), "the run says why the engine is absent");
    let e = engine_line(&on);
    assert_eq!(e.get("analyses").copied().unwrap_or(0), 0);
    assert_eq!(e.get("kept").copied().unwrap_or(0), 0);
    // the proof is the proof of the run without the option, byte for byte
    assert!(!proof_plain.is_empty());
    assert_eq!(proof_plain, proof_on, "the DRAT file differs");
}

/// Pupils and slots (the formula of tests/structplanes.rs): each of `n`
/// pupils needs `need` of `slots` slots, written with a sequential counter,
/// one pupil a slot. Neither the search nor the engine refutes 12, 2 and 23
/// in a few thousand conflicts, and the engine learns hundreds of
/// constraints on the way.
fn pupils(n: usize, need: usize, slots: usize) -> (usize, Vec<Vec<i64>>) {
    let x = |i: usize, j: usize| (i * slots + j + 1) as i64;
    let mut top = (n * slots) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for i in 0..n {
        let lits: Vec<i64> = (0..slots).map(|j| x(i, j)).collect();
        let mut s = vec![vec![0i64; need + 1]; slots + 1];
        for a in 1..=slots {
            for j in 1..=a.min(need) {
                top += 1;
                s[a][j] = top;
            }
        }
        for a in 1..=slots {
            for j in 1..=a.min(need) {
                let mut first = vec![-s[a][j]];
                if a - 1 >= j {
                    first.push(s[a - 1][j]);
                }
                let mut second = first.clone();
                first.push(lits[a - 1]);
                cl.push(first);
                if j >= 2 {
                    if a - 1 >= j - 1 {
                        second.push(s[a - 1][j - 1]);
                    }
                    cl.push(second);
                }
            }
        }
        cl.push(vec![s[slots][need]]);
    }
    for j in 0..slots {
        for a in 0..n {
            for b in a + 1..n {
                cl.push(vec![-x(a, j), -x(b, j)]);
            }
        }
    }
    (top as usize, cl)
}

/// A run on the stock path under a real address-space limit (bytes): the
/// exit code (-1 when a signal ended the process, as an abort does) and the
/// output.
fn limited(cnf: &Path, options: &[&str], bytes: u64) -> (i32, String) {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-n").args(STOCK_PATH).args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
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
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn short_of_memory_the_engine_and_the_pass_step_aside() {
    // Under an address-space limit the engine's store may not grow: it keeps
    // what it has and stops learning, or does not attach (src/room.rs). A
    // run that the solver without the option survives must not die with it
    // (review round 1: the store grew by plain pushes, and a limit of 14 MiB
    // ended the run in the allocator).
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        return; // the test's own limit would be the one that acts
    }
    let fx = Fixture::new("cuts-room");
    let (n, cl) = pupils(12, 2, 23);
    let cnf = fx.path("pupils.cnf");
    write_cnf(&cnf, n, &cl);
    let base = ["--preprocess=0", "--lucky=0", "--conflicts=8000"];
    let (mut survived, mut learned_somewhere) = (0, false);
    for mb in 9..=40u64 {
        let bytes = mb << 20;
        let (plain, plain_out) = limited(&cnf, &base, bytes);
        // the solver itself has no room at this limit: a signal ended it, or
        // it could not even start (the loader cannot map the C library under
        // a few megabytes, and the exit code is then 127)
        if plain != 0 || !plain_out.contains("s UNKNOWN") {
            continue;
        }
        survived += 1;
        for option in ["--cuts=1", "--structplanes=1"] {
            let mut opts: Vec<&str> = base.to_vec();
            opts.push(option);
            let (code, out) = limited(&cnf, &opts, bytes);
            assert!(code == 0 || code == 20, "{} MiB, {}: the run died (exit code {})", mb, option, code);
            assert!(!out.contains("s SATISFIABLE"), "{} MiB, {}: a model of a formula without one", mb, option);
            let e = engine_line(&out);
            learned_somewhere |= e.get("kept").copied().unwrap_or(0) > 0;
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(learned_somewhere, "the engine never learned anything under a limit");
}

#[test]
fn no_work_of_the_engine_is_left_off_the_clock() {
    // Review round 7. The engine counts its work in a field of its own and
    // puts it on the solver's clocks at the end of each of its hooks. Three
    // exits of its conflict analysis skipped that, and four pigeons in
    // three holes with one resolution step allowed ended with 30 units
    // counted and not reported. Now every hook charges on every exit, and
    // the report line says what is still pending: nothing, whatever the
    // options cut short.
    let fx = Fixture::new("cuts-pending");
    let sets: [&[&str]; 6] = [
        &["--cuts=1"],
        &["--cuts=1", "--cutssteps=1"],
        &["--cuts=1", "--cutssteps=1", "--preprocess=0", "--lucky=0"],
        &["--cuts=1", "--cutssteps=3", "--lucky=0"],
        &["--cuts=1", "--cutssize=3"],
        &["--cuts=1", "--cutskeep=1", "--cutseffort=1"],
    ];
    let mut attached = 0;
    for holes in [3usize, 5, 7] {
        let cnf = fx.path(&format!("php{}.cnf", holes + 1));
        php(holes, &cnf);
        for options in sets {
            let (status, out, _) = run_model(&cnf, options, &[]);
            assert_eq!(status, "UNSATISFIABLE", "{} holes, {:?}", holes, options);
            let e = engine_line(&out);
            if let Some(&pending) = e.get("pending") {
                attached += 1;
                assert_eq!(pending, 0, "{} holes, {:?}: work of the engine that is not on the clock", holes, options);
            }
        }
    }
    for seed in 1..=40u64 {
        let (n, cl) = seating(seed);
        let cnf = fx.path(&format!("s{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        for options in [&sets[1], &sets[2], &sets[3]] {
            let (_, out, _) = run_model(&cnf, options, &[]);
            let e = engine_line(&out);
            if let Some(&pending) = e.get("pending") {
                attached += 1;
                assert_eq!(pending, 0, "seed {}, {:?}: work of the engine that is not on the clock", seed, options);
            }
        }
    }
    assert!(attached >= 60, "the engine attached in {} runs only", attached);
}
