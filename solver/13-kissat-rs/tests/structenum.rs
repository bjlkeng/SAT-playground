//! The input-enumeration step (bead SAT-playground-d96.31.6,
//! src/structenum.rs, `--structenum`, off by default): a formula that is a
//! circuit of small gates with few free inputs is answered by trying every
//! input value, 64 at a time; models only, each checked against the input.
//!
//! The toy is a small cipher: a key of `bits` bits, a few rounds of
//! "state = (state AND rotated state) XOR key bit", the last state fixed
//! by unit clauses to the output for a secret key.
//!
//! What must hold: the step finds the key's model and the solver answers
//! it; a circuit whose output no key gives is left to the search; with the
//! option off, and on a formula that is no circuit, the search is the one
//! without the step (the work clock higher by the reading's own work); and
//! the enumeration waits until the search has done its share of work.

mod common;

use common::{php, run, solver_bin, Fixture, STOCK_PATH};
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

fn and(o: i64, a: i64, b: i64) -> Vec<Vec<i64>> {
    vec![vec![-o, a], vec![-o, b], vec![o, -a, -b]]
}

fn xor(o: i64, a: i64, b: i64) -> Vec<Vec<i64>> {
    vec![vec![-o, a, b], vec![-o, -a, -b], vec![o, -a, b], vec![o, a, -b]]
}

/// The cipher's clauses; `wrong` flips one output bit of the last round and
/// fixes a second copy of the cipher (same key, another constant) so that
/// no key fits both.
fn cipher(bits: usize, rounds: usize, secret: u64, wrong: bool) -> (usize, Vec<Vec<i64>>) {
    let key: Vec<i64> = (1..=bits as i64).collect();
    let mut next = bits as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    let value: Vec<bool> = (0..bits).map(|i| secret >> i & 1 == 1).collect();
    let copies = if wrong { 2 } else { 1 };
    for copy in 0..copies {
        let mut state = key.clone();
        let mut s = value.clone();
        for round in 0..rounds {
            let (mut new, mut ns) = (Vec::new(), Vec::new());
            for i in 0..bits {
                let (a, b) = (state[i], state[(i + 1 + copy) % bits]);
                next += 1;
                let g = next;
                cl.extend(and(g, a, b));
                next += 1;
                let x = next;
                cl.extend(xor(x, g, key[(i + round) % bits]));
                new.push(x);
                ns.push((s[i] && s[(i + 1 + copy) % bits]) ^ value[(i + round) % bits]);
            }
            state = new;
            s = ns;
        }
        for (i, &x) in state.iter().enumerate() {
            // the second copy's output is the output of another key
            let bit = if wrong && copy == 1 { !s[i] } else { s[i] };
            cl.push(vec![if bit { x } else { -x }]);
        }
    }
    (next as usize, cl)
}

fn run_model(cnf: &Path, options: &[&str]) -> (String, String) {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s").args(STOCK_PATH).args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

fn statuses(stdout: &str) -> Vec<String> {
    stdout
        .lines()
        .filter_map(|l| l.strip_prefix("c structenum status="))
        .map(|rest| rest.split_whitespace().next().unwrap_or("").to_string())
        .collect()
}

fn field(stdout: &str, status: &str, key: &str) -> Option<u64> {
    let line = stdout.lines().find(|l| l.starts_with(&format!("c structenum status={}", status)))?;
    line.split_whitespace().find_map(|t| t.strip_prefix(&format!("{}=", key)).and_then(|v| v.parse().ok()))
}

fn satisfied(clauses: &[Vec<i64>], stdout: &str) -> bool {
    let mut set = std::collections::HashSet::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                set.insert(tok.parse::<i64>().unwrap());
            }
        }
    }
    clauses.iter().all(|c| c.iter().any(|l| set.contains(l)))
}

#[test]
fn the_key_of_a_small_cipher_is_found_by_trying_every_key() {
    let fx = Fixture::new("enum-cipher");
    let mut by_enumeration = 0;
    for (bits, rounds, secret) in [(10usize, 4usize, 0x2b5u64), (14, 5, 0x1a6f), (18, 6, 0x2_91c3), (22, 8, 0x2a_91c3)] {
        let (n, cl) = cipher(bits, rounds, secret, false);
        let cnf = fx.path(&format!("c{}.cnf", bits));
        write_cnf(&cnf, n, &cl);
        // no lucky phases and no preprocessing: the search loop's first turn
        // comes before anything else has found a model
        let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0"]);
        assert_eq!(status, "SATISFIABLE", "{} bits", bits);
        let st = statuses(&out);
        assert_eq!(st[0], "planned", "{} bits: {:?}", bits, st);
        assert!(field(&out, "planned", "inputs").unwrap() <= bits as u64, "{} bits: the cut is the key", bits);
        assert!(satisfied(&cl, &out), "{} bits: the model", bits);
        // (a formula so small that unit propagation at the root finds the
        // model never reaches a turn)
        if st == vec!["planned", "model"] {
            by_enumeration += 1;
        } else {
            assert_eq!(st, vec!["planned"], "{} bits", bits);
        }
    }
    assert!(by_enumeration >= 2, "the enumeration answered {} of the four", by_enumeration);
}

#[test]
fn a_cipher_no_key_fits_is_left_to_the_search() {
    let fx = Fixture::new("enum-wrong");
    let (n, cl) = cipher(10, 3, 0x155, true);
    let cnf = fx.path("wrong.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0"]);
    assert_eq!(status, "UNSATISFIABLE");
    // every key was tried, none survived, and the step said nothing
    let st = statuses(&out);
    assert!(st == vec!["planned", "exhausted"] || st == vec!["no-inputs"] || st == vec!["planned"], "{:?}", st);
}

#[test]
fn the_enumeration_waits_for_its_share_of_search_work() {
    let fx = Fixture::new("enum-delay");
    let (n, cl) = cipher(18, 6, 0x2_91c3, false);
    let cnf = fx.path("c18.cnf");
    write_cnf(&cnf, n, &cl);
    // a delay so long that the search answers first: the step only plans
    let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=100000"]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(statuses(&out), vec!["planned"]);
    assert!(satisfied(&cl, &out));
    // and that run is the run without the option, with the reading's work on the clock
    let plain = run(&cnf, &[], &[]);
    let with = run(&cnf, &["--structenum=1", "--structenumdelay=100000"], &[]);
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    let reading = field(&with.stdout, "planned", "work").unwrap();
    assert_eq!(with.workclock["work"], plain.workclock["work"] + reading, "the work clock");
}

#[test]
fn no_circuit_no_plan_and_the_search_is_the_one_before() {
    let fx = Fixture::new("enum-none");
    let cnf = fx.path("php8.cnf");
    php(8, &cnf);
    let plain = run(&cnf, &[], &[]);
    let off = run(&cnf, &["--structenum=0"], &[]);
    let with = run(&cnf, &["--structenum=1", "--structenumdelay=0"], &[]);
    common::assert_same_trajectory(&plain, &off, "the option off");
    let st = statuses(&with.stdout);
    assert_eq!(st.len(), 1, "{:?}", st);
    assert!(st[0] == "no-gates" || st[0] == "too-many-inputs" || st[0] == "no-circuit", "{:?}", st);
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    let reading = field(&with.stdout, &st[0], "work").unwrap();
    assert_eq!(with.workclock["work"], plain.workclock["work"] + reading, "the work clock");
}

#[test]
fn short_of_memory_the_step_is_not_tried() {
    // The reading's tables and the enumeration's values are asked of the
    // memory guard first (src/room.rs): under an address-space limit the
    // step says "no-room" and the run goes on as it would have.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        return;
    }
    let fx = Fixture::new("enum-room");
    let (n, cl) = cipher(22, 8, 0x2a_91c3, false);
    let cnf = fx.path("c22.cnf");
    write_cnf(&cnf, n, &cl);
    let run = |options: &[&str], bytes: u64| -> (i32, String) {
        let mut cmd = Command::new(solver_bin());
        cmd.args(STOCK_PATH).args(options).arg(&cnf);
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
    };
    let (mut survived, mut refused, mut answered) = (0, 0, 0);
    for mb in 9..=40u64 {
        let bytes = mb << 20;
        let (plain, _) = run(&["--lucky=0", "--preprocess=0"], bytes);
        // (a signal ended it, or it could not even start: under a few
        // megabytes the loader cannot map the C library and the exit code
        // is 127)
        if plain != 10 {
            continue;
        }
        survived += 1;
        let (code, out) = run(&["--lucky=0", "--preprocess=0", "--structenum=1", "--structenumdelay=0"], bytes);
        assert_ne!(code, -1, "{} MiB: the run died", mb);
        assert_eq!(code, 10, "{} MiB: the answer", mb);
        assert!(satisfied(&cl, &out), "{} MiB: the model", mb);
        let st = statuses(&out);
        if st.iter().any(|s| s == "no-room") {
            refused += 1;
        }
        if st.iter().any(|s| s == "model") {
            answered += 1;
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(refused + answered >= 1, "the step neither answered nor was refused at any limit");
}

#[test]
fn the_reading_stays_inside_the_run_s_work_limit() {
    // With a work limit on the whole run (SAT_LIMIT_TICKS) the reading gets
    // what is left of it, and with a reading limit of nothing it does nothing
    // (review round 1: the look before the reading ignored both).
    let fx = Fixture::new("enum-limit");
    let (n, cl) = cipher(18, 6, 0x2_91c3, false);
    let cnf = fx.path("c18.cnf");
    write_cnf(&cnf, n, &cl);
    let zero = run(&cnf, &["--structenum=1", "--structenumreadticks=0"], &[]);
    assert_eq!(statuses(&zero.stdout), vec!["limit"]);
    assert_eq!(field(&zero.stdout, "limit", "work"), Some(0));
    let tight = run(&cnf, &["--structenum=1"], &[("SAT_LIMIT_TICKS", "1")]);
    let st = statuses(&tight.stdout);
    assert_eq!(st, vec!["limit"], "{:?}", st);
    assert!(field(&tight.stdout, "limit", "work").unwrap() <= 1);
}

#[test]
fn the_enumeration_stays_inside_its_work_limit() {
    // 20,000 variables equal to the first: one input, and a model check that
    // costs thousands of word operations. With an allowance too small for a
    // batch, or for the check of a surviving value, nothing is evaluated and
    // the search answers (review round 2: a whole batch ran first).
    let fx = Fixture::new("enum-ticks");
    let n = 20_000usize;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for v in 2..=n as i64 {
        cl.push(vec![-1, v]);
        cl.push(vec![1, -v]);
    }
    let cnf = fx.path("equal.cnf");
    write_cnf(&cnf, n, &cl);
    for limit in [0u64, 1, 2, 4] {
        let option = format!("--structenumticks={}", limit);
        let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0", &option]);
        assert_eq!(status, "SATISFIABLE", "limit {}K", limit);
        assert!(satisfied(&cl, &out));
        if let Some(ticks) = field(&out, "limit", "ticks") {
            assert!(ticks <= limit * 1000, "limit {}K: {} ticks", limit, ticks);
        }
        for st in ["model", "exhausted"] {
            if let Some(ticks) = field(&out, st, "ticks") {
                assert!(ticks <= limit * 1000, "limit {}K: {} ticks ({})", limit, ticks, st);
            }
        }
        // the word operations themselves, 64 to a tick: the table of values
        // and the check of a surviving value are among them
        for st in ["limit", "model", "exhausted"] {
            if let Some(ops) = field(&out, st, "ops") {
                assert!(ops <= limit * 64_000, "limit {}K: {} operations ({})", limit, ops, st);
            }
        }
    }
    // Review round 7: 8,000 equal variables under a limit of 1K ticks. The
    // one batch fits the allowance exactly, and a surviving value was then
    // read out (8,001 steps) before the step saw that the check did not fit.
    // Now the table of values (8 words a variable) is paid first, it does
    // not fit, and nothing is evaluated.
    {
        let n = 8_000usize;
        let mut cl: Vec<Vec<i64>> = Vec::new();
        for v in 2..=n as i64 {
            cl.push(vec![-1, v]);
            cl.push(vec![1, -v]);
        }
        let cnf = fx.path("equal8000.cnf");
        write_cnf(&cnf, n, &cl);
        let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0", "--structenumticks=1"]);
        assert_eq!(status, "SATISFIABLE");
        assert!(satisfied(&cl, &out));
        assert_eq!(field(&out, "limit", "words"), Some(0), "{:?}", statuses(&out));
        assert_eq!(field(&out, "limit", "ops"), Some(0), "{:?}", statuses(&out));
    }
    // with room it answers
    let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0"]);
    assert_eq!(status, "SATISFIABLE");
    assert!(statuses(&out).contains(&"model".to_string()), "{:?}", statuses(&out));
    // Checks count too: seven equal variables and 1,100 copies of the clause
    // of all seven. A check is one operation and its literals (review round
    // 3: the one was left out of the estimate, and 1,100 ticks were done
    // under a limit of 1,000).
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for v in 2..=7i64 {
        cl.push(vec![-1, v]);
        cl.push(vec![1, -v]);
    }
    for _ in 0..1100 {
        cl.push((1..=7i64).collect());
    }
    let cnf = fx.path("checks.cnf");
    write_cnf(&cnf, 7, &cl);
    for limit in [1u64, 2, 3] {
        let option = format!("--structenumticks={}", limit);
        let (status, out) = run_model(&cnf, &["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0", &option]);
        assert_eq!(status, "SATISFIABLE", "checks, limit {}K", limit);
        for st in ["model", "exhausted", "limit"] {
            if let Some(ticks) = field(&out, st, "ticks") {
                assert!(ticks <= limit * 1000, "checks, limit {}K: {} ticks ({})", limit, ticks, st);
            }
        }
    }
}

/// A run of the binary with its own defaults and the options given (no
/// stock list); the answer and the output.
fn shipped(cnf: &Path, options: &[&str]) -> (String, String) {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s").args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

#[test]
fn the_step_is_on_by_default() {
    // (since 2026-12-11, the owner's call after the run of the three tracks
    // on the clock; bead SAT-playground-d96.31.15)  With no option that
    // names the step the circuit of a small cipher is read and planned, and
    // the run is the run that is given --structenum=1: the answer, the
    // step's lines, the work and the model lines. With --structenum=0
    // there is no line of the step. (The other options of the runs only
    // make the search loop's first turn come before anything else has
    // found a model; the cutting-planes pass, on by default too, is off in
    // them because its helper solver finds the model of a cipher this
    // small before the enumeration is planned. The last run has no option
    // at all: a model, whichever step gives it.)
    let fx = Fixture::new("enum-default");
    // (the step's line ends with its wall time, `ms=`, which is no part of
    // the run's result: two runs of one search can differ by a millisecond)
    let told = |out: &str| -> Vec<String> {
        out.lines()
            .filter(|l| l.starts_with("s ") || l.starts_with("v ") || l.starts_with("c structenum ") || l.starts_with("c workclock "))
            .map(|l| if l.starts_with("c structenum ") { l.split_whitespace().filter(|t| !t.starts_with("ms=")).collect::<Vec<_>>().join(" ") } else { l.to_string() })
            .collect()
    };
    let mut by_enumeration = 0;
    for (bits, rounds, secret) in [(14usize, 5usize, 0x1a6fu64), (18, 6, 0x2_91c3), (22, 8, 0x2a_91c3)] {
        let (n, cl) = cipher(bits, rounds, secret, false);
        let cnf = fx.path(&format!("c{}.cnf", bits));
        write_cnf(&cnf, n, &cl);
        let rest = ["--structplanes=0", "--structenumdelay=0", "--lucky=0", "--preprocess=0"];
        let (status, a) = shipped(&cnf, &rest);
        let mut with: Vec<&str> = vec!["--structenum=1"];
        with.extend_from_slice(&rest);
        let (_, b) = shipped(&cnf, &with);
        let mut without: Vec<&str> = vec!["--structenum=0"];
        without.extend_from_slice(&rest);
        let (off_status, c) = shipped(&cnf, &without);
        assert_eq!(status, "SATISFIABLE", "{} bits, no option", bits);
        assert_eq!(off_status, "SATISFIABLE", "{} bits, the step off", bits);
        let st = statuses(&a);
        assert_eq!(st.first().map(String::as_str), Some("planned"), "{} bits, no option: {:?}", bits, st);
        assert_eq!(told(&a), told(&b), "{} bits: no option against the option given", bits);
        assert!(satisfied(&cl, &a), "{} bits: the model", bits);
        assert!(statuses(&c).is_empty(), "{} bits: a line of the step with --structenum=0", bits);
        if st == vec!["planned", "model"] {
            by_enumeration += 1;
        }
        let (status, d) = shipped(&cnf, &[]);
        assert_eq!(status, "SATISFIABLE", "{} bits, no option at all", bits);
        assert!(satisfied(&cl, &d), "{} bits, no option at all: the model", bits);
    }
    assert!(by_enumeration >= 1, "the enumeration answered none of the three with the binary's defaults");
}
