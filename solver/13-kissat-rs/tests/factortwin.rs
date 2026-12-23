//! Twin blocks written with new variables (bead SAT-playground-d96.49,
//! src/twin.rs, `--factortwin`, on by default since 2026-12-23): complete blocks of short
//! clauses read as twin classes of literals, each written with one new
//! variable in kissat's initial preprocessing, before its own variable
//! addition.
//!
//! What must hold: a formula with blocks is rewritten, and its refutation
//! passes the gate (drat-trim checks the new variables' definitions as RAT
//! steps) and its model satisfies every input clause; a formula without a
//! block, and a formula in the report mode, have the search of the run
//! without the step, with the work clock higher by the step's own work and by
//! nothing else; the work limit cuts the step at any point without harm;
//! short of memory the step steps aside, and no run dies inside it.
//!
//! The toys: `hierarchical(m, k)` is a pigeonhole of m rows and 2^m columns
//! (every column picks a row; in row i the columns are cut into sections of
//! 2^i, and no two columns of the two halves of a section both pick row i).
//! It has no model: in the top row one half picks it nowhere, that half is a
//! section of the next row, and so on down to one column that picks no row.
//! Every "not both" clause lies in one complete bipartite block. With k > 0
//! the first k rows are written with a third literal instead: (not x or not y
//! or not z) for z in {z1, z2}, two switch variables with the clause (z1 or
//! z2), so "not both" still follows and there is still no model; these are
//! product blocks, and the step needs two rounds for them.

mod common;

use common::{solver_bin, Fixture};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write as _;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn write_cnf(path: &Path, vars: usize, clauses: &[Vec<i64>]) {
    let mut f = fs::File::create(path).unwrap();
    writeln!(f, "p cnf {} {}", vars, clauses.len()).unwrap();
    for c in clauses {
        for l in c {
            write!(f, "{} ", l).unwrap();
        }
        writeln!(f, "0").unwrap();
    }
}

/// The hierarchical pigeonhole of the module's head: variable (i, c), row i
/// in 1..=m and column c in 0..2^m, is 1 + (i - 1) * 2^m + c; with k > 0 the
/// switches z1, z2 are the two variables after them.
fn hierarchical(m: usize, k: usize) -> (usize, Vec<Vec<i64>>) {
    let n = 1usize << m;
    let var = |i: usize, c: usize| (1 + (i - 1) * n + c) as i64;
    let (z1, z2) = ((m * n + 1) as i64, (m * n + 2) as i64);
    let mut cls = Vec::new();
    for c in 0..n {
        cls.push((1..=m).map(|i| var(i, c)).collect());
    }
    for i in 1..=m {
        let sec = 1usize << i;
        let half = sec / 2;
        for s in (0..n).step_by(sec) {
            for a in s..s + half {
                for b in s + half..s + sec {
                    if i <= k {
                        for z in [z1, z2] {
                            cls.push(vec![-var(i, a), -var(i, b), -z]);
                        }
                    } else {
                        cls.push(vec![-var(i, a), -var(i, b)]);
                    }
                }
            }
        }
    }
    if k > 0 {
        cls.push(vec![z1, z2]);
        return (m * n + 2, cls);
    }
    (m * n, cls)
}

struct Outcome {
    stdout: String,
    stderr: String,
    /// The exit code; -1 when a signal ended the process.
    code: i32,
}

impl Outcome {
    /// The fields of the step's `c factortwin` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c factortwin "))?;
        Some(l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
    }
    fn field(&self, name: &str) -> String {
        self.line().and_then(|m| m.get(name).cloned()).unwrap_or_default()
    }
    fn number(&self, name: &str) -> u64 {
        self.field(name).parse().unwrap_or_else(|_| panic!("no number {} in {:?}\n{}", name, self.line(), self.stdout))
    }
    fn workclock(&self) -> BTreeMap<String, u64> {
        let l = self.stdout.lines().rev().find_map(|l| l.strip_prefix("c workclock ")).unwrap_or_else(|| panic!("no workclock line:\n{}\n{}", self.stdout, self.stderr));
        l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.parse().unwrap())).collect()
    }
    fn answer(&self) -> &str {
        self.stdout.lines().find_map(|l| l.strip_prefix("s ")).unwrap_or("none")
    }
    fn model(&self) -> Vec<&str> {
        self.stdout.lines().filter(|l| l.starts_with("v ")).collect()
    }
    /// The `-s` counters (the rows `tools/parity.py` compares).
    fn counters(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        let mut on = false;
        for l in self.stdout.lines() {
            if l.contains("[ statistics ]") {
                on = true;
            } else if on && l.contains("[ ") && l.contains(" ]") {
                on = false;
            } else if on {
                if let Some((name, tail)) = l.strip_prefix("c ").and_then(|r| r.split_once(':')) {
                    if let Some(first) = tail.split_whitespace().next() {
                        out.insert(name.trim().to_string(), first.to_string());
                    }
                }
            }
        }
        out
    }
}

/// What a run is given beside its options.
#[derive(Default, Clone, Copy)]
struct Limits<'a> {
    /// A real address-space limit, in bytes.
    address_space: Option<u64>,
    /// The proof file.
    proof: Option<&'a str>,
    /// SAT_LIMIT_TICKS, the run's work limit.
    ticks: Option<u64>,
}

/// Run the solver with a model printed and the statistics. `stock`: on the
/// stock kissat path (the step then runs among kissat's own steps alone);
/// otherwise the binary's defaults.
///
/// The step is off unless `options` turn it on, in both kinds of run: the
/// stock list names `--factortwin=0`, and a run with the binary's defaults
/// is given it here (the step is on by default since 2026-12-23, and these
/// tests compare a run with the step to the same run without it). The later
/// option wins. `the_step_is_on_by_default` runs the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s");
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.arg("--factortwin=0");
    }
    cmd.args(options).arg(cnf);
    if let Some(proof) = limits.proof {
        cmd.arg(proof);
    }
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if let Some(ticks) = limits.ticks {
        cmd.env("SAT_LIMIT_TICKS", ticks.to_string());
    }
    if let Some(bytes) = limits.address_space {
        unsafe {
            cmd.pre_exec(move || {
                let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    let out = cmd.output().expect("run sat-solver");
    Outcome { stdout: String::from_utf8_lossy(&out.stdout).into_owned(), stderr: String::from_utf8_lossy(&out.stderr).into_owned(), code: out.status.code().unwrap_or(-1) }
}

fn with_proof(proof: &Path) -> Limits<'_> {
    Limits { proof: Some(proof.to_str().unwrap()), ..Limits::default() }
}

/// The repository's proof gate on an UNSATISFIABLE answer: "ok" or why not.
fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// The run answered "satisfiable" and its model satisfies every clause.
fn assert_model(o: &Outcome, clauses: &[Vec<i64>], what: &str) {
    assert_eq!((o.code, o.answer()), (10, "SATISFIABLE"), "{}: {:?}\n{}", what, o.line(), o.stderr);
    let mut truth: BTreeMap<i64, bool> = BTreeMap::new();
    for l in o.model() {
        for t in l[2..].split_whitespace() {
            let x: i64 = t.parse().unwrap();
            if x != 0 {
                truth.insert(x.abs(), x > 0);
            }
        }
    }
    for c in clauses {
        assert!(c.iter().any(|&y| truth.get(&y.abs()).copied() == Some(y > 0)), "{}: the model leaves the clause {:?} false", what, c);
    }
}

/// The search is the same in both runs: the answer, the model, the `-s`
/// counters and every field of the work-clock line are equal, but `ticks`
/// and `work` are higher in `on` by `extra`, exactly.
fn assert_same_search(on: &Outcome, off: &Outcome, extra: u64, what: &str) {
    assert_eq!(on.answer(), off.answer(), "{}: the answer", what);
    assert_eq!(on.code, off.code, "{}: the exit code", what);
    assert_eq!(on.model(), off.model(), "{}: the model", what);
    let (a, b) = (on.counters(), off.counters());
    for (k, v) in &b {
        if k == "process-time" || k.ends_with("seconds") || k == "maximum-resident-set-size" {
            continue;
        }
        assert_eq!(a.get(k), Some(v), "{}: counter {}", what, k);
    }
    let (a, b) = (on.workclock(), off.workclock());
    for (k, v) in &b {
        let add = if k == "ticks" || k == "work" { extra } else { 0 };
        assert_eq!(a.get(k).copied(), Some(v + add), "{}: work-clock field {} (the step's own work is {})", what, k, extra);
    }
    assert_eq!(a.len(), b.len(), "{}: the work-clock lines have other fields", what);
}

const ON: &[&str] = &["--factortwin=1", "--factortwinmin=1"];

#[test]
fn the_toys_are_rewritten_and_refuted_with_a_checked_proof() {
    let fx = Fixture::new("twin-toys");
    for (m, k) in [(3, 0), (4, 0), (5, 0), (4, 1), (5, 2)] {
        let (vars, cls) = hierarchical(m, k);
        let cnf = fx.path(&format!("h{}-{}.cnf", m, k));
        write_cnf(&cnf, vars, &cls);
        for stock in [true, false] {
            let what = format!("hierarchical({}, {}) {}", m, k, if stock { "stock" } else { "defaults" });
            let proof = fx.path(&format!("h{}-{}-{}.drat", m, k, stock));
            let o = solve(&cnf, ON, stock, with_proof(&proof));
            let free = solve(&cnf, &[], stock, Limits::default());
            assert_eq!(o.answer(), free.answer(), "{}: the answer with the step and without", what);
            if o.answer() == "UNSATISFIABLE" {
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", what);
            } else {
                assert_model(&o, &cls, &what);
            }
            // the shipped defaults' passes before the search can answer
            // first; on the stock path the step runs, and it rewrites
            if stock {
                assert_eq!(o.field("status"), "rewritten", "{}: {:?}", what, o.line());
                assert!(o.number("blocks") >= 1 && o.number("removed") > o.number("added"), "{}: {:?}", what, o.line());
            }
        }
    }
}

/// A formula with a block and a random part that a plain assignment does
/// not satisfy: the block {a1, a2, a3} x {b1, ..., b4} of "not both"
/// clauses, every a and every b linked to a variable of the random part by
/// (a_i | x_i) and (b_j | x_(3+j)) (nothing forces a side, so kissat's
/// probing leaves the block alone), and a random 3-SAT part of 300 clauses
/// over 100 other variables x (most such parts have a model).
fn with_a_model(seed: u64) -> (usize, Vec<Vec<i64>>) {
    let mut cls: Vec<Vec<i64>> = Vec::new();
    for a in 1..=3 {
        for b in 4..=7 {
            cls.push(vec![-a, -b]);
        }
    }
    for v in 1..=7 {
        cls.push(vec![v, v + 7]);
    }
    let mut state = seed;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let n = 100u64;
    for _ in 0..300 {
        let mut c = Vec::new();
        while c.len() < 3 {
            let v = (8 + next() % n) as i64;
            if !c.iter().any(|&x: &i64| x.abs() == v) {
                c.push(if next() % 2 == 0 { v } else { -v });
            }
        }
        cls.push(c);
    }
    (8 + n as usize, cls)
}

#[test]
fn a_model_of_the_rewritten_formula_satisfies_the_input() {
    let fx = Fixture::new("twin-models");
    let mut models = 0;
    for seed in 1..=12u64 {
        let (vars, cls) = with_a_model(seed);
        let cnf = fx.path(&format!("m{}.cnf", seed));
        write_cnf(&cnf, vars, &cls);
        // the block is 12 of 319 short clauses: below the default share
        // (factortwinshare, 10%), so the share is given as 0 here
        let o = solve(&cnf, &[ON[0], ON[1], "--factortwinshare=0"], true, Limits::default());
        let free = solve(&cnf, &[], true, Limits::default());
        assert_eq!(o.answer(), free.answer(), "seed {}", seed);
        if o.answer() == "SATISFIABLE" {
            assert_model(&o, &cls, &format!("seed {}", seed));
            if o.field("status") == "rewritten" {
                models += 1;
            }
        }
    }
    assert!(models > 0, "no model came from a rewritten formula");
}

/// A random 3-SAT formula: no two literals have the same remainders.
fn random_3sat(vars: u64, clauses: usize, seed: u64) -> Vec<Vec<i64>> {
    let mut state = seed;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    (0..clauses)
        .map(|_| {
            let mut c: Vec<i64> = Vec::new();
            while c.len() < 3 {
                let v = (1 + next() % vars) as i64;
                if !c.iter().any(|x| x.abs() == v) {
                    c.push(if next() % 2 == 0 { v } else { -v });
                }
            }
            c
        })
        .collect()
}

#[test]
fn without_a_block_the_search_is_the_one_without_the_step() {
    let fx = Fixture::new("twin-none");
    for (seed, vars, clauses) in [(1u64, 150u64, 640usize), (2, 200, 852), (3, 120, 480)] {
        let cls = random_3sat(vars, clauses, seed);
        let cnf = fx.path(&format!("r{}.cnf", seed));
        write_cnf(&cnf, vars as usize, &cls);
        for stock in [true, false] {
            let what = format!("random seed {} {}", seed, if stock { "stock" } else { "defaults" });
            let on = solve(&cnf, &["--factortwin=1"], stock, Limits::default());
            let off = solve(&cnf, &[], stock, Limits::default());
            if on.line().is_none() {
                // answered before preprocessing (the lucky phase, a pass)
                assert_same_search(&on, &off, 0, &what);
                continue;
            }
            assert_eq!(on.field("status"), "none", "{}: {:?}", what, on.line());
            assert_same_search(&on, &off, on.number("work"), &what);
        }
    }
}

/// Run the binary with nothing but `options`, the formula and a proof file.
fn shipped(cnf: &Path, proof: &Path, options: &[&str]) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s");
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.args(options).arg(cnf).arg(proof).output().expect("run sat-solver");
    Outcome { stdout: String::from_utf8_lossy(&out.stdout).into_owned(), stderr: String::from_utf8_lossy(&out.stderr).into_owned(), code: out.status.code().unwrap_or(-1) }
}

#[test]
fn the_step_is_on_by_default() {
    // (since 2026-12-23, the owner's call after the run of the five steps on
    // the three tracks; bead SAT-playground-d96.105)  With no option at all
    // the step runs: a toy with blocks is rewritten, with the answer, the
    // step's line, the work and the proof of a run that is given
    // --factortwin=1, and the gate accepts the proof; on a random formula
    // the search is the one of a run with --factortwin=0, the work higher by
    // the step's own. With the 0 there is no line.
    let fx = Fixture::new("twin-default");
    let told = |o: &Outcome| -> Vec<String> {
        // (the step's line without its wall time)
        let line = |l: &str| l.split_whitespace().filter(|kv| !kv.starts_with("ms=")).collect::<Vec<_>>().join(" ");
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c factortwin ") || l.starts_with("c workclock ")).map(line).collect()
    };
    for (m, k) in [(4usize, 0usize), (5, 0), (5, 2)] {
        let what = format!("hierarchical({}, {}), no option", m, k);
        let (vars, clauses) = hierarchical(m, k);
        let cnf = fx.path("h.cnf");
        write_cnf(&cnf, vars, &clauses);
        let (plain, given, off) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("off.drat"));
        let a = shipped(&cnf, &plain, &[]);
        let b = shipped(&cnf, &given, &["--factortwin=1"]);
        let c = shipped(&cnf, &off, &["--factortwin=0"]);
        assert_eq!(a.field("status"), "rewritten", "{}: {:?}", what, a.line());
        assert_eq!(told(&a), told(&b), "{}", what);
        assert_eq!(fs::read(&plain).unwrap(), fs::read(&given).unwrap(), "{}: the proof", what);
        assert_eq!(a.answer(), "UNSATISFIABLE", "{}", what);
        assert_eq!(gate(&cnf, &plain), "ok", "{}: the gate", what);
        assert!(c.line().is_none(), "{}: a line with --factortwin=0", what);
        assert_eq!(c.answer(), "UNSATISFIABLE", "{}: the run with the step off", what);
    }
    let clauses = random_3sat(200, 852, 2);
    let cnf = fx.path("r.cnf");
    write_cnf(&cnf, 200, &clauses);
    let a = shipped(&cnf, &fx.path("ra.drat"), &[]);
    let c = shipped(&cnf, &fx.path("rc.drat"), &["--factortwin=0"]);
    assert_eq!(a.field("status"), "none", "{:?}", a.line());
    assert_same_search(&a, &c, a.number("work"), "random 3-SAT, no option");
}

#[test]
fn below_the_share_the_blocks_stay_and_the_search_is_the_one_without_the_step() {
    // the model toy's block is 12 of 319 short clauses, its classes' estimate
    // 10: below 10% the step writes nothing, and the search is the one
    // without it, the work higher by the step's own
    let fx = Fixture::new("twin-share");
    let (vars, cls) = with_a_model(3);
    let cnf = fx.path("m.cnf");
    write_cnf(&cnf, vars, &cls);
    let on = solve(&cnf, ON, true, Limits::default());
    let off = solve(&cnf, &[], true, Limits::default());
    if on.line().is_none() {
        return; // answered before preprocessing
    }
    assert_eq!((on.field("status").as_str(), on.field("where").as_str()), ("none", "share"), "{:?}", on.line());
    assert_same_search(&on, &off, on.number("work"), "below the share");
    let zero = solve(&cnf, &[ON[0], ON[1], "--factortwinshare=0"], true, Limits::default());
    assert_eq!(zero.field("status"), "rewritten", "{:?}", zero.line());
}

#[test]
fn the_report_mode_is_the_search_without_the_step() {
    let fx = Fixture::new("twin-report");
    let (vars, cls) = hierarchical(5, 1);
    let cnf = fx.path("h.cnf");
    write_cnf(&cnf, vars, &cls);
    let on = solve(&cnf, &["--factortwin=2", "--factortwinmin=1"], true, Limits::default());
    let off = solve(&cnf, &[], true, Limits::default());
    assert_eq!(on.field("status"), "report", "{:?}", on.line());
    assert!(on.number("candidates") > 0, "{:?}", on.line());
    assert_same_search(&on, &off, on.number("work"), "the report mode");
}

#[test]
fn off_there_is_no_line_and_no_work() {
    let fx = Fixture::new("twin-off");
    let (vars, cls) = hierarchical(4, 1);
    let cnf = fx.path("h.cnf");
    write_cnf(&cnf, vars, &cls);
    let plain = solve(&cnf, &[], true, Limits::default());
    let zero = solve(&cnf, &["--factortwin=0", "--factortwinmin=1"], true, Limits::default());
    assert!(plain.line().is_none() && zero.line().is_none());
    assert_same_search(&zero, &plain, 0, "--factortwin=0");
    // nor with variable addition off: the step is a part of it
    let nofactor = solve(&cnf, &["--factor=0", "--factortwin=1"], true, Limits::default());
    assert!(nofactor.line().is_none(), "{:?}", nofactor.line());
}

#[test]
fn the_work_limit_cuts_the_step_at_any_point() {
    let fx = Fixture::new("twin-limit");
    let (vars, cls) = hierarchical(5, 2);
    let cnf = fx.path("h.cnf");
    write_cnf(&cnf, vars, &cls);
    let whole = solve(&cnf, ON, true, Limits::default());
    assert_eq!(whole.field("status"), "rewritten", "{:?}", whole.line());
    let work = whole.number("work");
    assert!(work > 10, "{:?}", whole.line());
    let free = solve(&cnf, &[], true, Limits::default());
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    // the limit is in thousands of ticks: the toy's work is a few hundred
    // ticks, so the sweep goes through a limit of 0 and then the work itself
    // through SAT's option in K: 0 refuses everything; then whole
    for limit in [0u64, 1] {
        let o = solve(&cnf, &["--factortwin=1", "--factortwinmin=1", &format!("--factortwinticks={}", limit)], true, Limits::default());
        assert_eq!(o.answer(), free.answer(), "limit {}K", limit);
        assert!(o.number("work") <= limit * 1000 + 1, "limit {}K: {:?}", limit, o.line());
        *seen.entry(format!("{} where={}", o.field("status"), o.field("where"))).or_default() += 1;
    }
    // a limit of 0 is refused at the screen, with no work at all, and the
    // search is the one without the step
    let zero = solve(&cnf, &["--factortwin=1", "--factortwinmin=1", "--factortwinticks=0"], true, Limits::default());
    assert_eq!((zero.field("status").as_str(), zero.field("where").as_str(), zero.number("work")), ("limit", "screen", 0), "{:?}", zero.line());
    assert_same_search(&zero, &free, 0, "a limit of 0");
    eprintln!("{:?}", seen);
}

#[test]
fn the_run_s_work_limit_caps_the_step() {
    // review round 3: under SAT_LIMIT_TICKS the step may spend only what is
    // left of the run's limit, never its own whole allowance
    let fx = Fixture::new("twin-runlimit");
    let (vars, cls) = hierarchical(10, 0);
    let cnf = fx.path("h.cnf");
    write_cnf(&cnf, vars, &cls);
    let whole = solve(&cnf, ON, true, Limits::default());
    assert_eq!(whole.field("status"), "rewritten", "{:?}", whole.line());
    let need = whole.number("work");
    for ticks in [1_000u64, need / 2, need + 2_000_000] {
        let o = solve(&cnf, ON, true, Limits { ticks: Some(ticks), ..Limits::default() });
        // (no line: the run stopped before preprocessing came to the step)
        let spent = if o.line().is_some() { o.number("work") } else { 0 };
        let total = o.workclock()["work"];
        assert!(spent <= ticks, "a run limit of {}: the step spent {}: {:?}", ticks, spent, o.line());
        assert!(o.answer() == "UNSATISFIABLE" || o.answer() == "UNKNOWN", "a run limit of {}: {}", ticks, o.answer());
        if o.answer() == "UNKNOWN" {
            // the run stops at its limit, give or take what kissat's own steps
            // do between two looks at it
            assert!(total < ticks + need, "a run limit of {}: work {}: {:?}", ticks, total, o.line());
        }
    }
}

/// True when this process has no address-space limit of its own.
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

/// The least real limit, in megabytes, under which `run` gives a right
/// answer (`code`), by bisection up to 4 GB.
fn least_limit(run: &dyn Fn(u64) -> Outcome, code: i32, what: &str) -> u64 {
    let (mut low, mut high) = (1u64, 4096u64);
    assert!(run(low << 20).code != code && run(high << 20).code == code, "{}: the two ends of the search", what);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if run(mid << 20).code == code {
            high = mid;
        } else {
            low = mid;
        }
    }
    high
}

/// The formula under real address-space limits a megabyte apart, from the
/// least a formula of one clause needs until the step has had all the room
/// it wants three times in a row.  At every limit: the run ends with the
/// right answer, or dies on an allocation while no step of ours runs, and
/// only where the run without the step is at its own edge (within an eighth
/// and a megabyte of what it needs: the rule of tests/room_steps.rs); the
/// step says what it says with all the room it wants (`whole`) or
/// `no-room`.  (The step's tables are small beside the solver's own, so a
/// real limit seldom finds the step short: `told_limits_...` below makes it
/// short on purpose.)
fn sweep_limits(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], whole: &str, right: i32) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    for stock in [true, false] {
        let what = format!("{} ({})", name, if stock { "stock" } else { "defaults" });
        let free = solve(&cnf, ON, stock, Limits::default());
        assert_eq!(free.code, right, "{}, no limit: {:?}", what, free.line());
        if stock {
            assert_eq!(free.field("status"), whole, "{}, no limit: {:?}", what, free.line());
        }
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &[], stock, under(bytes)), right, &format!("{}, the step off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, ON, stock, under(mb << 20));
            let here = format!("{}, a real limit of {} MB (the run without the step needs {})", what, mb, floor);
            mb += 1;
            if o.code != right {
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                assert!(
                    o.code == -1 && o.stderr.contains("memory allocation of") && step == "none" && mb - 1 < floor + floor / 8 + 1,
                    "{}: exit code {}, the allocator's step: {}; the step's line {:?}; stderr:\n{}",
                    here,
                    o.code,
                    step,
                    o.line(),
                    o.stderr
                );
                *seen.entry("died while no step ran".to_string()).or_default() += 1;
                quiet = 0;
                continue;
            }
            if o.code == 10 {
                assert_model(&o, clauses, &here);
            }
            let status = o.field("status");
            // with the shipped defaults a pass of the stage may answer
            // before preprocessing, under a tight limit too: then no line
            assert!(status == whole || status == "no-room" || (!stock && o.line().is_none()), "{}: {:?}", here, o.line());
            let key = if status == whole || status.is_empty() { status.clone() } else { format!("{} where={}", status, o.field("where")) };
            *seen.entry(key).or_default() += 1;
            let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room"));
            quiet = if (status == whole || status.is_empty()) && !room { quiet + 1 } else { 0 };
        }
        eprintln!("{}: limits {} to {} MB, the run without the step needs {} MB; outcomes {:?}", what, start, mb - 1, floor, seen);
    }
}

#[test]
fn under_real_limits_no_run_dies_inside_the_step() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("twin-room");
    // the screen's tables come from the number of variables: a block, and
    // one more clause over two variables numbered 400,000 higher (about 10
    // MB of tables for a formula of a few hundred clauses)
    let (vars, mut cls) = hierarchical(4, 1);
    cls.push(vec![vars as i64 + 400_000, vars as i64 + 400_001]);
    sweep_limits(&fx, "high", vars + 400_001, &cls, "rewritten", 20);
    // and what grows with the blocks: the dense lists and the new clauses
    let (vars, cls) = hierarchical(9, 2);
    sweep_limits(&fx, "blocks", vars, &cls, "rewritten", 20);
}

/// The formula under told limits (`--memlimit`, which the memory guard
/// obeys while the process has none) a megabyte apart, from `from` MB until
/// the step has had all the room it wants three times in a row, each run to
/// 2,000 conflicts (just above the address space the binary itself takes,
/// every table of a run grows by small pieces and the run crawls, with the
/// step or without it).  Nothing dies.  Every run gives the right answer or
/// none; the step rewrites or says `no-room`; when it is turned away before it
/// has changed anything (`where=screen`, `classes` or `dense`) the search is
/// the one of the run without the step under the same told limit, with the
/// work higher by the step's own.  Both outcomes must be seen, the refusal
/// as `refused_at`.
fn sweep_told(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], right: i32, from: u64, refused_at: &str) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let (mut mb, mut quiet) = (from, 0);
    while quiet < 3 {
        assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", name, seen);
        let told = format!("--memlimit={}", mb);
        let o = solve(&cnf, &[ON[0], ON[1], &told, "--conflicts=2000"], true, Limits::default());
        let here = format!("{}, a told limit of {} MB", name, mb);
        mb += 1;
        assert!(o.code == right || o.code == 0, "{}: exit code {}: {:?}\n{}", here, o.code, o.line(), o.stderr);
        if o.code == 10 {
            assert_model(&o, clauses, &here);
        }
        let status = o.field("status");
        let at = o.field("where");
        assert!(status == "rewritten" || status == "no-room", "{}: {:?}", here, o.line());
        // the first question asks for everything the step holds before it
        // changes the solver, so no question of the first round refuses
        // between the screen and dense mode
        assert!(!(status == "no-room" && (at == "classes" || at == "dense")), "{}: {:?}", here, o.line());
        if status == "no-room" && at == "screen" && o.field("rounds") == "0" {
            let base = solve(&cnf, &[&told, "--conflicts=2000"], true, Limits::default());
            assert_same_search(&o, &base, o.number("work"), &here);
        }
        let key = if status == "rewritten" { status.clone() } else { format!("{} where={}", status, at) };
        *seen.entry(key).or_default() += 1;
        let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room"));
        quiet = if status == "rewritten" && !room { quiet + 1 } else { 0 };
    }
    eprintln!("{}: told limits {} to {} MB; outcomes {:?}", name, from, mb - 1, seen);
    assert!(seen.get("rewritten").copied().unwrap_or(0) > 0, "{}: never rewritten: {:?}", name, seen);
    assert!(seen.keys().any(|k| k.starts_with(refused_at)), "{}: never turned away ({}): {:?}", name, refused_at, seen);
}

#[test]
fn told_limits_turn_the_step_away_before_it_changes_anything() {
    let fx = Fixture::new("twin-told");
    let (vars, mut cls) = hierarchical(4, 1);
    cls.push(vec![vars as i64 + 400_000, vars as i64 + 400_001]);
    // a screen's tables of 10 MB: turned away at the screen
    sweep_told(&fx, "high", vars + 400_001, &cls, 20, 16, "no-room where=screen");
    // a small screen and larger lists: turned away at the first question too,
    // which asks for the lists (as first built the step asked for them after
    // its screen, and a "no" there changed the search of the debug build at a
    // told limit of 14 MB: 17 chronological backtracks against 10)
    let (vars, cls) = hierarchical(9, 2);
    sweep_told(&fx, "blocks", vars, &cls, 20, 12, "no-room where=screen");
}
