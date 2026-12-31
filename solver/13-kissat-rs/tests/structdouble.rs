//! The double-counting pass (bead SAT-playground-d96.123.1,
//! src/structdouble.rs, `--structdouble`, on by default since 2026-12-26): one set of
//! literals split two ways into at-most-one constraints ("parts"), read from
//! the input, and the identity "as many parts of the first split have a true
//! literal as parts of the second" handed to the search, as definitions of
//! an indicator variable a part and a totalizer over fresh variables, every
//! clause derived in the stage's VeriPB proof; or the empty clause, where the
//! parts fixed at the root break the identity.
//!
//! The toys are the measuring tool's (tools/two-splits): a grid of rows and
//! columns, and the weighing toy (k balls, a pair variable for every ordered
//! pair of balls, at most one pair a ball, and two readers a ball).
//!
//! What must hold: seven pigeons in six holes (7 rows that each need a
//! variable, 6 columns of at most one) are refuted by the pass under any
//! names, signs and orders, in the stage and past the stage's clause limit,
//! and the proof passes the gate; where the pass hands clauses the answer is
//! right (a model checked against the input and printed over the input's
//! variables only; a refutation's proof through the gate); where it finds
//! nothing the search is the one without the pass, step for step (the work
//! clock higher by the pass's own work and by nothing else) and the proof is
//! the search's own; the work limit cuts the pass at any point without harm;
//! short of memory it steps aside; with the proof on stdout it is off; a
//! tampered proof is refused; and the control split has its formula.

mod common;

use common::{solver_bin, Fixture};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write as _;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn write_cnf(path: &Path, vars: i32, clauses: &[Vec<i32>]) {
    let mut out = std::io::BufWriter::new(fs::File::create(path).expect("create cnf"));
    writeln!(out, "p cnf {} {}", vars, clauses.len()).unwrap();
    for c in clauses {
        for l in c {
            write!(out, "{} ", l).unwrap();
        }
        writeln!(out, "0").unwrap();
    }
}

/// r rows and c columns of variables: at most one true variable a row (its
/// "not both" clauses) and a clause "one of the row" when `exact`; at most
/// one a column.
fn grid(r: usize, c: usize, exact: bool) -> (i32, Vec<Vec<i32>>) {
    let v = |i: usize, j: usize| (i * c + j + 1) as i32;
    let mut cls: Vec<Vec<i32>> = Vec::new();
    for i in 0..r {
        if exact {
            cls.push((0..c).map(|j| v(i, j)).collect());
        }
        for j in 0..c {
            for k in j + 1..c {
                cls.push(vec![-v(i, j), -v(i, k)]);
            }
        }
    }
    for j in 0..c {
        for i in 0..r {
            for k in i + 1..r {
                cls.push(vec![-v(i, j), -v(k, j)]);
            }
        }
    }
    ((r * c) as i32, cls)
}

/// The tool's weighing toy: k balls, a pair variable (l, r) for every l and
/// r ("l on the left pan opposite r"; the one of (b, b) is false), at most
/// one pair a ball, two readers a ball ("b on the left", "b on the right"),
/// and "one of the two readers" for the first `forced` balls. With every
/// ball forced and k odd it has no model: the balls on the pans come in
/// pairs.
fn weighing_toy(k: usize, forced: usize) -> (i32, Vec<Vec<i32>>) {
    let pv = |l: usize, r: usize| (l * k + r + 1) as i32;
    let mut cls: Vec<Vec<i32>> = Vec::new();
    for b in 0..k {
        cls.push(vec![-pv(b, b)]);
    }
    for b in 0..k {
        let mut cross: Vec<i32> = Vec::new();
        for o in 0..k {
            if o != b {
                cross.push(pv(b, o));
                cross.push(pv(o, b));
            }
        }
        for i in 0..cross.len() {
            for j in i + 1..cross.len() {
                cls.push(vec![-cross[i], -cross[j]]);
            }
        }
    }
    let base = (k * k) as i32;
    for b in 0..k {
        let left: Vec<i32> = (0..k).filter(|&o| o != b).map(|o| pv(b, o)).collect();
        let right: Vec<i32> = (0..k).filter(|&o| o != b).map(|o| pv(o, b)).collect();
        let (tl, tr) = (base + 2 * b as i32 + 1, base + 2 * b as i32 + 2);
        let mut c: Vec<i32> = vec![-tl];
        c.extend(&left);
        c.extend(&right);
        cls.push(c);
        let mut c: Vec<i32> = vec![-tr];
        c.extend(&left);
        c.extend(&right);
        cls.push(c);
        for &x in &right {
            cls.push(vec![-tl, -x]);
        }
        for &x in &left {
            cls.push(vec![-tr, -x]);
        }
        if b < forced {
            cls.push(vec![tl, tr]);
        }
    }
    ((k * k + 2 * k) as i32, cls)
}

/// A small generator of numbers, so that a test's shuffles are its own.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// The formula with its variables renamed, a random half of them negated,
/// its clauses in another order and their literals too.
fn shuffled(nv: i32, clauses: &[Vec<i32>], seed: u64) -> Vec<Vec<i32>> {
    let nv = nv as usize;
    let mut rng = Rng(seed);
    let mut perm: Vec<i32> = (1..=nv as i32).collect();
    for i in (1..nv).rev() {
        perm.swap(i, rng.below(i + 1));
    }
    let sign: Vec<i32> = (0..=nv).map(|_| if rng.below(2) == 0 { 1 } else { -1 }).collect();
    let mut out: Vec<Vec<i32>> = clauses
        .iter()
        .map(|c| {
            let mut d: Vec<i32> = c.iter().map(|&l| perm[l.unsigned_abs() as usize - 1] * sign[l.unsigned_abs() as usize] * l.signum()).collect();
            for i in (1..d.len()).rev() {
                d.swap(i, rng.below(i + 1));
            }
            d
        })
        .collect();
    for i in (1..out.len()).rev() {
        out.swap(i, rng.below(i + 1));
    }
    out
}

struct Outcome {
    stdout: String,
    stderr: String,
    /// The exit code; -1 when a signal ended the process.
    code: i32,
}

impl Outcome {
    /// The fields of the pass's last `c structdouble` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().rev().find_map(|l| l.strip_prefix("c structdouble "))?;
        Some(l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
    }
    /// How many lines the pass printed.
    fn lines(&self) -> usize {
        self.stdout.lines().filter(|l| l.starts_with("c structdouble ")).count()
    }
    fn field(&self, name: &str) -> String {
        self.line().and_then(|m| m.get(name).cloned()).unwrap_or_default()
    }
    fn number(&self, name: &str) -> u64 {
        self.field(name).parse().unwrap_or_else(|_| panic!("no number {} in {:?}", name, self.line()))
    }
    fn workclock(&self) -> BTreeMap<String, u64> {
        let l = self.stdout.lines().rev().find_map(|l| l.strip_prefix("c workclock ")).expect("a workclock line");
        l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.parse().unwrap())).collect()
    }
    fn answer(&self) -> &str {
        self.stdout.lines().find_map(|l| l.strip_prefix("s ")).unwrap_or("none")
    }
    /// The pass's line without the fields that are times.
    fn counts(&self) -> BTreeMap<String, String> {
        let mut m = self.line().expect("the pass's line");
        m.remove("read_ms");
        m.remove("hand_ms");
        m
    }
}

/// What a run is given beside its options.
#[derive(Default, Clone, Copy)]
struct Limits<'a> {
    /// A real address-space limit, in bytes.
    address_space: Option<u64>,
    /// SAT_LIMIT_TICKS.
    ticks: Option<u64>,
    /// SAT_CTL_VARS: the variables the control split splits on.
    ctl_vars: Option<&'a str>,
    /// The proof argument ("-": the proof goes to stdout, as text).
    proof: Option<&'a str>,
}

/// Run the solver. `stock`: the structure passes and engines of the shipped
/// defaults off (the pass alone in the stage). The pass is off unless
/// `options` name it (it is on by default since 2026-12-26; the 0 is given
/// by name, so that these tests mean what they meant when it was off).
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let named = options.iter().any(|o| o.starts_with("--structdouble="));
    let mut all: Vec<&str> = if named { Vec::new() } else { vec!["--structdouble=0"] };
    all.extend_from_slice(options);
    run_binary(cnf, &all, stock, limits)
}

/// The binary with the stock list first when `stock`, then `options`, and
/// nothing else: with no option, the binary's own defaults.
fn run_binary(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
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
    if let Some(vars) = limits.ctl_vars {
        cmd.env("SAT_CTL_VARS", vars);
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

fn plain() -> Limits<'static> {
    Limits::default()
}

fn with_proof(proof: &Path) -> Limits<'_> {
    Limits { proof: Some(proof.to_str().unwrap()), ..Limits::default() }
}

/// The proof gate's verdict on a refutation ("ok" when every stage passes).
fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// The gate's VeriPB stage alone (`proof_gate.check_stream`): every line of
/// the stage's proof holds and states the formula it derived, whatever the
/// answer (for a run that ended with a model).
fn stream(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools");
    let code = format!("import sys; sys.path.insert(0, {:?}); import proof_gate; print(proof_gate.check_stream({:?}, {:?}, 600))", root.display().to_string(), cnf.display().to_string(), proof.display().to_string());
    let out = Command::new("python3").arg("-c").arg(code).output().expect("run proof_gate.check_stream");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// The run answered "satisfiable", its model satisfies every clause, and it
/// names the input's variables and no other.
fn assert_model(o: &Outcome, vars: i32, clauses: &[Vec<i32>], what: &str) {
    assert_eq!((o.code, o.answer()), (10, "SATISFIABLE"), "{}: {:?}\n{}", what, o.line(), o.stderr);
    let mut truth: BTreeMap<i32, bool> = BTreeMap::new();
    for l in o.stdout.lines().filter_map(|l| l.strip_prefix("v ")) {
        for t in l.split_whitespace() {
            let x: i32 = t.parse().unwrap();
            if x != 0 {
                assert!(x.abs() <= vars, "{}: the model names variable {} of {}", what, x.abs(), vars);
                truth.insert(x.abs(), x > 0);
            }
        }
    }
    assert_eq!(truth.len(), vars as usize, "{}: the model's variables", what);
    for c in clauses {
        assert!(c.iter().any(|&y| truth.get(&y.abs()).copied() == Some(y > 0)), "{}: the model leaves the clause {:?} false", what, c);
    }
}

/// The pass refuted the formula by itself: its line says so, the answer is
/// "unsatisfiable", the search made no decision and met no conflict, and the
/// whole work of the run is the pass's (on the stock path: with the shipped
/// defaults the free-choice reading runs before it, past structclauses too).
fn assert_refuted(o: &Outcome, what: &str) {
    assert_refuted_in(o, true, what)
}

fn assert_refuted_in(o: &Outcome, stock: bool, what: &str) {
    assert_eq!(o.field("outcome"), "refuted", "{}: {:?}\n{}", what, o.line(), o.stderr);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", what);
    assert_eq!(o.lines(), 1, "{}: one line of the pass", what);
    let wc = o.workclock();
    assert_eq!((wc["conflicts"], wc["decisions"], wc["search_ticks"]), (0, 0, 0), "{}: the search ran", what);
    if stock {
        assert_eq!(wc["ticks"], o.number("ticks"), "{}: work on the clock that is not the pass's", what);
    } else {
        assert!(wc["ticks"] >= o.number("ticks"), "{}: the pass's work is not on the clock", what);
    }
}

/// The search is the same in both runs: every field of the work-clock line
/// is equal, but `ticks` and `work` are higher in `on` by `extra`, exactly.
fn assert_same_search(on: &Outcome, off: &Outcome, extra: u64, what: &str) {
    assert_eq!(on.answer(), off.answer(), "{}: the answer", what);
    assert_eq!(on.code, off.code, "{}: the exit code", what);
    let (a, b) = (on.workclock(), off.workclock());
    for (k, v) in &b {
        let add = if k == "ticks" || k == "work" { extra } else { 0 };
        assert_eq!(a.get(k).copied(), Some(v + add), "{}: work-clock field {} (the pass's own work is {})", what, k, extra);
    }
    assert_eq!(a.len(), b.len(), "{}: the work-clock lines have other fields", what);
    let model = |o: &Outcome| o.stdout.lines().filter(|l| l.starts_with("v ")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(model(on), model(off), "{}: the model", what);
}

fn place(stock: bool) -> &'static str {
    if stock {
        "the pass alone"
    } else {
        "the shipped defaults"
    }
}

/// The stage's files beside a proof are gone (nothing of them is left to
/// mislead the gate).
fn no_stage_files(proof: &Path) -> bool {
    !Path::new(&format!("{}.pbp", proof.display())).exists() && !Path::new(&format!("{}.derived.cnf", proof.display())).exists()
}

/// The stage's two files are beside the proof: its VeriPB proof and the
/// formula it derived, which the gate reads with the proof.
fn stage_files(proof: &Path) -> bool {
    Path::new(&format!("{}.pbp", proof.display())).exists() && Path::new(&format!("{}.derived.cnf", proof.display())).exists()
}

#[test]
fn seven_pigeons_in_six_holes_are_refuted_and_the_proof_passes_the_gate() {
    // 7 rows that need one variable each, 6 columns of at most one: the 7
    // row indicators are fixed true at the root, and the identity wants 7
    // parts of one split true against at most 6 of the other. Also 8 rows
    // and 7 columns, and renamed copies.
    let fx = Fixture::new("double-pigeons");
    for (r, c) in [(7usize, 6usize), (8, 7)] {
        let (vars, clauses) = grid(r, c, true);
        for seed in 0..3u64 {
            let cls = if seed == 0 { clauses.clone() } else { shuffled(vars, &clauses, seed * 7919 + r as u64) };
            let cnf = fx.path("toy.cnf");
            write_cnf(&cnf, vars, &cls);
            let here = format!("{} pigeons in {} holes, copy {}", r, c, seed);
            let bare = solve(&cnf, &["--structdouble=1"], true, plain());
            assert_refuted(&bare, &here);
            assert_eq!((bare.number("wide"), bare.number("wide_contradictions"), bare.number("wide_fixed")), (1, 1, r as u64), "{}: {:?}", here, bare.line());
            for binary in [false, true] {
                let proof = fx.path(if binary { "toy.drat.bin" } else { "toy.drat" });
                let mut options = vec!["--structdouble=1"];
                if !binary {
                    options.push("--no-binary");
                }
                let o = solve(&cnf, &options, true, with_proof(&proof));
                assert_refuted(&o, &here);
                // the same line with a proof file and without (the proof is
                // counted and paid in both)
                assert_eq!(o.counts(), bare.counts(), "{}: the pass's line with a proof file", here);
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate (binary {})", here, binary);
                assert!(stage_files(&proof), "{}: the stage's files beside the proof", here);
            }
            // off: no line
            let off = solve(&cnf, &["--conflicts=0"], true, plain());
            assert!(off.line().is_none(), "{}: a line with the option off", here);
        }
    }
}

#[test]
fn the_pass_is_on_by_default() {
    // On by default since 2026-12-26 (bead SAT-playground-d96.123.10, the
    // owner's "1. On by default"). With no option the binary's defaults run
    // the pass, and the run is the run given --structdouble=1: the same
    // answer and model, the same work-clock line, the same line of the pass
    // but for its times, and the same proof. The stock list gives
    // --structdouble=0, so on the stock path the pass is off.
    let fx = Fixture::new("double-default");
    let mut cases = Vec::new();
    let (v, c) = grid(5, 6, true);
    cases.push(("5 rows that need one of 6 columns", v, c, true));
    let (v, c) = grid(7, 6, true);
    cases.push(("7 rows that need one of 6 columns", v, c, false));
    let (v, c) = weighing_toy(6, 5);
    cases.push(("five of six balls on the pans", v, c, true));
    for (what, vars, clauses, model) in cases {
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let (p, q) = (fx.path("plain.drat"), fx.path("named.drat"));
        let a = run_binary(&cnf, &["--no-binary"], false, with_proof(&p));
        let b = run_binary(&cnf, &["--structdouble=1", "--no-binary"], false, with_proof(&q));
        assert!(a.line().is_some(), "{}: no line of the pass with no option", what);
        assert_eq!(a.counts(), b.counts(), "{}: the pass's line, no option against --structdouble=1", what);
        assert_eq!((a.code, a.answer(), a.workclock()), (b.code, b.answer(), b.workclock()), "{}: no option against --structdouble=1", what);
        assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof", what);
        if model {
            assert_model(&a, vars, &clauses, what);
        } else {
            assert_eq!((a.code, a.answer()), (20, "UNSATISFIABLE"), "{}", what);
            assert_eq!(gate(&cnf, &p), "ok", "{}: the gate", what);
        }
        // the stock path: the pass is off, as if it were given the 0
        let c = run_binary(&cnf, &[], true, plain());
        let d = run_binary(&cnf, &["--structdouble=0"], true, plain());
        assert!(c.line().is_none() && d.line().is_none(), "{}: a line of the pass on the stock path", what);
        assert_eq!((c.answer(), c.workclock()), (d.answer(), d.workclock()), "{}: the stock path against --structdouble=0", what);
    }
}

#[test]
fn with_the_shipped_defaults_an_earlier_step_may_answer_first() {
    // The pass is the stage's last: where an earlier pass refutes the
    // formula it says so and does nothing; the answer and its proof are the
    // ones without it.
    let fx = Fixture::new("double-shipped");
    let (vars, clauses) = grid(7, 6, true);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
    let on = solve(&cnf, &["--structdouble=1", "--no-binary"], false, with_proof(&p));
    let off = solve(&cnf, &["--no-binary"], false, with_proof(&q));
    assert_eq!((on.code, on.answer()), (20, "UNSATISFIABLE"));
    let status = on.field("status");
    if status == "skipped" {
        assert_eq!(on.field("where"), "refuted-before", "{:?}", on.line());
        assert_same_search(&on, &off, 0, "skipped");
        assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "the proof");
    } else {
        assert_refuted(&on, "the shipped defaults");
    }
    assert_eq!(gate(&cnf, &p), "ok");
}

/// The formulas on which the pass hands clauses to the search: name, the
/// formula, and whether it has a model.
fn handed_cases() -> Vec<(&'static str, i32, Vec<Vec<i32>>, bool)> {
    let mut cases = Vec::new();
    let (v, c) = grid(4, 6, true);
    cases.push(("4 rows that need one of 6 columns", v, c, true));
    let (v, c) = grid(5, 6, true);
    cases.push(("5 rows that need one of 6 columns", v, c, true));
    // every ball on a pan: four balls in two pairs; five balls cannot pair
    let (v, c) = weighing_toy(4, 4);
    cases.push(("four balls on the pans", v, c, true));
    let (v, c) = weighing_toy(5, 5);
    cases.push(("five balls on the pans", v, c, false));
    let (v, c) = weighing_toy(7, 7);
    cases.push(("seven balls on the pans", v, c, false));
    let (v, c) = weighing_toy(6, 5);
    cases.push(("five of six balls on the pans", v, c, true));
    cases
}

#[test]
fn where_the_pass_hands_clauses_every_answer_is_checked() {
    let fx = Fixture::new("double-handed");
    for (what, vars, clauses, model) in handed_cases() {
        for seed in 0..2u64 {
            let cls = if seed == 0 { clauses.clone() } else { shuffled(vars, &clauses, seed * 104729 + vars as u64) };
            let cnf = fx.path("toy.cnf");
            write_cnf(&cnf, vars, &cls);
            for stock in [true, false] {
                for binary in [false, true] {
                    let here = format!("{}, copy {} ({}, binary {})", what, seed, place(stock), binary);
                    let proof = fx.path(if binary { "toy.drat.bin" } else { "toy.drat" });
                    let mut options = vec!["--structdouble=1"];
                    if !binary {
                        options.push("--no-binary");
                    }
                    let o = solve(&cnf, &options, stock, with_proof(&proof));
                    if stock {
                        assert_eq!(o.field("outcome"), "handed", "{}: {:?}", here, o.line());
                        assert!(o.number("handed") > 0 && o.number("fresh") > 0, "{}", here);
                    } else {
                        // an earlier pass may answer first (the pairing pass
                        // refutes the weighing toys without a model)
                        let s = o.field("status");
                        assert!(o.field("outcome") == "handed" || s == "skipped", "{}: {:?}", here, o.line());
                    }
                    if model {
                        assert_model(&o, vars, &cls, &here);
                    } else {
                        assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
                        assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
                    }
                    if o.field("outcome") == "handed" {
                        assert!(stage_files(&proof), "{}: the stage's files beside the proof", here);
                        // and whatever the answer, the stage's proof holds
                        assert_eq!(stream(&cnf, &proof), "ok", "{}: the stage's proof", here);
                    }
                }
                // and with no proof file: the same line of the pass
                let a = solve(&cnf, &["--structdouble=1"], stock, plain());
                let b = solve(&cnf, &["--structdouble=1", "--no-binary"], stock, with_proof(&fx.path("again.drat")));
                if a.line().is_some() {
                    assert_eq!(a.counts(), b.counts(), "{}, copy {}: the line without a proof file", what, seed);
                }
                if model {
                    assert_model(&a, vars, &cls, what);
                } else {
                    assert_eq!(a.answer(), "UNSATISFIABLE", "{}", what);
                }
            }
        }
    }
}

#[test]
fn where_nothing_is_found_the_search_is_the_old_one() {
    let fx = Fixture::new("double-nothing");
    let mut cases: Vec<(String, std::path::PathBuf)> = Vec::new();
    // seven pigeons with "not both" in the holes only: one split
    let php = fx.path("php.cnf");
    common::php(6, &php);
    cases.push(("seven pigeons, one split".to_string(), php));
    let random = fx.path("random.cnf");
    common::random_3sat(150, 4.2, 11, &random);
    cases.push(("random clauses of three literals".to_string(), random));
    // a grid with no clause of six literals: nothing to read
    let (v, c) = grid(4, 6, false);
    let g = fx.path("grid.cnf");
    write_cnf(&g, v, &c);
    cases.push(("a grid of at most one".to_string(), g));
    // clauses of seven literals with no "not both" among them
    let mut rng = Rng(5);
    let long: Vec<Vec<i32>> = (0..300).map(|_| (0..7).map(|_| (1 + rng.below(60)) as i32 * if rng.below(2) == 0 { 1 } else { -1 }).collect()).collect();
    let l = fx.path("long.cnf");
    write_cnf(&l, 60, &long);
    cases.push(("random clauses of seven literals".to_string(), l));
    for (what, cnf) in &cases {
        for stock in [true, false] {
            for with_file in [false, true] {
                let here = format!("{} ({}, {})", what, place(stock), if with_file { "with a proof file" } else { "no proof file" });
                let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
                let (lon, loff) = if with_file { (with_proof(&p), with_proof(&q)) } else { (plain(), plain()) };
                let on = solve(cnf, &["--structdouble=1", "--conflicts=100000", "--no-binary"], stock, lon);
                let off = solve(cnf, &["--conflicts=100000", "--no-binary"], stock, loff);
                assert!(off.line().is_none(), "{}", here);
                let line = on.line().unwrap_or_else(|| panic!("{}: no line of the pass", here));
                // (with the shipped defaults an earlier step may refute the
                // formula first, and the pass says so)
                let skipped = on.field("status") == "skipped";
                assert!(on.field("outcome") == "nothing" || (!stock && skipped && on.field("where") == "refuted-before"), "{}: {:?}", here, line);
                let extra = if skipped { 0 } else { on.number("ticks") };
                assert_same_search(&on, &off, extra, &here);
                if with_file {
                    assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof is not the search's own", here);
                    // (with the shipped defaults another pass may have
                    // derived something and left the stage's files)
                    assert!(!stock || no_stage_files(&p), "{}: a file of the stage beside the proof", here);
                    if on.code == 20 {
                        assert_eq!(gate(cnf, &p), "ok", "{}: the gate", here);
                    }
                }
            }
        }
    }
}

/// The lines of the stage's passes but this one's, with their fields of
/// time taken out (the steps after the stage, the control split and the
/// engines, read the formula the search gets, with the clauses handed over).
fn other_lines(o: &Outcome) -> Vec<String> {
    o.stdout
        .lines()
        .filter(|l| (l.starts_with("c struct") || l.starts_with("c free")) && !l.starts_with("c structdouble ") && !l.starts_with("c structure "))
        .map(|l| l.split_whitespace().filter(|t| !t.starts_with("ms=") && !t.ends_with("_ms") && !t.starts_with("seconds=") && !t.starts_with("pre=")).collect::<Vec<_>>().join(" "))
        .collect()
}

#[test]
fn a_formula_past_the_stage_s_clause_limit_is_read_too() {
    // nine of the ten weighing formulas the pass was built for have 19 to
    // 47 million clauses, past structclauses: the pass has a clause limit of
    // its own and runs there alone, with the stage's proof files
    let fx = Fixture::new("double-large");
    let (pv, pigeons) = grid(7, 6, true);
    let cnf = fx.path("pigeons.cnf");
    write_cnf(&cnf, pv, &pigeons);
    for stock in [true, false] {
        let here = format!("pigeons past structclauses ({})", place(stock));
        let whole = solve(&cnf, &["--structdouble=1"], true, plain());
        assert_refuted(&whole, &here);
        for binary in [false, true] {
            let proof = fx.path("toy.drat");
            let mut options = vec!["--structdouble=1", "--structclauses=10"];
            if !binary {
                options.push("--no-binary");
            }
            let o = solve(&cnf, &options, stock, with_proof(&proof));
            assert_refuted_in(&o, stock, &here);
            assert_eq!(o.counts(), whole.counts(), "{}: the pass's line", here);
            assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate (binary {})", here, binary);
        }
        // past the pass's own limit it says so and the search answers
        let o = solve(&cnf, &["--structdouble=1", "--structclauses=10", "--structdoubleclauses=10"], stock, plain());
        assert_eq!(o.field("status"), "overflow", "{}: {:?}", here, o.line());
        assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}: the search's answer", here);
        let off = solve(&cnf, &["--structclauses=10"], stock, plain());
        assert_same_search(&o, &off, 0, &here);
    }
    // clauses handed over past the limit: the answers are checked
    for (what, vars, clauses, model) in handed_cases() {
        let cnf = fx.path("handed.cnf");
        write_cnf(&cnf, vars, &clauses);
        for stock in [true, false] {
            let here = format!("{} past structclauses ({})", what, place(stock));
            let proof = fx.path("handed.drat");
            let o = solve(&cnf, &["--structdouble=1", "--structclauses=10", "--no-binary"], stock, with_proof(&proof));
            assert_eq!(o.field("outcome"), "handed", "{}: {:?}", here, o.line());
            if model {
                assert_model(&o, vars, &clauses, &here);
            } else {
                assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
            }
            // the same reading and hand-over as in the stage
            let inside = solve(&cnf, &["--structdouble=1", "--no-binary"], true, with_proof(&fx.path("inside.drat")));
            assert_eq!(o.counts(), inside.counts(), "{}: the line in the stage and past it", here);
        }
    }
    // no other pass starts on a formula past the limit with the option on:
    // with the shipped defaults, every other pass's line is the line of the
    // run without the option
    for (what, vars, clauses, _) in handed_cases().into_iter().take(2) {
        let cnf = fx.path("others.cnf");
        write_cnf(&cnf, vars, &clauses);
        let on = solve(&cnf, &["--structdouble=1", "--structclauses=10", "--conflicts=0"], false, plain());
        let off = solve(&cnf, &["--structclauses=10", "--conflicts=0"], false, plain());
        assert_eq!(other_lines(&on), other_lines(&off), "{}: the other passes' lines past structclauses", what);
    }
}

/// The proof lines of a run whose proof went to stdout as text: every line
/// that is no comment, no answer and no part of a model.
fn proof_on_stdout(o: &Outcome, to: &Path) {
    let mut out = std::io::BufWriter::new(fs::File::create(to).expect("create the proof file"));
    for l in o.stdout.lines() {
        if matches!(l.as_bytes().first(), Some(b'd' | b'-' | b'0'..=b'9')) {
            writeln!(out, "{}", l).unwrap();
        }
    }
}

#[test]
fn with_the_proof_on_stdout_the_pass_is_off() {
    // The stage cannot write its own proof file when the proof goes to
    // stdout: the pass says so and the search is the one without it.
    let fx = Fixture::new("double-stdout");
    let (vars, clauses) = grid(7, 6, true);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    for stock in [true, false] {
        for past in [false, true] {
            let here = format!("the proof on stdout ({}{})", place(stock), if past { ", past structclauses" } else { "" });
            let mut on_opts = vec!["--structdouble=1"];
            let mut off_opts: Vec<&str> = Vec::new();
            if past {
                on_opts.push("--structclauses=10");
                off_opts.push("--structclauses=10");
            }
            let on = solve(&cnf, &on_opts, stock, Limits { proof: Some("-"), ..plain() });
            let off = solve(&cnf, &off_opts, stock, Limits { proof: Some("-"), ..plain() });
            assert_eq!((on.field("status"), on.field("where")), ("off".to_string(), "no-proof-file".to_string()), "{}: {:?}", here, on.line());
            assert_same_search(&on, &off, 0, &here);
            let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
            proof_on_stdout(&on, &p);
            proof_on_stdout(&off, &q);
            assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof", here);
            assert_eq!(gate(&cnf, &p), "ok", "{}: the gate", here);
        }
    }
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("double-sweep");
    // the weighing toy of twelve balls (clauses handed, a model) and nine
    // pigeons in eight holes (refuted)
    let (wv, w) = weighing_toy(12, 0);
    let (pv, p) = grid(9, 8, true);
    for (what, vars, clauses) in [("twelve balls", wv, w), ("nine pigeons", pv, p)] {
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("toy.drat");
        let free = solve(&cnf, &["--structdouble=1", "--no-binary"], true, with_proof(&proof));
        let outcome = free.field("outcome");
        assert!(outcome == "handed" || outcome == "refuted", "{}: {:?}", what, free.line());
        let full = free.number("ticks");
        let fields = free.counts();
        // every limit from none to past the pass's whole work, in the
        // option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let step = (top / 60).max(1);
        let mut ks: Vec<u64> = (0..=top).step_by(step as usize).collect();
        ks.extend([full / 1000, full / 1000 + 1]);
        let mut whole_from: Option<u64> = None;
        let mut cut = 0;
        for k in ks {
            let o = solve(&cnf, &["--structdouble=1", &format!("--structdoubleticks={}", k), "--no-binary"], true, with_proof(&proof));
            let here = format!("{}: a limit of {}K (the pass takes {})", what, k, full);
            let spent = o.number("ticks");
            assert!(spent <= k * 1000, "{}: the pass ran to {}", here, spent);
            if o.field("outcome") == outcome {
                assert!(k * 1000 >= full, "{}: whole below its work", here);
                assert_eq!(o.counts(), fields, "{}: every count of the whole run", here);
                whole_from = Some(whole_from.map_or(k, |w| w.min(k)));
            } else {
                // a cut: nothing handed; the search answers from the input
                assert_eq!((o.field("status"), o.field("where"), o.field("outcome")), ("limit".to_string(), "ticks".to_string(), "nothing".to_string()), "{}: {:?}", here, o.line());
                assert!(k * 1000 <= full, "{}: cut with room for the whole pass", here);
                cut += 1;
            }
            match o.code {
                10 => assert_model(&o, vars, &clauses, &here),
                20 => assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here),
                code => panic!("{}: exit code {}", here, code),
            }
            assert!(no_stage_files(&proof) || o.field("outcome") != "nothing", "{}: a file of the stage after a cut", here);
        }
        assert!(cut > 3 && whole_from.is_some(), "{}: cut {} times, whole from {:?}", what, cut, whole_from);
        // tick by tick through the solver's own limit (SAT_LIMIT_TICKS): the
        // pass never runs past it
        let step = (full / 41).max(1);
        let mut ticks = 0;
        while ticks <= full + 2 * step {
            let o = solve(&cnf, &["--structdouble=1"], true, Limits { ticks: Some(ticks), ..plain() });
            let here = format!("{}: a tick limit of {} (the pass takes {})", what, ticks, full);
            assert!(o.number("ticks") <= ticks, "{}: the pass ran to {}", here, o.number("ticks"));
            if o.field("outcome") != outcome {
                assert_eq!(o.field("status"), "limit", "{}: {:?}", here, o.line());
                assert!(ticks <= full, "{}: cut with room for the whole pass", here);
            }
            assert!(matches!(o.code, 0 | 10 | 20), "{}: exit code {}", here, o.code);
            if o.code == 10 {
                assert_model(&o, vars, &clauses, &here);
            }
            ticks += step;
        }
    }
}

/// True when this process has no address-space limit of its own.
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

/// The run ended with an answer or at its conflict limit, not on a signal or
/// an error.
fn ended(o: &Outcome) -> bool {
    matches!(o.code, 0 | 10 | 20)
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    let fx = Fixture::new("double-room");
    // the weighing toy of twenty balls: 400 pair variables, 30,000 clauses
    // of "not both", and the pass's tables come to a megabyte or two
    let (vars, clauses) = weighing_toy(20, 0);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    // told of a limit far below what the process holds: the stage or the
    // pass is refused, and the search goes on
    for past in [false, true] {
        let mut options = vec!["--structdouble=1", "--memlimit=1", "--conflicts=2000"];
        if past {
            options.push("--structclauses=10");
        }
        let o = solve(&cnf, &options, true, plain());
        assert_eq!(o.field("status"), "no-room", "{:?}", o.line());
        assert!(ended(&o), "exit code {}; stderr:\n{}", o.code, o.stderr);
    }
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let proof = fx.path("toy.drat");
    for (what, proof) in [("no proof file", None), ("a proof file", Some(proof.as_path()))] {
        sweep_limits(&cnf, vars, &clauses, proof, what);
    }
}

/// The toy under real address-space limits a megabyte apart, from the least
/// the run without the pass lives with: the run ends with an answer or at
/// its conflict limit, the pass's line says "found" with its clauses handed
/// (what it says with all the memory it wants), or that memory was short,
/// and an answer is checked.
fn sweep_limits(cnf: &Path, vars: i32, clauses: &[Vec<i32>], proof: Option<&Path>, what: &str) {
    let limits = |mb: u64| Limits { address_space: Some(mb << 20), proof: proof.map(|p| p.to_str().unwrap()), ..Limits::default() };
    let lives = |mb: u64| ended(&solve(cnf, &["--conflicts=2000"], true, limits(mb)));
    let (mut low, mut high) = (4u64, 2048u64);
    assert!(!lives(low) && lives(high), "{}: the two ends of the search", what);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if lives(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    let least = high;
    for past in [false, true] {
        let on: &[&str] = if past { &["--structdouble=1", "--conflicts=2000", "--structclauses=10"] } else { &["--structdouble=1", "--conflicts=2000"] };
        let here0 = format!("{}, {}", what, if past { "past structclauses" } else { "in the stage" });
        let mut statuses: BTreeMap<String, usize> = BTreeMap::new();
        for mb in least..least + 40 {
            let o = solve(cnf, on, true, limits(mb));
            let here = format!("{}, a real limit of {} MB (the run without the pass needs {})", here0, mb, least);
            if !ended(&o) {
                // right at the least limit the stage's buffer can be the
                // straw: allowed when the allocator failed while no step of
                // ours ran, within an eighth and a megabyte above the least
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                let band = (least << 20) + (least << 20) / 8 + (1 << 20);
                assert!(o.code == -1 && step == "none" && (mb << 20) < band, "{}: exit code {}, the allocator's step {}; the pass's line {:?}; stderr:\n{}", here, o.code, step, o.line(), o.stderr);
                *statuses.entry("died".to_string()).or_default() += 1;
                continue;
            }
            let outcome = o.field("outcome");
            let status = o.field("status");
            assert!(outcome == "handed" || status == "no-room" || status == "stopped", "{}: {:?}", here, o.line());
            if o.code == 10 {
                assert_model(&o, vars, clauses, &here);
            }
            *statuses.entry(if outcome == "handed" { "handed".to_string() } else { status }).or_default() += 1;
        }
        let o = solve(cnf, on, true, limits(least + 256));
        assert_eq!(o.field("outcome"), "handed", "{}, with 256 MB to spare: {:?}", here0, o.line());
        eprintln!("{}: the run without the pass needs {} MB; outcomes {:?}", here0, least, statuses);
    }
}

#[test]
fn a_table_that_finds_no_room_ends_the_pass() {
    // The pass's tables by literal are made one after the other, each asked
    // for first. The pigeons with their variable numbers 20,000 apart (840,000
    // numbers for 42 variables) make them megabytes; told of a limit a
    // megabyte higher each time (`--memlimit`: nothing fails for real, every
    // question is answered against the told limit), the pass is refused one
    // table or another, then nothing. A refusal ends the pass at once with
    // nothing derived, and the search answers. Past `structclauses` the pass
    // asks for each of its tables itself; in the stage, the stage's own
    // question before its first pass (160 bytes a variable and a quarter of
    // the limit) comes first and covers the tables of this toy.
    let fx = Fixture::new("double-room-tables");
    let (vars, clauses) = grid(7, 6, true);
    let spread = 20_000;
    let sparse: Vec<Vec<i32>> = clauses.iter().map(|c| c.iter().map(|&l| l * spread).collect()).collect();
    let cnf = fx.path("sparse.cnf");
    write_cnf(&cnf, vars * spread, &sparse);
    for past in [true, false] {
        let mut on = vec!["--structdouble=1".to_string()];
        if past {
            on.push("--structclauses=10".to_string());
        }
        let run = |mb: u64| {
            let mut o: Vec<String> = on.clone();
            o.push(format!("--memlimit={}", mb));
            let refs: Vec<&str> = o.iter().map(String::as_str).collect();
            solve(&cnf, &refs, true, plain())
        };
        let refs: Vec<&str> = on.iter().map(String::as_str).collect();
        let free = solve(&cnf, &refs, true, plain());
        let place = if past { "past structclauses" } else { "in the stage" };
        assert_refuted(&free, place);
        // the least told limit under which the pass runs to its end
        let whole = |mb: u64| run(mb).field("outcome") == "refuted";
        let (mut low, mut high) = (1u64, 8192u64);
        assert!(!whole(low) && whole(high), "{}: the two ends of the search", place);
        while high - low > 1 {
            let mid = (low + high) / 2;
            if whole(mid) {
                high = mid;
            } else {
                low = mid;
            }
        }
        let below = if past { 40 } else { 8 };
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        for mb in high.saturating_sub(below).max(1)..high + 4 {
            let o = run(mb);
            let here = format!("{}, told of a limit of {} MB (the pass runs to its end from {})", place, mb, high);
            if o.field("outcome") == "refuted" {
                assert!(mb >= high, "{}: {:?}", here, o.line());
                assert_refuted(&o, &here);
                assert_eq!(o.counts(), free.counts(), "{}: the pass's line", here);
                *seen.entry("refuted".to_string()).or_default() += 1;
            } else {
                assert_eq!(o.field("status"), "no-room", "{}: {:?}", here, o.line());
                assert!(mb < high, "{}: {:?}", here, o.line());
                let line = o.line().unwrap();
                assert!(!line.contains_key("outcome") || o.field("outcome") == "nothing", "{}: {:?}", here, line);
                // nothing derived: the search refutes the formula itself
                assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
                // and nothing was asked for after the "no" (src/room.rs)
                assert!(!o.stdout.contains(" late="), "{}: {}", here, o.stdout);
                *seen.entry(format!("no-room {}", o.field("where"))).or_default() += 1;
            }
        }
        eprintln!("{}: the pass runs to its end from {} MB; outcomes {:?}", place, high, seen);
        assert!(seen.contains_key("refuted"), "{}: {:?}", place, seen);
        if past {
            // refused at more than one of its own steps
            let steps = seen.keys().filter(|k| k.starts_with("no-room") && *k != "no-room stage").count();
            assert!(steps >= 2, "{}: the refusals seen: {:?}", place, seen);
        } else {
            assert!(seen.contains_key("no-room stage"), "{}: the refusals seen: {:?}", place, seen);
        }
    }
}

#[test]
fn a_tampered_proof_is_refused() {
    // The gate refuses the pass's proof with one of its steps changed: a
    // definition with the wrong value for its new variable, an exclusion
    // that unit propagation does not give, a clause handed over with a
    // literal left out.
    let fx = Fixture::new("double-tampered");
    let (vars, clauses) = grid(7, 6, true);
    let cnf = fx.path("pigeons.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("pigeons.drat");
    let o = solve(&cnf, &["--structdouble=1", "--no-binary", "--structclauses=10"], true, with_proof(&proof));
    assert_refuted(&o, "pigeons");
    assert_eq!(gate(&cnf, &proof), "ok");
    // past structclauses the stage's files are the pass's alone; keep them
    // for the tampering (the run that passed the gate kept them? the gate
    // reads them beside the proof)
    let pbp = format!("{}.pbp", proof.display());
    let text = fs::read_to_string(&pbp).unwrap_or_else(|e| panic!("the stage's proof {}: {}", pbp, e));
    let lines: Vec<&str> = text.lines().collect();
    // the literals of a line "rup 1 a 1 b ... >= 1 ;" or "red 1 a 1 b ... >= ..."
    fn terms(l: &str) -> Vec<String> {
        let head = l.split(" >= ").next().unwrap();
        head.split_whitespace().skip(1).collect::<Vec<_>>().chunks(2).map(|c| c[1].to_string()).collect()
    }
    let refused = |changed: &str, what: &str| {
        fs::write(&pbp, changed).unwrap();
        let verdict = gate(&cnf, &proof);
        assert_ne!(verdict, "ok", "{}: the gate took it", what);
        fs::write(&pbp, &text).unwrap();
    };
    // (1) a definition's witness turned around: "a member makes the part's
    // variable true", with the variable set false (a definition "the part's
    // variable makes a member true" of a part whose clause is in the
    // formula holds with any witness: that is no tampering)
    let k = lines.iter().position(|l| l.starts_with("red 1 x") && terms(l).len() == 2 && l.ends_with("-> 1 ;")).expect("a definition");
    let mut changed: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
    changed[k] = changed[k].replace("-> 1 ;", "-> 0 ;");
    refused(&(changed.join("\n") + "\n"), "a witness turned around");
    // (2) the first exclusion: a pair from two rows and two columns, which
    // nothing excludes (variables 1 and 8 are row 0 column 0 and row 1
    // column 1)
    let k = lines.iter().position(|l| l.starts_with("rup 1 ~x") && terms(l).len() == 2).expect("an exclusion");
    let mut changed: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
    changed[k] = "rup 1 ~x1 1 ~x8 >= 1 ;".to_string();
    refused(&(changed.join("\n") + "\n"), "an exclusion that does not follow");
    assert_eq!(gate(&cnf, &proof), "ok", "the proof put back");
    // (3) a clause handed over, restated with a literal left out, in the
    // proof and in the derived formula: on the grid of 4 rows and 6 columns,
    // which has models, the first clause of the totalizer's three literals
    // (two inputs below the lowest node and its output "at least two"):
    // without the output it says "not both inputs", which two columns used
    // at once break
    let (gv, g) = grid(4, 6, true);
    let cnf = fx.path("grid.cnf");
    write_cnf(&cnf, gv, &g);
    let proof = fx.path("grid.drat");
    let o = solve(&cnf, &["--structdouble=1", "--no-binary"], true, with_proof(&proof));
    assert_eq!(o.field("outcome"), "handed", "{:?}", o.line());
    assert_model(&o, gv, &g, "the grid");
    assert_eq!(stream(&cnf, &proof), "ok");
    let pbp = format!("{}.pbp", proof.display());
    let der = format!("{}.derived.cnf", proof.display());
    let text = fs::read_to_string(&pbp).unwrap();
    let dtext = fs::read_to_string(&der).unwrap();
    let all: Vec<&str> = text.lines().collect();
    let fresh = |t: &String| t.trim_start_matches('~').trim_start_matches('x').parse::<i32>().unwrap() > gv;
    let k = all.iter().position(|l| l.starts_with("rup ") && terms(l).len() == 3 && terms(l).iter().all(fresh)).expect("a restated clause");
    let lits = terms(all[k]);
    let short = format!("rup 1 {} 1 {} >= 1 ;", lits[0], lits[1]);
    let as_dimacs = |t: &str| if let Some(v) = t.strip_prefix("~x") { format!("-{}", v) } else { t.trim_start_matches('x').to_string() };
    let words = |l: &str| l.split_whitespace().map(str::to_string).collect::<Vec<_>>();
    let want: Vec<String> = vec![as_dimacs(&lits[0]), as_dimacs(&lits[1]), as_dimacs(&lits[2]), "0".to_string()];
    let at = dtext.lines().position(|l| {
        let mut a = words(l);
        let mut b = want.clone();
        a.sort();
        b.sort();
        a == b
    });
    let at = at.unwrap_or_else(|| panic!("the clause {:?} in the derived formula", want));
    let changed: Vec<String> = text.lines().enumerate().map(|(i, l)| if i == k { short.clone() } else { l.to_string() }).collect();
    let dchanged: Vec<String> = dtext.lines().enumerate().map(|(i, l)| if i == at { format!("{} {} 0", as_dimacs(&lits[0]), as_dimacs(&lits[1])) } else { l.to_string() }).collect();
    fs::write(&pbp, changed.join("\n") + "\n").unwrap();
    fs::write(&der, dchanged.join("\n") + "\n").unwrap();
    assert_ne!(stream(&cnf, &proof), "ok", "a clause with a literal left out: the checker took it");
}

#[test]
fn the_control_split_gets_the_formula_the_search_gets() {
    // The control split (src/control.rs) asks sub-solvers about the cases of
    // a few variables, on the formula the search sees: the clauses the pass
    // hands over and the input. Its answers are checked; where the pass
    // hands nothing the split's lines are the ones without the pass.
    let fx = Fixture::new("double-split");
    let split = ["--ctlsplit=1", "--ctlsplitbits=3", "--ctlsplitratio=100000", "--conflicts=0"];
    let (gv, g) = grid(4, 6, true);
    let (bv, b) = weighing_toy(5, 5);
    let php = fx.path("php6.cnf");
    common::php(6, &php);
    let cases: Vec<(&str, i32, Option<Vec<Vec<i32>>>, bool)> = vec![("the grid", gv, Some(g), true), ("five balls", bv, Some(b), false), ("seven pigeons, one split", 42, None, false)];
    for (what, vars, clauses, model) in cases {
        let cnf = if let Some(cls) = &clauses {
            let p = fx.path("case.cnf");
            write_cnf(&p, vars, cls);
            p
        } else {
            php.clone()
        };
        for past in [false, true] {
            let here = format!("{}{}", what, if past { ", past structclauses" } else { "" });
            let proof = fx.path("split.drat");
            let mut on: Vec<&str> = split.to_vec();
            on.push("--structdouble=1");
            on.push("--no-binary");
            if past {
                on.push("--structclauses=10");
            }
            let o = solve(&cnf, &on, true, Limits { ctl_vars: Some("1,2,3"), ..with_proof(&proof) });
            assert!(o.stdout.lines().any(|l| l.starts_with("c control ctlsplit=1")), "{}: the split's line:\n{}", here, o.stdout);
            match o.code {
                10 => assert_model(&o, vars, clauses.as_ref().unwrap(), &here),
                20 => assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here),
                code => panic!("{}: exit code {} ({:?})", here, code, o.line()),
            }
            assert_eq!(o.code == 10, model, "{}: the answer", here);
        }
    }
}

#[test]
fn the_dump_names_a_file_of_its_own() {
    // SAT_STRUCTDOUBLE_DUMP names a file for the reading, in the tool's
    // --dump form; a file that is there already is left alone
    let fx = Fixture::new("double-dump");
    let (vars, clauses) = grid(4, 6, true);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let dump = fx.path("dump.txt");
    let _ = fs::remove_file(&dump);
    let run = || {
        let mut cmd = Command::new(solver_bin());
        cmd.args(common::STOCK_PATH).args(["--structdouble=1", "--conflicts=0"]).arg(&cnf);
        for key in common::SOLVER_ENV_VARS {
            cmd.env_remove(key);
        }
        cmd.env("SAT_STRUCTDOUBLE_DUMP", &dump);
        cmd.output().expect("run sat-solver")
    };
    run();
    let text = fs::read_to_string(&dump).expect("the dump");
    assert!(text.starts_with("component 0 p=6 q=4 literals=24 fixed_a=0 fixed_b=4 contradiction=0 wide=1"), "{}", text);
    assert_eq!(text.lines().filter(|l| l.starts_with("A ") || l.starts_with("B ")).count(), 10, "{}", text);
    fs::write(&dump, "mine\n").unwrap();
    run();
    assert_eq!(fs::read_to_string(&dump).unwrap(), "mine\n");
}

#[test]
fn the_incremental_test_mode_turns_the_pass_off() {
    let fx = Fixture::new("double-inccnf");
    let (_, clauses) = grid(7, 6, true);
    let cnf = fx.path("toy.icnf");
    let mut out = std::io::BufWriter::new(fs::File::create(&cnf).unwrap());
    writeln!(out, "p inccnf").unwrap();
    for c in &clauses {
        for l in c {
            write!(out, "{} ", l).unwrap();
        }
        writeln!(out, "0").unwrap();
    }
    writeln!(out, "a 0").unwrap();
    drop(out);
    let o = solve(&cnf, &["--inccnf=1", "--structdouble=1"], false, plain());
    assert!(o.line().is_none(), "a line of the pass in the incremental mode:\n{}", o.stdout);
    assert!(o.stdout.contains("turned off") && o.stdout.contains("structdouble"), "the message:\n{}", o.stdout);
    assert!(o.stdout.contains("UNSATISFIABLE"), "the question's answer:\n{}", o.stdout);
}

#[test]
fn the_pass_s_clause_limit_holds_in_the_stage_too() {
    // structdoubleclauses is the pass's own limit wherever it runs: in the
    // stage as well as past structclauses (review round 1)
    let fx = Fixture::new("double-own-limit");
    let (vars, clauses) = grid(7, 6, true);
    let cnf = fx.path("pigeons.cnf");
    write_cnf(&cnf, vars, &clauses);
    for stock in [true, false] {
        let here = format!("seven pigeons, the pass's limit at 10 clauses ({})", place(stock));
        let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
        let on = solve(&cnf, &["--structdouble=1", "--structdoubleclauses=10", "--no-binary"], stock, with_proof(&p));
        let off = solve(&cnf, &["--no-binary"], stock, with_proof(&q));
        // (with the shipped defaults an earlier step refutes the formula
        // first, and the pass says so)
        let skipped = !stock && on.field("status") == "skipped" && on.field("where") == "refuted-before";
        assert!(skipped || (on.field("status"), on.field("structdoubleclauses")) == ("overflow".to_string(), "10".to_string()), "{}: {:?}", here, on.line());
        assert_eq!(on.lines(), 1, "{}: one line of the pass", here);
        assert_same_search(&on, &off, 0, &here);
        assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof", here);
        assert_eq!(gate(&cnf, &p), "ok", "{}: the gate", here);
    }
}

#[test]
fn a_decline_leaves_the_control_split_its_formula() {
    // The control split (src/control.rs) asks sub-solvers about the cases of
    // a few variables and wants the formula as parsed for them. With the
    // stage off the parse keeps a copy for it. With the stage on for this
    // pass alone, the buffer has to become that copy wherever the pass hands
    // nothing: with no proof, with a proof file, with the proof on stdout
    // (where the pass is off; there a decline once left the split with no
    // formula, and "unsatisfiable" became "unknown": review round 1), and
    // past the stage's clause limit.
    let fx = Fixture::new("double-decline-split");
    let split = ["--ctlsplit=1", "--ctlsplitbits=3", "--ctlsplitratio=100000", "--conflicts=0"];
    // seven pigeons with "not both" in the holes only: nothing is read; and
    // the 6 x 6 permutation matrices (every row and every column exactly
    // one): one component whose indicators are all fixed at the root, the
    // identity holds, and nothing is handed over
    let php = fx.path("php6.cnf");
    common::php(6, &php);
    let (pv, mut perm) = grid(6, 6, true);
    for j in 0..6 {
        perm.push((0..6).map(|i| (i * 6 + j + 1) as i32).collect());
    }
    let permf = fx.path("perm.cnf");
    write_cnf(&permf, pv, &perm);
    let control = |o: &Outcome| o.stdout.lines().filter(|l| l.starts_with("c control ")).map(str::to_string).collect::<Vec<_>>();
    // the split's lines without `pre=`, the work clock when the split began
    let but_pre = |o: &Outcome| control(o).iter().map(|l| l.split(' ').filter(|f| !f.starts_with("pre=")).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>();
    let pre = |o: &Outcome| -> u64 { control(o).iter().flat_map(|l| l.split(' ')).find_map(|f| f.strip_prefix("pre=")).expect("a pre field").parse().unwrap() };
    let split_ran = |o: &Outcome| control(o).iter().any(|l| l.starts_with("c control ctlsplit=1 status=") && !l.contains("status=no-formula") && !l.contains(" cases=0 "));
    let cases: [(&Path, &str, i32, Option<&Vec<Vec<i32>>>); 2] = [(&php, "none", 20, None), (&permf, "fixed", 10, Some(&perm))];
    for (cnf, status, answer, clauses) in cases {
        for past in [false, true] {
            for kind in ["no proof", "a proof file", "the proof on stdout"] {
                let here = format!("{}, {}{}", cnf.display(), kind, if past { ", past structclauses" } else { "" });
                let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
                for path in [&p, &q] {
                    let _ = fs::remove_file(path);
                }
                let run = |on: bool| {
                    let mut options: Vec<&str> = split.to_vec();
                    options.push(if on { "--structdouble=1" } else { "--structdouble=0" });
                    options.push("--no-binary");
                    if past {
                        options.push("--structclauses=10");
                    }
                    let own = if on { &p } else { &q };
                    let proof = match kind {
                        "no proof" => None,
                        "a proof file" => Some(own.to_str().unwrap()),
                        _ => Some("-"),
                    };
                    let o = solve(cnf, &options, true, Limits { proof, ctl_vars: Some("1,2,3"), ..plain() });
                    if kind == "the proof on stdout" {
                        proof_on_stdout(&o, own);
                    }
                    o
                };
                let (on, off) = (run(true), run(false));
                let extra = if kind == "the proof on stdout" {
                    assert_eq!((on.field("status"), on.field("where")), ("off".to_string(), "no-proof-file".to_string()), "{}: {:?}", here, on.line());
                    0
                } else {
                    assert_eq!((on.field("status").as_str(), on.field("outcome").as_str()), (status, "nothing"), "{}: {:?}", here, on.line());
                    on.number("ticks")
                };
                assert!(off.line().is_none(), "{}", here);
                // the split ran in the run without the pass, and does the same with it
                assert!(split_ran(&off), "{}: no split in the run without the pass:\n{}", here, off.stdout);
                assert_eq!(but_pre(&on), but_pre(&off), "{}: the split's lines", here);
                assert_eq!(pre(&on), pre(&off) + extra, "{}: the work clock when the split began", here);
                assert_same_search(&on, &off, extra, &here);
                assert_eq!(on.code, answer, "{}: the answer", here);
                match clauses {
                    Some(clauses) => assert_model(&on, pv, clauses, &here),
                    None if kind != "no proof" => {
                        // the pass wrote nothing into the proof
                        assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof", here);
                        assert_eq!(gate(cnf, &p), "ok", "{}: the gate", here);
                    }
                    None => {}
                }
            }
        }
    }
}

#[test]
fn past_the_stage_s_clause_limit_the_input_is_never_held_twice() {
    // Past structclauses the formula is in the stage's buffer for this pass
    // alone. Once the pass is done, nothing of the stage reads the buffer
    // any more: it goes to the solver piece by piece (`release`), so that
    // the buffer and the solver's own copy of the formula are never both
    // whole in memory. Held whole while the solver was loaded, a run that
    // lived under a limit without the pass died with it, after the pass had
    // stepped aside for lack of memory (review round 1: 2,000 variables,
    // 180,000 clauses of 20 literals, 44 MiB).
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("double-held-twice");
    let mut rng = Rng(2026_12_25);
    let vars = 2000usize;
    let clauses: Vec<Vec<i32>> = (0..180_000)
        .map(|_| {
            let mut c: Vec<i32> = Vec::with_capacity(20);
            while c.len() < 20 {
                let v = 1 + rng.below(vars) as i32;
                if !c.iter().any(|&l| l.abs() == v) {
                    c.push(if rng.below(2) == 0 { v } else { -v });
                }
            }
            c
        })
        .collect();
    let cnf = fx.path("long.cnf");
    write_cnf(&cnf, vars as i32, &clauses);
    let limits = |mb: u64| Limits { address_space: Some(mb << 20), ..Limits::default() };
    let lives = |mb: u64| ended(&solve(&cnf, &["--conflicts=2000"], true, limits(mb)));
    let (mut low, mut high) = (4u64, 2048u64);
    assert!(!lives(low) && lives(high), "the two ends of the search");
    while high - low > 1 {
        let mid = (low + high) / 2;
        if lives(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    let least = high;
    for past in [false, true] {
        let on: &[&str] = if past { &["--structdouble=1", "--conflicts=2000", "--structclauses=10"] } else { &["--structdouble=1", "--conflicts=2000"] };
        let here0 = if past { "past structclauses" } else { "in the stage" };
        let mut statuses: BTreeMap<String, usize> = BTreeMap::new();
        for mb in least.saturating_sub(4)..least + 24 {
            let o = solve(&cnf, on, true, limits(mb));
            let here = format!("{}, a real limit of {} MB (the run without the pass needs {})", here0, mb, least);
            if !ended(&o) {
                // right at the least limit the stage's buffer can be the
                // straw: allowed when the allocator failed while no step of
                // ours ran, within an eighth and a megabyte above the least
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                let band = (least << 20) + (least << 20) / 8 + (1 << 20);
                assert!(o.code == -1 && step == "none" && (mb << 20) < band, "{}: exit code {}, the allocator's step {}; the pass's line {:?}; stderr:\n{}", here, o.code, step, o.line(), o.stderr);
                *statuses.entry("died".to_string()).or_default() += 1;
                continue;
            }
            if o.code == 10 {
                assert_model(&o, vars as i32, &clauses, &here);
            }
            *statuses.entry(o.field("status")).or_default() += 1;
        }
        let o = solve(&cnf, on, true, limits(least + 256));
        assert_eq!((o.field("status"), o.code), ("none".to_string(), 10), "{}, with 256 MB to spare: {:?}", here0, o.line());
        eprintln!("{}: the run without the pass needs {} MB; outcomes {:?}", here0, least, statuses);
    }
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // the room for the empty clause and its kept line is asked before the
    // clauses are handed over: under real limits a run answers, the proof
    // through the gate, or dies while no step runs (tests/common/emptyroom.rs)
    let fx = Fixture::new("double-room-empty");
    let (vars, clauses) = grid(7, 6, true);
    let cnf = fx.path("grid.cnf");
    write_cnf(&cnf, vars, &clauses);
    common::emptyroom::sweep(&fx, "double counting", &cnf, &["--structdouble=1"], &["c structdouble ", "outcome=refuted"]);
}
