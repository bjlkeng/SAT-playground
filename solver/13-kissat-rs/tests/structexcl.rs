//! The matching with "not both" clauses implied by unit propagation (bead
//! SAT-playground-d96.47; src/structexcl.rs, src/structmatch.rs `excl_work`;
//! `--structexcl`, on by default since 2026-12-23): every literal of the matching pass's rows
//! is probed by unit propagation, the rows' literals that come out false give
//! implied pairs, the columns are made from the file's pairs and the implied
//! ones, and one matching of rows to columns is tested before the search.
//! When it is short the formula is refuted, with every implied pair a `rup`
//! line of the stage's VeriPB file.
//!
//! The toys are pigeons and holes whose "at most one pigeon in this hole" is
//! written with auxiliary variables (a sequential counter, a split with one
//! variable), which the matching pass alone does not see.
//!
//! What must hold: a toy with a pigeon too many is refuted with a proof the
//! gate accepts, as written and in renamed copies; a toy that fits is left to
//! the search, and the search is then the one without the step, step for step
//! (the work clock higher by the step's own work and by nothing else); the
//! work limit cuts the step at any point without harm; short of memory the
//! step steps aside; a proof that cannot be written is no refutation.
//!
//! The step's third cover (`--structexclclique`, bead SAT-playground-d96.134.4;
//! on by default since 2026-12-30, bead d96.134.6) has tests of its own at the end: it refutes
//! toys the other two covers do not, with a checked proof; where it finds
//! nothing, or is cut at its own limit, the step and the search are the
//! ones without it, with its work on top; and short of memory it steps aside.

mod common;

use common::{solver_bin, Fixture};
use std::collections::BTreeMap;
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

/// "At most one of `lits`": 0 every pair, 1 a sequential counter, 2 split in
/// two halves joined by one auxiliary variable (taken from `next`).
fn at_most_one(lits: &[i64], how: u8, next: &mut i64, out: &mut Vec<Vec<i64>>) {
    let pairwise = |lits: &[i64], out: &mut Vec<Vec<i64>>| {
        for a in 0..lits.len() {
            for b in a + 1..lits.len() {
                out.push(vec![-lits[a], -lits[b]]);
            }
        }
    };
    let n = lits.len();
    match how {
        0 => pairwise(lits, out),
        1 => {
            let s: Vec<i64> = (0..n as i64 - 1).map(|k| *next + k).collect();
            *next += n as i64 - 1;
            out.push(vec![-lits[0], s[0]]);
            for i in 1..n - 1 {
                out.push(vec![-lits[i], s[i]]);
                out.push(vec![-s[i - 1], s[i]]);
                out.push(vec![-lits[i], -s[i - 1]]);
            }
            out.push(vec![-lits[n - 1], -s[n - 2]]);
        }
        _ => {
            let t = *next;
            *next += 1;
            let k = n / 2;
            let mut left: Vec<i64> = lits[..k].to_vec();
            left.push(t);
            let mut right: Vec<i64> = vec![-t];
            right.extend_from_slice(&lits[k..]);
            pairwise(&left, out);
            pairwise(&right, out);
        }
    }
}

/// Pigeons and holes: a row for every pigeon (first in the file) and every
/// hole's "at most one" written as `how[h]` says. Returns the variables and
/// the clauses.
fn holes(pigeons: usize, how: &[u8]) -> (usize, Vec<Vec<i64>>) {
    let holes = how.len();
    let x = |p: usize, h: usize| (1 + p * holes + h) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons).map(|p| (0..holes).map(|h| x(p, h)).collect()).collect();
    let mut next = (pigeons * holes) as i64 + 1;
    for (h, &w) in how.iter().enumerate() {
        let lits: Vec<i64> = (0..pigeons).map(|p| x(p, h)).collect();
        at_most_one(&lits, w, &mut next, &mut clauses);
    }
    (next as usize - 1, clauses)
}

/// Every hole's "at most one" in turn as a counter, a split and pairwise.
fn mixed(pigeons: usize, holes_n: usize) -> (usize, Vec<Vec<i64>>) {
    let how: Vec<u8> = (0..holes_n).map(|h| [1u8, 2, 0][h % 3]).collect();
    holes(pigeons, &how)
}

/// The same formula in another dress: variables renamed, about a third of
/// them flipped, clauses and the literals inside them in another order.
fn shuffled(vars: usize, clauses: &[Vec<i64>], seed: u64) -> Vec<Vec<i64>> {
    let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(0x1234_5678_9abc_def1);
    let mut next = move |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % below
    };
    let mut perm: Vec<i64> = (1..=vars as i64).collect();
    for i in (1..vars).rev() {
        perm.swap(i, next(i + 1));
    }
    let sign: Vec<i64> = (0..vars).map(|_| if next(3) == 0 { -1 } else { 1 }).collect();
    let mut out: Vec<Vec<i64>> = clauses
        .iter()
        .map(|c| {
            let mut d: Vec<i64> = c.iter().map(|&l| perm[l.unsigned_abs() as usize - 1] * sign[l.unsigned_abs() as usize - 1] * l.signum()).collect();
            for i in (1..d.len()).rev() {
                d.swap(i, next(i + 1));
            }
            d
        })
        .collect();
    for i in (1..out.len()).rev() {
        out.swap(i, next(i + 1));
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
    /// The fields of the step's `c structexcl` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structexcl "))?;
        Some(l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
    }
    fn field(&self, name: &str) -> String {
        self.line().and_then(|m| m.get(name).cloned()).unwrap_or_default()
    }
    fn number(&self, name: &str) -> u64 {
        self.field(name).parse().unwrap_or_else(|_| panic!("no number {} in {:?}", name, self.line()))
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
}

/// What a run is given beside its options.
#[derive(Default, Clone, Copy)]
struct Limits<'a> {
    /// A real address-space limit, in bytes.
    address_space: Option<u64>,
    /// The largest file the run may write, in bytes (a write past it fails).
    file_size: Option<u64>,
    /// SAT_LIMIT_TICKS.
    ticks: Option<u64>,
    /// The proof argument ("-": the proof goes to stdout).
    proof: Option<&'a str>,
}

/// Run the solver with a model printed. `stock`: the structure passes and
/// engines of the shipped defaults off (the step alone in the stage);
/// otherwise the shipped defaults.
///
/// The step is off unless `options` turn it on, in both kinds of run: the
/// stock list names `--structexcl=0`, and a run with the shipped defaults is
/// given it here (the step is on by default since 2026-12-23, and these
/// tests compare a run with the step to the same run without it). The same
/// for its third cover (`--structexclclique=0`, on by default since
/// 2026-12-30): `--structexcl=1` is the step without it, and `THIRD` turns
/// it on. The later option wins. `the_step_is_on_by_default` and
/// `the_third_cover_is_on_by_default` run the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.args(["--structexcl=0", "--structexclclique=0"]);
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
    let (address_space, file_size) = (limits.address_space, limits.file_size);
    if address_space.is_some() || file_size.is_some() {
        unsafe {
            cmd.pre_exec(move || {
                if let Some(bytes) = address_space {
                    let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                    if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
                if let Some(bytes) = file_size {
                    libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                    let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                    if libc::setrlimit(libc::RLIMIT_FSIZE, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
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
    assert_eq!(o.code, 10, "{}: exit code; stdout:\n{}\nstderr:\n{}", what, o.stdout.lines().filter(|l| l.starts_with("c struct") || l.starts_with("s ")).collect::<Vec<_>>().join("\n"), o.stderr);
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

/// The search is the same in both runs: the answer, the model and every
/// field of the work-clock line are equal, but `ticks` and `work` are higher
/// in `on` by `extra`, exactly.
fn assert_same_search(on: &Outcome, off: &Outcome, extra: u64, what: &str) {
    assert_eq!(on.answer(), off.answer(), "{}: the answer", what);
    assert_eq!(on.code, off.code, "{}: the exit code", what);
    assert_eq!(on.model(), off.model(), "{}: the model", what);
    let (a, b) = (on.workclock(), off.workclock());
    for (k, v) in &b {
        let add = if k == "ticks" || k == "work" { extra } else { 0 };
        assert_eq!(a.get(k).copied(), Some(v + add), "{}: work-clock field {} (the step's own work is {})", what, k, extra);
    }
    assert_eq!(a.len(), b.len(), "{}: the work-clock lines have other fields", what);
}

/// The run refuted the formula by the step: the line, the answer with no
/// search, and the proof through the gate.
fn assert_refuted(o: &Outcome, cnf: &Path, proof: &Path, what: &str) {
    assert_eq!(o.field("status"), "refuted", "{}: {:?}\n{}", what, o.line(), o.stderr);
    assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}", what);
    let wc = o.workclock();
    assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: the search ran", what);
    let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap_or_else(|e| panic!("{}: the stage's proof: {}", what, e));
    assert!(pbp.ends_with("rup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"), "{}: the proof's end:\n{}", what, &pbp[pbp.len().saturating_sub(300)..]);
    assert_eq!(gate(cnf, proof), "ok", "{}: the gate", what);
}

#[test]
fn hidden_columns_are_refuted_with_a_checked_proof_and_a_fit_is_left_alone() {
    let fx = Fixture::new("excl-toys");
    // (the toy, and with no model the rows and columns of the witness)
    let mut cases: Vec<(String, (usize, Vec<Vec<i64>>), Option<(u64, u64)>)> = Vec::new();
    for holes_n in [3usize, 5, 8] {
        cases.push((format!("{} pigeons, {} holes", holes_n + 1, holes_n), mixed(holes_n + 1, holes_n), Some((holes_n as u64 + 1, holes_n as u64))));
        cases.push((format!("{} pigeons, {} holes", holes_n, holes_n), mixed(holes_n, holes_n), None));
    }
    cases.push(("five pigeons, four counters".to_string(), holes(5, &[1, 1, 1, 1]), Some((5, 4))));
    cases.push(("five pigeons, four splits".to_string(), holes(5, &[2, 2, 2, 2]), Some((5, 4))));
    // a failed literal: pigeon 0 may also take z, which implies t and not t
    let (vars, mut clauses) = mixed(5, 4);
    let (z, t) = (vars as i64 + 1, vars as i64 + 2);
    clauses[0].push(z);
    clauses.push(vec![-z, t]);
    clauses.push(vec![-z, -t]);
    cases.push(("a failed literal".to_string(), (vars + 2, clauses), Some((5, 4))));
    for (n, (what, (vars, clauses), witness)) in cases.iter().enumerate() {
        let cnf = fx.path(&format!("toy{}.cnf", n));
        write_cnf(&cnf, *vars, clauses);
        let proof = fx.path(&format!("toy{}.drat", n));
        let o = solve(&cnf, &["--structexcl=1"], true, with_proof(&proof));
        assert_eq!(o.number("vars") as usize, *vars, "{}", what);
        match witness {
            Some((rows, columns)) => {
                assert_refuted(&o, &cnf, &proof, what);
                assert_eq!((o.number("witness_rows"), o.number("witness_columns")), (*rows, *columns), "{}", what);
                let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
                // its heading and the three lines of its end are the stage's
                assert_eq!(pbp.lines().count() as u64, o.number("proof_lines") + 4, "{}: the lines in the file", what);
                assert_eq!(pbp.lines().filter(|l| l.starts_with("rup 1 ")).count() as u64, o.number("witness_implied") + o.number("witness_failed"), "{}", what);
                assert_eq!(o.number("work"), o.workclock()["work"], "{}: the step's work is the run's", what);
            }
            None => {
                assert_eq!(o.field("status"), "none", "{}: {:?}", what, o.line());
                assert_model(&o, clauses, what);
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: the step derived something", what);
            }
        }
        // with the shipped defaults around it: the same answer, and whatever
        // refuted it is accepted by the gate
        let proof = fx.path(&format!("toy{}.shipped.drat", n));
        let o = solve(&cnf, &["--structexcl=1"], false, with_proof(&proof));
        assert!(o.line().is_some(), "{}: no line with the shipped defaults", what);
        if witness.is_some() {
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, the shipped defaults", what);
            assert_eq!(gate(&cnf, &proof), "ok", "{}, the shipped defaults: {:?}", what, o.line());
        } else {
            assert_eq!(o.field("status"), "none", "{}, the shipped defaults: {:?}", what, o.line());
            assert_model(&o, clauses, what);
        }
        // off: no line, with the stock list and with the shipped defaults
        for stock in [true, false] {
            let off = solve(&cnf, &[], stock, Limits::default());
            assert!(off.line().is_none(), "{}: a line with the option off", what);
        }
    }
}

/// Run the binary with nothing but `options`, the formula and a proof file.
fn shipped(cnf: &Path, proof: &Path, options: &[&str]) -> Outcome {
    let mut cmd = Command::new(solver_bin());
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
    // the step runs: pigeons in holes whose "at most one" constraints are
    // written with auxiliary variables are refuted by it, with the answer,
    // the step's line, the work and the proof files of a run that is given
    // --structexcl=1, and the gate accepts the proof; where the pigeons fit
    // the step has its line, and the search is the one of a run with
    // --structexcl=0, the work higher by the step's own. With the 0 there is
    // no line.
    let fx = Fixture::new("excl-default");
    let told = |o: &Outcome| -> Vec<String> {
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structexcl ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    for (pigeons, holes_n) in [(6usize, 5usize), (9, 8), (8, 8)] {
        let what = format!("{} pigeons, {} holes, no option", pigeons, holes_n);
        let (vars, clauses) = mixed(pigeons, holes_n);
        let cnf = fx.path(&format!("p{}h{}.cnf", pigeons, holes_n));
        write_cnf(&cnf, vars, &clauses);
        let (plain, given, off) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("off.drat"));
        let a = shipped(&cnf, &plain, &[]);
        let b = shipped(&cnf, &given, &["--structexcl=1"]);
        let c = shipped(&cnf, &off, &["--structexcl=0"]);
        assert!(a.line().is_some(), "{}: no line of the step", what);
        assert!(c.line().is_none(), "{}: a line with --structexcl=0", what);
        assert_eq!(told(&a), told(&b), "{}", what);
        if pigeons > holes_n {
            for tail in ["", ".pbp", ".derived.cnf"] {
                let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).unwrap_or_else(|e| panic!("{}: proof file {:?}: {}", what, tail, e));
                assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
            }
            assert_refuted(&a, &cnf, &plain, &what);
            assert_eq!(c.answer(), "UNSATISFIABLE", "{}: the run with the step off", what);
        } else {
            assert_eq!(a.field("status"), "none", "{}: {:?}", what, a.line());
            assert_model(&a, &clauses, &what);
            assert_same_search(&a, &c, a.number("work"), &what);
        }
    }
}

#[test]
fn renamed_copies_come_out_the_same() {
    let fx = Fixture::new("excl-renamed");
    for (name, (vars, clauses), witness) in [("mixed", mixed(8, 7), (8, 7)), ("counters", holes(6, &[1, 1, 1, 1, 1]), (6, 5))] {
        for seed in 0..5u64 {
            let what = format!("{}, copy {}", name, seed);
            let dressed = shuffled(vars, &clauses, seed);
            let cnf = fx.path(&format!("{}{}.cnf", name, seed));
            write_cnf(&cnf, vars, &dressed);
            let proof = fx.path(&format!("{}{}.drat", name, seed));
            let o = solve(&cnf, &["--structexcl=1"], true, with_proof(&proof));
            assert_refuted(&o, &cnf, &proof, &what);
            assert_eq!((o.number("witness_rows"), o.number("witness_columns")), witness, "{}", what);
        }
    }
}

#[test]
fn a_tampered_proof_fails_the_gate() {
    // the gate is the judge of these tests: it has to turn down the step's
    // proof for a formula that is not the one it was written for (a clause of
    // hole 2's counter taken out: that formula has a model)
    let fx = Fixture::new("excl-tampered");
    let (vars, clauses) = holes(4, &[0, 1, 2]);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let o = solve(&cnf, &["--structexcl=1"], true, with_proof(&proof));
    assert_refuted(&o, &cnf, &proof, "four pigeons, three holes");
    // the counter's last clause: not pigeon 3 in hole 1, or not "one of
    // pigeons 0 to 2 is in hole 1" (x(3, 1) is 11, the counter's last
    // variable 15)
    let k = clauses.iter().position(|c| c == &vec![-11, -15]).expect("the counter's last clause");
    let mut other = clauses.clone();
    other[k] = vec![1, -1];
    let cnf2 = fx.path("other.cnf");
    write_cnf(&cnf2, vars, &other);
    let o = solve(&cnf2, &[], true, Limits::default());
    assert_eq!(o.answer(), "SATISFIABLE", "the formula without that clause has a model");
    assert_ne!(gate(&cnf2, &proof), "ok", "the gate took a proof for another formula");
}

#[test]
fn a_decline_is_the_same_search() {
    let fx = Fixture::new("excl-declined");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    for n in [4usize, 7, 10] {
        let (vars, clauses) = mixed(n, n);
        cases.push((format!("{} pigeons, {} holes", n, n), vars, clauses));
    }
    // nine pigeons, ten holes, and a second copy in other variables: the
    // search needs conflicts for it
    let (vars, clauses) = mixed(9, 10);
    let mut two = clauses.clone();
    two.extend(clauses.iter().map(|c| c.iter().map(|&l| l + l.signum() * vars as i64).collect::<Vec<i64>>()));
    cases.push(("two copies of nine pigeons in ten holes".to_string(), 2 * vars, two));
    for (what, vars, clauses) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} ({}, {})", what, if stock { "the step alone" } else { "the shipped defaults" }, if proof.is_some() { "with a proof file" } else { "no proof file" });
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                let on = solve(&cnf, &["--structexcl=1"], stock, limits);
                let off = solve(&cnf, &[], stock, limits);
                assert!(off.line().is_none(), "{}", here);
                assert_eq!(on.field("status"), "none", "{}: {:?}", here, on.line());
                let work = on.number("work");
                assert!(work > 0, "{}: the step's work is counted", here);
                assert_same_search(&on, &off, work, &here);
                assert_model(&on, clauses, &here);
                // cut at half its work: still the same search
                let cut = solve(&cnf, &["--structexcl=1", &format!("--structexclticks={}", work / 2000)], stock, limits);
                if work >= 2000 {
                    assert_eq!(cut.field("status"), "limit", "{}: {:?}", here, cut.line());
                }
                assert_same_search(&cut, &off, cut.number("work"), &format!("{}, cut", here));
            }
        }
    }
    // other kinds of formula: nothing found, the search untouched
    let random = fx.path("random.cnf");
    common::random_3sat(200, 4.2, 11, &random);
    for stock in [true, false] {
        let on = solve(&random, &["--structexcl=1"], stock, Limits::default());
        let off = solve(&random, &[], stock, Limits::default());
        let here = format!("random 3-SAT (stock {})", stock);
        assert!(matches!(on.field("status").as_str(), "none"), "{}: {:?}", here, on.line());
        assert_same_search(&on, &off, on.number("work"), &here);
    }
}

#[test]
fn where_the_stage_does_not_run_the_step_says_so_and_stays_out() {
    let fx = Fixture::new("excl-off");
    let (vars, clauses) = mixed(5, 4);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let with = with_proof(&proof);
    let stdout = Limits { proof: Some("-"), ..Limits::default() };
    let cases: [(&[&str], Limits, &str); 4] = [
        // the proof on stdout: the stage has no file for its own proof
        (&[], stdout, "status=off where=no-proof-file"),
        // more clauses than the stage takes
        (&["--structclauses=10"], with, "status=overflow structclauses=10"),
        // told of a memory limit far below what the process holds
        (&["--memlimit=1"], with, "status=no-room where=stage"),
        (&["--structclauses=10"], Limits::default(), "status=overflow structclauses=10"),
    ];
    for (extra, limits, line) in cases {
        for stock in [true, false] {
            let here = format!("{:?} (stock {})", extra, stock);
            let mut options: Vec<&str> = vec!["--structexcl=1"];
            options.extend_from_slice(extra);
            let on = solve(&cnf, &options, stock, limits);
            let off = solve(&cnf, extra, stock, limits);
            assert!(on.stdout.lines().any(|l| l == format!("c structexcl {}", line)), "{}: wanted {}, got {:?}", here, line, on.line());
            assert_eq!(on.answer(), off.answer(), "{}", here);
            assert_same_search(&on, &off, 0, &here);
        }
    }
    // another pass that refutes first keeps its refutation (pigeons written
    // pairwise: the matching pass of the shipped defaults refutes them)
    let (vars, clauses) = holes(5, &[0, 0, 0, 0]);
    let php = fx.path("php.cnf");
    write_cnf(&php, vars, &clauses);
    let o = solve(&php, &["--structexcl=1"], false, with);
    assert!(o.stdout.lines().any(|l| l == "c structexcl status=skipped where=refuted-before"), "{:?}\n{}", o.line(), o.stdout);
    assert_eq!(gate(&php, &proof), "ok");
}

#[test]
fn the_work_limit_cuts_the_step_at_any_point() {
    let fx = Fixture::new("excl-sweep");
    for (name, (vars, clauses), whole, stop) in [
        ("31 pigeons in 30 holes", mixed(31, 30), "refuted", "--conflicts=2000"),
        ("30 pigeons in 30 holes", mixed(30, 30), "none", "--conflicts=1000000"),
    ] {
        let what = name.to_string();
        let cnf = fx.path("sweep.cnf");
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("sweep.drat");
        let free = solve(&cnf, &["--structexcl=1", stop], true, with_proof(&proof));
        assert_eq!(free.field("status"), whole, "{}: {:?}", what, free.line());
        let full = free.number("work");
        assert!(full >= 3000, "{}: a toy of {} ticks is too small for this sweep", what, full);
        let fields = free.line().unwrap();
        // (the step counts its work in units, eight to a tick, and its line
        // gives the ticks rounded down: its whole work is up to seven units
        // more than `full` ticks, so a limit of exactly `full` ticks may cut it)
        // every limit from none to past the step's whole work, in the
        // option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let mut whole_from: Option<u64> = None;
        for limit in 0..=top {
            let o = solve(&cnf, &["--structexcl=1", stop, &format!("--structexclticks={}", limit)], true, with_proof(&proof));
            let here = format!("{}: a limit of {}K (the step takes {})", what, limit, full);
            assert!(o.number("work") <= limit * 1000, "{}: the step ran to {}", here, o.number("work"));
            match o.field("status").as_str() {
                "limit" => {
                    assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                    assert!(limit * 1000 <= full, "{}: cut with room for all of it", here);
                    assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: something written", here);
                    if whole == "none" {
                        assert_model(&o, &clauses, &here);
                    } else {
                        assert!(matches!(o.code, 20 | 0), "{}: exit code {}", here, o.code);
                    }
                }
                status => {
                    assert_eq!(status, whole, "{}: {:?}", here, o.line());
                    assert_eq!(o.line().unwrap(), fields, "{}: every count of the whole run", here);
                    whole_from.get_or_insert(limit);
                }
            }
        }
        let first = whole_from.unwrap_or_else(|| panic!("{}: never the whole result", what));
        assert!(first * 1000 >= full && (first - 1) * 1000 <= full, "{}: whole from {}K, the work is {}", what, first, full);
        // tick by tick through the solver's own limit (SAT_LIMIT_TICKS)
        let step = (full / 23).max(1);
        let mut ticks = 0;
        while ticks <= full + step {
            let o = solve(&cnf, &["--structexcl=1", stop], true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
            let here = format!("{}: a tick limit of {} (the step takes {})", what, ticks, full);
            assert!(o.number("work") <= ticks, "{}: the step ran to {}", here, o.number("work"));
            // (at exactly `full` ticks either: the units below a tick)
            if ticks > full || (ticks == full && o.field("status") != "limit") {
                assert_eq!(o.line().unwrap(), fields, "{}", here);
            } else {
                assert_eq!(o.field("status"), "limit", "{}: {:?}", here, o.line());
                assert!(o.code != 20 || whole == "refuted", "{}: a refutation of a formula with a model", here);
                if o.code == 10 {
                    assert_model(&o, &clauses, &here);
                }
            }
            ticks += step;
        }
    }
}

#[test]
fn with_no_proof_file_the_step_refutes_by_its_own_check() {
    let fx = Fixture::new("excl-no-proof");
    for (vars, clauses) in [mixed(8, 7), holes(6, &[1, 1, 2, 2, 1])] {
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let o = solve(&cnf, &["--structexcl=1"], true, Limits::default());
        assert_eq!((o.field("status"), o.field("proof_lines")), ("refuted".to_string(), "0".to_string()), "{:?}", o.line());
        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20));
        // the same counts as with a proof file, and the same work
        let proof = fx.path("toy.drat");
        let p = solve(&cnf, &["--structexcl=1"], true, with_proof(&proof));
        for name in ["pairs", "rows", "probes", "failed", "implied", "edges", "columns", "matched", "witness_rows", "witness_columns", "witness_implied", "witness_failed"] {
            assert_eq!(o.field(name), p.field(name), "{}", name);
        }
        assert_eq!(o.number("work"), p.number("work"));
    }
}

#[test]
fn a_proof_that_cannot_be_written_is_no_refutation() {
    // the run may write 2,000 bytes to a file and no more; the step's lines
    // for 21 pigeons in 20 holes are far more
    let fx = Fixture::new("excl-full");
    let (vars, clauses) = mixed(21, 20);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let whole = solve(&cnf, &["--structexcl=1", "--conflicts=0", "--preprocess=0"], true, with_proof(&proof));
    assert_eq!(whole.field("status"), "refuted", "the test needs the refutation: {:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 4000);
    let limits = Limits { file_size: Some(2000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &["--structexcl=1", "--conflicts=0", "--preprocess=0"], true, limits);
    assert_eq!((o.field("status"), o.field("where")), ("proof-failed".to_string(), "proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    assert_ne!(o.answer(), "UNSATISFIABLE", "an answer without its proof:\n{}", o.stdout);
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
}

#[test]
fn the_same_run_gives_the_same_line_every_time() {
    let fx = Fixture::new("excl-again");
    let (vars, clauses) = mixed(12, 11);
    let dressed = shuffled(vars, &clauses, 3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &dressed);
    let first = solve(&cnf, &["--structexcl=1"], true, Limits::default());
    assert_eq!(first.field("status"), "refuted", "{:?}", first.line());
    for _ in 0..3 {
        let again = solve(&cnf, &["--structexcl=1"], true, Limits::default());
        assert_eq!(again.line(), first.line());
        assert_eq!(again.workclock(), first.workclock());
    }
}

// ---------------------------------------------------------------------------
// The third cover (option structexclclique, bead SAT-playground-d96.134.4;
// on by default since 2026-12-30, the owner's call, bead d96.134.6): when the first cover's matching leaves no row
// out, a clique is grown from every row literal, its partners taken in the
// order of how many partners they share with it, and the cliques make the
// columns, the largest first, before the second cover and in a room of its
// own. The toys: pigeons whose "at most one pigeon in this hole" is written
// with code bits (pigeon p in hole h sets the hole's bits to p's number), so
// that only unit propagation sees that two pigeons exclude each other in a
// hole, and "not both" clauses across the holes that lead the first two
// covers to make columns across the holes.
// ---------------------------------------------------------------------------

/// `pigeons` pigeons in `holes_n` holes, each hole's "at most one" through
/// code bits, and "not both" for the pairs of `cross`, (pigeon, hole, pigeon,
/// hole). The variable of pigeon p in hole h is 1 + h * pigeons + p (as in
/// src/structmatch.rs `coded`). Returns the variables and the clauses.
fn coded(pigeons: usize, holes_n: usize, cross: &[(usize, usize, usize, usize)]) -> (usize, Vec<Vec<i64>>) {
    let x = |p: usize, h: usize| (1 + h * pigeons + p) as i64;
    let bits = (usize::BITS - (pigeons - 1).max(1).leading_zeros()) as usize;
    let bit = |h: usize, j: usize| (1 + pigeons * holes_n + h * bits + j) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons).map(|p| (0..holes_n).map(|h| x(p, h)).collect()).collect();
    for h in 0..holes_n {
        for p in 0..pigeons {
            for j in 0..bits {
                clauses.push(vec![-x(p, h), if (p >> j) & 1 == 1 { bit(h, j) } else { -bit(h, j) }]);
            }
        }
    }
    for &(p, h, q, g) in cross {
        clauses.push(vec![-x(p, h), -x(q, g)]);
    }
    (pigeons * holes_n + holes_n * bits, clauses)
}

/// The toy of the solver README: four pigeons, three holes (A, B, C), and
/// "not both" for 1B-2A, 1B-3C, 2A-3C and 3C-4B.
const TRAP: [(usize, usize, usize, usize); 4] = [(0, 1, 1, 0), (0, 1, 2, 2), (1, 0, 2, 2), (2, 2, 3, 1)];

/// Six pigeons, five holes, and pairs across them on which the first two
/// covers make columns across the holes too.
const LARGER: [(usize, usize, usize, usize); 9] = [(1, 3, 3, 1), (1, 3, 4, 1), (4, 0, 2, 1), (2, 1, 1, 3), (4, 4, 2, 1), (1, 2, 0, 3), (5, 1, 0, 4), (4, 4, 1, 3), (1, 3, 5, 1)];

/// The step with its third cover.
const THIRD: [&str; 2] = ["--structexcl=1", "--structexclclique=1"];

/// The third cover's fields in the step's line.
const THIRD_FIELDS: [&str; 5] = ["columns3", "largest_column3", "matched3", "end3", "work3"];

/// The step's line less the third cover's fields and the step's work.
fn without_third(o: &Outcome) -> BTreeMap<String, String> {
    let mut m = o.line().unwrap_or_else(|| panic!("no line of the step:\n{}", o.stdout));
    for k in THIRD_FIELDS.iter().chain(["work"].iter()) {
        m.remove(*k);
    }
    m
}

/// The run `on` is the run `off` with the third cover's work on top: its
/// line is `off`'s but for the third cover's fields and the work, the work
/// higher by the third cover's ticks (or one more, the units below a tick
/// added up), and the search the same.
fn assert_third_on_top(on: &Outcome, off: &Outcome, what: &str) {
    assert_eq!(without_third(on), without_third(off), "{}", what);
    let (work3, extra) = (on.number("work3"), on.number("work") - off.number("work"));
    assert!(extra == work3 || extra == work3 + 1, "{}: the step's work {} against {}, the third cover's {}", what, on.number("work"), off.number("work"), work3);
    assert_same_search(on, off, extra, what);
}

#[test]
fn the_third_cover_refutes_the_holes_the_other_two_cut_across() {
    let fx = Fixture::new("excl3-toys");
    for (name, pigeons, holes_n, cross) in [("the toy", 4usize, 3usize, &TRAP[..]), ("six pigeons, five holes", 6, 5, &LARGER[..])] {
        let (vars, clauses) = coded(pigeons, holes_n, cross);
        let cnf = fx.path(&format!("p{}.cnf", pigeons));
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path(&format!("p{}.drat", pigeons));
        // without the third cover the step finds nothing (the search refutes
        // the toy)
        let off = solve(&cnf, &["--structexcl=1"], true, with_proof(&proof));
        assert_eq!((off.field("status").as_str(), off.answer()), ("none", "UNSATISFIABLE"), "{}: {:?}", name, off.line());
        assert!(off.line().unwrap().contains_key("matched2"), "{}: {:?}", name, off.line());
        // (with no option at all: the_third_cover_is_on_by_default)
        // with it: refuted with no search, a hole a column, and the proof
        // through the gate
        let on = solve(&cnf, &THIRD, true, with_proof(&proof));
        assert_refuted(&on, &cnf, &proof, name);
        assert_eq!((on.number("witness_rows"), on.number("witness_columns")), (pigeons as u64, holes_n as u64), "{}", name);
        assert_eq!((on.number("columns3"), on.number("largest_column3"), on.number("matched3")), (holes_n as u64, pigeons as u64, holes_n as u64), "{}: {:?}", name, on.line());
        let fields = on.line().unwrap();
        assert!(!fields.contains_key("columns2") && !fields.contains_key("end3"), "{}: {:?}", name, fields);
        // up to the first matching it is the step without it
        for k in ["vars", "clauses", "pairs", "rows", "row_literals", "probes", "failed", "implied", "edges", "new_edges", "columns", "largest_column", "matched"] {
            assert_eq!(on.field(k), off.field(k), "{}: {}", name, k);
        }
        let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
        assert_eq!(pbp.lines().count() as u64, on.number("proof_lines") + 4, "{}: the lines in the file", name);
        assert_eq!(on.number("work"), on.workclock()["work"], "{}: the step's work is the run's", name);
        // renamed copies: the same refutation
        for seed in 0..4u64 {
            let what = format!("{}, copy {}", name, seed);
            let dressed = fx.path(&format!("p{}-{}.cnf", pigeons, seed));
            write_cnf(&dressed, vars, &shuffled(vars, &clauses, seed));
            let o = solve(&dressed, &THIRD, true, with_proof(&proof));
            assert_refuted(&o, &dressed, &proof, &what);
            assert_eq!((o.number("witness_rows"), o.number("witness_columns"), o.number("columns3")), (pigeons as u64, holes_n as u64, holes_n as u64), "{}", what);
        }
        // with the shipped defaults around it: the step refutes it
        let o = solve(&cnf, &THIRD, false, with_proof(&proof));
        assert_eq!((o.field("status").as_str(), o.answer(), o.code), ("refuted", "UNSATISFIABLE", 20), "{}, the shipped defaults: {:?}", name, o.line());
        assert_eq!(gate(&cnf, &proof), "ok", "{}, the shipped defaults", name);
    }
}

#[test]
fn the_third_cover_is_on_by_default() {
    // (since 2026-12-30, the owner's call after the run on the clock; bead
    // SAT-playground-d96.134.6)  With no option at all the third cover runs.
    // The toys whose holes the first two covers cut across are refuted by
    // it, with the answer, the step's line, the work and the proof files of
    // a run given --structexclclique=1, and the gate accepts the proof; with
    // --structexclclique=0 the step's line has no field of the third cover,
    // and the toy is left to what comes after the step. Where the pigeons
    // fit, the third cover runs and finds nothing, and the search is the one
    // of a run with --structexclclique=0, the work higher by the third
    // cover's own.
    let fx = Fixture::new("excl3-default");
    let told = |o: &Outcome| -> Vec<String> {
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structexcl ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    for (name, pigeons, holes_n, cross) in [("the toy", 4usize, 3usize, &TRAP[..]), ("six pigeons, five holes", 6, 5, &LARGER[..]), ("four pigeons, four holes", 4, 4, &TRAP[..])] {
        let what = format!("{}, no option", name);
        let (vars, clauses) = coded(pigeons, holes_n, cross);
        let cnf = fx.path(&format!("p{}h{}.cnf", pigeons, holes_n));
        write_cnf(&cnf, vars, &clauses);
        let (plain, given, off) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("off.drat"));
        let a = shipped(&cnf, &plain, &[]);
        let b = shipped(&cnf, &given, &["--structexclclique=1"]);
        let c = shipped(&cnf, &off, &["--structexclclique=0"]);
        assert_eq!(told(&a), told(&b), "{}", what);
        assert!(a.line().is_some_and(|l| l.contains_key("columns3")), "{}: {:?}", what, a.line());
        let line = c.line().unwrap_or_else(|| panic!("{}: no line of the step with --structexclclique=0", what));
        assert!(THIRD_FIELDS.iter().all(|k| !line.contains_key(*k)), "{}: {:?}", what, line);
        if pigeons > holes_n {
            for tail in ["", ".pbp", ".derived.cnf"] {
                let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).unwrap_or_else(|e| panic!("{}: proof file {:?}: {}", what, tail, e));
                assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
            }
            assert_refuted(&a, &cnf, &plain, &what);
            assert_eq!(a.number("columns3"), holes_n as u64, "{}: {:?}", what, a.line());
            assert_eq!((c.field("status").as_str(), c.answer()), ("none", "UNSATISFIABLE"), "{}: the third cover off: {:?}", what, c.line());
        } else {
            assert_eq!(a.field("status"), "none", "{}: {:?}", what, a.line());
            assert_model(&a, &clauses, &what);
            assert_third_on_top(&a, &c, &what);
        }
    }
}

#[test]
fn where_the_third_cover_finds_nothing_the_search_is_the_same() {
    let fx = Fixture::new("excl3-nothing");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    for n in [4usize, 8] {
        let (vars, clauses) = coded(n, n, &TRAP);
        cases.push((format!("{} pigeons, {} coded holes", n, n), vars, clauses));
    }
    for n in [4usize, 7] {
        let (vars, clauses) = mixed(n, n);
        cases.push((format!("{} pigeons, {} holes", n, n), vars, clauses));
    }
    // nine pigeons, ten holes, and a second copy in other variables: the
    // search needs conflicts for it
    let (vars, clauses) = mixed(9, 10);
    let mut two = clauses.clone();
    two.extend(clauses.iter().map(|c| c.iter().map(|&l| l + l.signum() * vars as i64).collect::<Vec<i64>>()));
    cases.push(("two copies of nine pigeons in ten holes".to_string(), 2 * vars, two));
    for (what, vars, clauses) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} ({}, {})", what, if stock { "the step alone" } else { "the shipped defaults" }, if proof.is_some() { "with a proof file" } else { "no proof file" });
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                let on = solve(&cnf, &THIRD, stock, limits);
                let off = solve(&cnf, &["--structexcl=1"], stock, limits);
                assert_eq!(on.field("status"), "none", "{}: {:?}", here, on.line());
                // the third cover ran, and its matching took every row
                assert_eq!((on.field("matched3"), on.field("end3")), (on.field("rows"), String::new()), "{}: {:?}", here, on.line());
                assert_third_on_top(&on, &off, &here);
                assert_model(&on, clauses, &here);
            }
        }
    }
    // where the first cover refutes, or the step has no rows, the third
    // cover does not run: the same line, the same work and the same proof
    let mut first: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    for (pigeons, holes_n) in [(5usize, 4usize), (8, 7)] {
        let (vars, clauses) = mixed(pigeons, holes_n);
        first.push((format!("{} pigeons, {} holes", pigeons, holes_n), vars, clauses));
    }
    let (vars, clauses) = holes(6, &[1, 1, 2, 2, 1]);
    first.push(("six pigeons, five counters and splits".to_string(), vars, clauses));
    let random = fx.path("random.cnf");
    common::random_3sat(200, 4.2, 11, &random);
    for (what, vars, clauses) in &first {
        let cnf = fx.path("first.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            let here = format!("{} (stock {})", what, stock);
            let (a, b) = (fx.path("a.drat"), fx.path("b.drat"));
            let on = solve(&cnf, &THIRD, stock, with_proof(&a));
            let off = solve(&cnf, &["--structexcl=1"], stock, with_proof(&b));
            assert_eq!(on.line(), off.line(), "{}", here);
            assert_same_search(&on, &off, 0, &here);
            for tail in ["", ".pbp", ".derived.cnf"] {
                let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
                assert_eq!(file(&a), file(&b), "{}: proof file {:?}", here, tail);
            }
        }
    }
    for stock in [true, false] {
        let here = format!("random 3-SAT (stock {})", stock);
        let on = solve(&random, &THIRD, stock, Limits::default());
        let off = solve(&random, &["--structexcl=1"], stock, Limits::default());
        assert_eq!(on.line(), off.line(), "{}", here);
        assert_same_search(&on, &off, 0, &here);
    }
}

#[test]
fn the_third_covers_own_limit_cuts_it_at_any_point() {
    let fx = Fixture::new("excl3-sweep");
    // 13 pigeons in 12 coded holes: the third cover refutes it, and where it
    // is cut the second cover refutes it (with as many columns); 12 in 12:
    // nothing is found, and the search finds a model
    for (name, pigeons, holes_n) in [("13 pigeons in 12 holes", 13usize, 12usize), ("12 pigeons in 12 holes", 12, 12)] {
        let refuted = pigeons > holes_n;
        let (vars, clauses) = coded(pigeons, holes_n, &TRAP);
        let cnf = fx.path("sweep.cnf");
        write_cnf(&cnf, vars, &clauses);
        let (p_off, p_on) = (fx.path("off.drat"), fx.path("on.drat"));
        let off = solve(&cnf, &["--structexcl=1"], true, with_proof(&p_off));
        let free = solve(&cnf, &THIRD, true, with_proof(&p_on));
        let whole = free.line().unwrap();
        let full = free.number("work3");
        assert!(full >= 3000 && free.field("end3").is_empty(), "{}: {:?}", name, whole);
        let pbp = |p: &Path| fs::read(format!("{}.pbp", p.display())).ok();
        let off_pbp = pbp(&p_off);
        if refuted {
            assert_refuted(&free, &cnf, &p_on, name);
            assert_eq!((off.field("status").as_str(), free.field("columns2").as_str()), ("refuted", ""), "{}: {:?} {:?}", name, off.line(), whole);
        } else {
            assert_eq!(free.field("status"), "none", "{}: {:?}", name, whole);
            assert_third_on_top(&free, &off, name);
        }
        // every limit of the third cover from none to past its whole work, in
        // the option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let mut whole_from: Option<u64> = None;
        for limit in 0..=top {
            let o = solve(&cnf, &[THIRD[0], THIRD[1], &format!("--structexclcliqueticks={}", limit)], true, with_proof(&p_on));
            let here = format!("{}: a limit of {}K (the third cover takes {})", name, limit, full);
            assert!(o.number("work3") <= limit * 1000, "{}: the third cover ran to {}", here, o.number("work3"));
            if o.field("end3") == "limit" {
                assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                assert!(limit * 1000 <= full, "{}: cut with room for all of it", here);
                // the step without the third cover, with the cut cover's work
                assert_third_on_top(&o, &off, &here);
                if refuted {
                    assert_eq!(pbp(&p_on), off_pbp, "{}: the proof of the run without it", here);
                } else {
                    assert_model(&o, &clauses, &here);
                }
            } else {
                assert_eq!(o.line().unwrap(), whole, "{}: every count of the whole run", here);
                whole_from.get_or_insert(limit);
            }
        }
        let first = whole_from.unwrap_or_else(|| panic!("{}: never the whole result", name));
        assert!(first * 1000 >= full && (first - 1) * 1000 <= full, "{}: whole from {}K, the work is {}", name, first, full);
        // the step's own limit does not count the third cover's work: with
        // the room the step takes without it, it does all of it with it
        let room = off.number("work") / 1000 + 1;
        let o = solve(&cnf, &[THIRD[0], THIRD[1], &format!("--structexclticks={}", room)], true, with_proof(&p_on));
        assert_eq!(o.line().unwrap(), whole, "{}: a step limit of {}K", name, room);
        // and the run's own limit (SAT_LIMIT_TICKS) holds through it, tick
        // by tick
        let total = free.number("work");
        let step = (total / 23).max(1);
        let mut ticks = 0;
        while ticks <= total + step {
            let o = solve(&cnf, &THIRD, true, Limits { ticks: Some(ticks), proof: with_proof(&p_on).proof, ..Limits::default() });
            let here = format!("{}: a tick limit of {} (the step takes {})", name, ticks, total);
            assert!(o.number("work") <= ticks, "{}: the step ran to {}", here, o.number("work"));
            // (at exactly `total` ticks either: the units below a tick)
            if ticks > total || (ticks == total && o.field("status") != "limit") {
                assert_eq!(o.line().unwrap(), whole, "{}", here);
            } else {
                assert_eq!(o.field("status"), "limit", "{}: {:?}", here, o.line());
                assert!(o.code != 20 || refuted, "{}: a refutation of a formula with a model", here);
                if o.code == 10 {
                    assert_model(&o, &clauses, &here);
                }
            }
            ticks += step;
        }
    }
}

/// True when this process has no address-space limit of its own (the sweeps
/// below set one for the solver).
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
/// least the solver starts with until the step has had all the room it wants
/// three times in a row. What must hold at every limit: the run ends with a
/// right answer, or dies on an allocation while no step of ours runs and only
/// where the run without the step is at its own edge (the rule of
/// tests/room_steps.rs: within an eighth and a megabyte of what that run
/// needs); the step's line says what it says with all the room it wants, or
/// `no-room`; and `refuted` comes with no search. Both outcomes must be seen.
/// `options` turn the step on (and its third cover, where they say so).
fn sweep_limits(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], whole: &str, has_model: bool, options: &[&str]) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let right = if has_model { 10 } else { 20 };
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    for stock in [true, false] {
        let what = format!("{} ({})", name, if stock { "the step alone" } else { "the shipped defaults" });
        let free = solve(&cnf, options, stock, Limits::default());
        assert_eq!((free.field("status").as_str(), free.code), (whole, right), "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &[], stock, under(bytes)), right, &format!("{}, the step off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, options, stock, under(mb << 20));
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
            assert!(status == whole || status == "no-room" || (!stock && (status == "stopped" || status == "skipped")), "{}: {:?}", here, o.line());
            if status == "refuted" {
                let wc = o.workclock();
                assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: refuted, and the search ran", here);
            }
            let key = if status == whole { status.clone() } else { format!("{} where={}", status, o.field("where")) };
            *seen.entry(key).or_default() += 1;
            let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room") || l.contains("status=short-of-room"));
            quiet = if status == whole && !room { quiet + 1 } else { 0 };
        }
        eprintln!("{}: limits {} to {} MB, the run without the step needs {} MB; outcomes {:?}", what, start, mb - 1, floor, seen);
        let short: usize = seen.iter().filter(|(k, _)| k.starts_with("no-room")).map(|(_, n)| n).sum();
        assert!(seen.get(whole).copied().unwrap_or(0) > 0 && short > 0, "{}: both outcomes in the sweep: {:?}", what, seen);
    }
}

#[test]
fn short_of_memory_the_step_steps_aside() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("excl-room");
    // tables that come from the formula's size: the toy, and one more clause
    // over two variables numbered 300,000 higher (the step's tables by
    // literal, megabytes, for a formula of a hundred clauses)
    let (vars, mut clauses) = mixed(6, 5);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high", vars + 300_001, &clauses, "refuted", false, &["--structexcl=1"]);
    let (vars, mut clauses) = mixed(5, 5);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high-fits", vars + 300_001, &clauses, "none", true, &["--structexcl=1"]);
}

#[test]
fn short_of_memory_the_third_cover_steps_aside() {
    // the same sweep with the third cover: its tables by literal are asked
    // for as the step's are, and a "no" ends the step
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("excl3-room");
    let (vars, mut clauses) = coded(4, 3, &TRAP);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high", vars + 300_001, &clauses, "refuted", false, &THIRD);
    let (vars, mut clauses) = coded(4, 4, &TRAP);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high-fits", vars + 300_001, &clauses, "none", true, &THIRD);
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // the step's proof is the matching pass's (`prove`): the room for the
    // empty clause and its kept line is asked before the proof's first
    // line; under real limits a run answers, the proof through the gate,
    // or dies while no step runs (tests/common/emptyroom.rs)
    let fx = Fixture::new("excl-room-empty");
    let (vars, clauses) = holes(5, &[1, 1, 1, 1]);
    let cnf = fx.path("counters.cnf");
    write_cnf(&cnf, vars, &clauses);
    common::emptyroom::sweep(&fx, "implied exclusions", &cnf, &["--structexcl=1"], &["c structexcl status=refuted"]);
}
