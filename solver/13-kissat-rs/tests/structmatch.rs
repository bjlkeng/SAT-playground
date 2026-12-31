//! The matching pass (bead SAT-playground-d96.24, src/structmatch.rs,
//! `--structmatch`, off by default): every clause whose literals all have a
//! "not both" partner is a row, the rows' literals are covered by groups of
//! literals that exclude each other, and one matching of rows to groups is
//! tested before the search. When it is short, the formula is refuted with a
//! proof in the stage's VeriPB file.
//!
//! The toys are seatings: guests who may each sit on the chairs of a list,
//! one guest a chair.
//!
//! What must hold: a seating with a guest too many is refuted with a proof
//! the gate accepts, as written and in renamed copies; a seating that fits
//! is left to the search, and the search is then the one without the pass,
//! step for step (the work clock higher by the pass's own work and by
//! nothing else); the work limit cuts the pass at any point without harm;
//! short of memory the pass steps aside; a proof that cannot be written is
//! no refutation.
//!
//! The tight sets (`--structmatchtight`, bead SAT-playground-d96.52; option 1
//! on by default since 2026-12-27, bead d96.52.1) have their own tests at the
//! end of the file.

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

/// Guests and chairs: guest g may sit on the chairs of `lists[g]`, one guest
/// a chair. A variable for every allowed pair, numbered guest by guest; a
/// clause for every guest (first in the file), and "not both" for every two
/// guests of a chair.
fn seating(lists: &[Vec<usize>]) -> (usize, Vec<Vec<i64>>) {
    let mut var: BTreeMap<(usize, usize), i64> = BTreeMap::new();
    for (g, list) in lists.iter().enumerate() {
        for &c in list {
            let next = var.len() as i64 + 1;
            var.insert((g, c), next);
        }
    }
    let mut clauses: Vec<Vec<i64>> = lists.iter().enumerate().map(|(g, list)| list.iter().map(|&c| var[&(g, c)]).collect()).collect();
    let chairs = lists.iter().flatten().copied().max().map_or(0, |c| c + 1);
    for c in 0..chairs {
        let on: Vec<i64> = (0..lists.len()).filter(|&g| lists[g].contains(&c)).map(|g| var[&(g, c)]).collect();
        for a in 0..on.len() {
            for b in a + 1..on.len() {
                clauses.push(vec![-on[a], -on[b]]);
            }
        }
    }
    (var.len(), clauses)
}

/// `guests` guests who may each sit on any of `chairs` chairs.
fn everyone_anywhere(guests: usize, chairs: usize) -> (usize, Vec<Vec<i64>>) {
    seating(&vec![(0..chairs).collect::<Vec<usize>>(); guests])
}

/// Every guest has two variables for every chair ("on it early", "on it
/// late"), and a chair takes one of all of them: two literals of a guest's
/// clause sit in one column. The counting pass of the shipped defaults,
/// which makes the same kind of argument, never puts two literals of a
/// clause into one group, so this one is left to the matching pass.
fn twice(guests: usize, chairs: usize) -> (usize, Vec<Vec<i64>>) {
    let var = |g: usize, c: usize, late: usize| (1 + 2 * (g * chairs + c) + late) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..guests).map(|g| (0..chairs).flat_map(|c| [var(g, c, 0), var(g, c, 1)]).collect()).collect();
    for c in 0..chairs {
        let on: Vec<i64> = (0..guests).flat_map(|g| [var(g, c, 0), var(g, c, 1)]).collect();
        for a in 0..on.len() {
            for b in a + 1..on.len() {
                clauses.push(vec![-on[a], -on[b]]);
            }
        }
    }
    (2 * guests * chairs, clauses)
}

/// Guest g may sit on chairs g, g + 1 and g + 2 of `chairs` (around a ring):
/// no two guests have the same list, as in the interval-matching formulas.
fn ring(guests: usize, chairs: usize) -> (usize, Vec<Vec<i64>>) {
    seating(&(0..guests).map(|g| vec![g % chairs, (g + 1) % chairs, (g + 2) % chairs]).collect::<Vec<_>>())
}

/// The same formula in another dress: variables renamed, about a third of
/// them flipped, clauses and the literals inside them in another order.
fn shuffled(vars: usize, clauses: &[Vec<i64>], seed: u64) -> Vec<Vec<i64>> {
    dressed(vars, clauses, seed, 3)
}

/// `shuffled` with one variable in `flips` flipped (2: half of them).
fn dressed(vars: usize, clauses: &[Vec<i64>], seed: u64, flips: usize) -> Vec<Vec<i64>> {
    let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(0x1234_5678_9abc_def1);
    let mut next = move |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % below
    };
    let mut perm: Vec<i64> = (1..=vars as i64).collect();
    for i in (1..vars).rev() {
        perm.swap(i, next(i + 1));
    }
    let sign: Vec<i64> = (0..vars).map(|_| if next(flips) == 0 { -1 } else { 1 }).collect();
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
    /// The fields of the pass's `c structpair` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structmatch "))?;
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
    /// The model's lines, as printed.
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
/// engines of the shipped defaults off (the pass alone in the stage).
///
/// The pass is off unless `options` turn it on: the stock list names it, and
/// a run with the shipped defaults is given `--structmatch=0` here (the pass
/// is on by default since 2026-12-07, and these tests compare a run with the
/// pass to the same run without it). So is `--structexcl=0`: that step is on
/// by default since 2026-12-23, comes right behind this pass and makes the
/// same argument with implied pairs too, so it would refute these seatings in
/// the runs that are meant to be without the pass. So is `--structmatchtight=0`:
/// the tight sets are on by default since 2026-12-27 (option 1), and a test that
/// turns the pass on with `--structmatch=1` alone tests the pass without them, as
/// it did before; the tests of the tight sets give the option by name. So is
/// `--structmatchlift=0`: the units of the tight sets' column clauses are on by
/// default since 2026-12-28 (option 2), and a test that turns the tight sets on
/// tests them without the step, as it did before; the tests of the step give
/// it by name. The later option wins. `the_pass_is_on_by_default`,
/// `the_tight_sets_are_on_by_default` and `the_units_of_the_column_clauses_are_on_by_default`
/// run the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.args(["--structmatch=0", "--structexcl=0", "--structmatchtight=0", "--structmatchlift=0"]);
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
                    // a write past the limit fails with an error instead of
                    // ending the process with a signal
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
    assert_eq!(o.answer(), "SATISFIABLE", "{}", what);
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
        assert_eq!(a.get(k).copied(), Some(v + add), "{}: work-clock field {} (the pass's own work is {})", what, k, extra);
    }
    assert_eq!(a.len(), b.len(), "{}: the work-clock lines have other fields", what);
}

/// The run refuted the formula by the pass: the line, the answer with no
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
fn a_guest_too_many_is_refuted_with_a_checked_proof_and_a_seating_that_fits_is_left_alone() {
    let fx = Fixture::new("match-toys");
    // (the toy, whether it has a model, and with no model the rows and
    // columns of the witness)
    let mut cases: Vec<(String, (usize, Vec<Vec<i64>>), Option<(u64, u64)>)> = Vec::new();
    for chairs in 3..=8usize {
        cases.push((format!("{} guests, {} chairs", chairs + 1, chairs), everyone_anywhere(chairs + 1, chairs), Some((chairs as u64 + 1, chairs as u64))));
        cases.push((format!("{} guests, {} chairs", chairs, chairs), everyone_anywhere(chairs, chairs), None));
    }
    cases.push(("a ring of 12 guests on 11 chairs".to_string(), ring(12, 11), Some((12, 11))));
    cases.push(("a ring of 12 guests on 12 chairs".to_string(), ring(12, 12), None));
    // seven guests fit on their seven chairs; four more know three others
    let mut lists: Vec<Vec<usize>> = (0..7).map(|g| vec![g, (g + 1) % 7, (g + 3) % 7]).collect();
    lists.extend(vec![vec![7, 8, 9]; 4]);
    cases.push(("four guests on three chairs beside seven who fit".to_string(), seating(&lists), Some((4, 3))));
    for (n, (what, (vars, clauses), witness)) in cases.iter().enumerate() {
        let cnf = fx.path(&format!("toy{}.cnf", n));
        write_cnf(&cnf, *vars, clauses);
        let proof = fx.path(&format!("toy{}.drat", n));
        let o = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
        assert_eq!(o.number("vars") as usize, *vars, "{}", what);
        assert_eq!(o.number("clauses") as usize, clauses.len(), "{}", what);
        match witness {
            Some((rows, columns)) => {
                assert_refuted(&o, &cnf, &proof, what);
                assert_eq!((o.number("witness_rows"), o.number("witness_columns")), (*rows, *columns), "{}", what);
                assert_eq!(o.number("matched") + 1, o.number("rows"), "{}: one guest too many", what);
                let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
                // its heading and the three lines of its end are the stage's
                assert_eq!(pbp.lines().count() as u64, o.number("proof_lines") + 4, "{}: the lines in the file", what);
                assert_eq!(o.number("work"), o.workclock()["work"], "{}: the pass's work is the run's", what);
            }
            None => {
                assert_eq!(o.field("status"), "none", "{}: {:?}", what, o.line());
                assert_eq!(o.number("matched"), o.number("rows"), "{}", what);
                assert_model(&o, clauses, what);
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: the pass derived something", what);
                assert!(!o.stdout.contains("derived clause"), "{}:\n{}", what, o.stdout);
            }
        }
        // with the shipped defaults around it: the same answer, a line, and
        // whatever refuted it is accepted by the gate (the counting pass of
        // the shipped defaults knows pigeons and holes, and comes first)
        let proof = fx.path(&format!("toy{}.shipped.drat", n));
        let o = solve(&cnf, &["--structmatch=1"], false, with_proof(&proof));
        assert!(o.line().is_some(), "{}: no line with the shipped defaults", what);
        if witness.is_some() {
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, the shipped defaults", what);
            assert_eq!(gate(&cnf, &proof), "ok", "{}, the shipped defaults: {:?}", what, o.line());
            let status = o.field("status");
            assert!(matches!(status.as_str(), "refuted" | "skipped"), "{}, the shipped defaults: {:?}", what, o.line());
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

#[test]
fn with_the_shipped_defaults_the_pass_refutes_what_the_others_leave() {
    // a seating the other passes of the shipped defaults do not refute in
    // the stage (the ring they do: the counting pass comes first there, and
    // this pass then says so): the pass does, with every other pass and
    // engine on but `structexcl`, which `solve` turns off
    let fx = Fixture::new("match-shipped");
    for (guests, chairs) in [(5usize, 4usize), (9, 8)] {
        let (vars, clauses) = twice(guests, chairs);
        let cnf = fx.path("twice.cnf");
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("twice.drat");
        let o = solve(&cnf, &["--structmatch=1"], false, with_proof(&proof));
        assert_refuted(&o, &cnf, &proof, "two variables a chair, the shipped defaults");
        assert_eq!((o.number("witness_rows"), o.number("witness_columns"), o.number("largest_column")), (guests as u64, chairs as u64, 2 * guests as u64));
    }
    let (vars, clauses) = ring(30, 29);
    let cnf = fx.path("ring.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("ring.drat");
    let o = solve(&cnf, &["--structmatch=1"], false, with_proof(&proof));
    assert_eq!((o.field("status"), o.field("where"), o.answer()), ("skipped".to_string(), "refuted-before".to_string(), "UNSATISFIABLE"), "{:?}", o.line());
    assert_eq!(gate(&cnf, &proof), "ok");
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
fn the_pass_is_on_by_default() {
    // (since 2026-12-07, the owner's call after the measurement on the three
    // tracks; bead SAT-playground-d96.27)  With no option at all the pass
    // runs: a seating with a guest too many is refuted by it, with the
    // answer, the pass's line, the work and the proof files of a run that is
    // given --structmatch=1, and the gate accepts the proof; a seating that
    // fits gets its line and a model, and the search is the one of a run
    // with --structmatch=0 with the clock higher by the pass's own work.
    // With --structmatch=0 there is no line.
    let fx = Fixture::new("match-default");
    let told = |o: &Outcome| -> Vec<String> {
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structmatch ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    // (small enough that the run with the pass off refutes the seating too,
    // by other means: the cutting-planes pass on by default since 2026-12-11,
    // or kissat's own preprocessing. `structexcl`, the step behind the pass,
    // makes the same argument as the pass, so it is off in that run; where
    // the seating fits it stays on, since the two searches and their work are
    // compared)
    for (guests, chairs) in [(5usize, 4usize), (4, 4), (7, 6), (6, 6)] {
        let what = format!("{} guests, two variables a chair, {} chairs, no option", guests, chairs);
        let (vars, clauses) = twice(guests, chairs);
        let name = format!("twice{}on{}", guests, chairs);
        let cnf = fx.path(&format!("{}.cnf", name));
        write_cnf(&cnf, vars, &clauses);
        let (plain, given, off) = (fx.path(&format!("{}.plain.drat", name)), fx.path(&format!("{}.given.drat", name)), fx.path(&format!("{}.off.drat", name)));
        let a = shipped(&cnf, &plain, &[]);
        let b = shipped(&cnf, &given, &["--structmatch=1"]);
        let without: &[&str] = if guests > chairs { &["--structmatch=0", "--structexcl=0"] } else { &["--structmatch=0"] };
        let c = shipped(&cnf, &off, without);
        assert!(a.line().is_some(), "{}: no line of the pass", what);
        assert!(c.line().is_none(), "{}: a line with --structmatch=0", what);
        assert_eq!(told(&a), told(&b), "{}", what);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
            assert!(!tail.is_empty() || file(&plain).is_some(), "{}: no proof file", what);
            assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
        }
        if guests > chairs {
            assert_refuted(&a, &cnf, &plain, &what);
            assert_eq!((a.number("witness_rows"), a.number("witness_columns")), (guests as u64, chairs as u64), "{}", what);
            assert_eq!(c.answer(), "UNSATISFIABLE", "{}: the run with the pass off", what);
        } else {
            assert_eq!(a.field("status"), "none", "{}: {:?}", what, a.line());
            assert_model(&a, &clauses, &what);
            // since 2026-12-27 the tight sets are on by default (option 1, bead
            // SAT-playground-d96.52.1): these seatings fit with no chair to
            // spare, so the plain run hands the search the pairs inside each
            // guest's list; with the tight sets off, the search is the one with
            // the pass off, the clock higher by the pass's own work
            assert_eq!(a.field("tight"), "handed", "{}: {:?}", what, a.line());
            let d = shipped(&cnf, &fx.path(&format!("{}.notight.drat", name)), &["--structmatchtight=0"]);
            assert_eq!(d.field("status"), "none", "{}: {:?}", what, d.line());
            assert_eq!(d.field("tight"), "", "{}: {:?}", what, d.line());
            assert_model(&d, &clauses, &what);
            assert_same_search(&d, &c, d.number("work"), &what);
        }
    }
}

#[test]
fn renamed_copies_come_out_the_same() {
    let fx = Fixture::new("match-renamed");
    for (name, (vars, clauses), witness) in [("anywhere", everyone_anywhere(8, 7), (8, 7)), ("ring", ring(14, 13), (14, 13))] {
        for seed in 0..6u64 {
            let what = format!("{}, copy {}", name, seed);
            let dressed = shuffled(vars, &clauses, seed);
            let cnf = fx.path(&format!("{}{}.cnf", name, seed));
            write_cnf(&cnf, vars, &dressed);
            let proof = fx.path(&format!("{}{}.drat", name, seed));
            let o = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
            assert_refuted(&o, &cnf, &proof, &what);
            assert_eq!((o.number("witness_rows"), o.number("witness_columns")), witness, "{}", what);
        }
    }
}

#[test]
fn an_untidy_file_is_read_as_the_stage_reads_it() {
    // clauses with a literal twice, with x and not x, the same clause twice,
    // an empty line's worth of comments: the clause numbers of the proof
    // are the file's, so the gate is the judge
    let fx = Fixture::new("match-untidy");
    let (vars, clauses) = everyone_anywhere(5, 4);
    let mut untidy: Vec<Vec<i64>> = Vec::new();
    for (i, c) in clauses.iter().enumerate() {
        if i % 7 == 0 {
            untidy.push(vec![c[0], -c[0]]);
        }
        if i % 5 == 0 {
            untidy.push(c.clone());
        }
        if i % 11 == 3 {
            let mut twice = c.clone();
            twice.push(c[0]);
            untidy.push(twice);
        }
        untidy.push(c.clone());
    }
    let cnf = fx.path("untidy.cnf");
    write_cnf(&cnf, vars, &untidy);
    let proof = fx.path("untidy.drat");
    let o = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
    assert_refuted(&o, &cnf, &proof, "an untidy file");
    assert_eq!((o.number("rows"), o.number("witness_rows"), o.number("witness_columns")), (5, 5, 4));
}

#[test]
fn a_tampered_proof_fails_the_gate() {
    // the gate is the judge of these tests: it has to turn down the pass's
    // proof for a formula that is not the one it was written for (a pair
    // clause of the witness taken out: that formula has a model)
    let fx = Fixture::new("match-tampered");
    let (vars, clauses) = everyone_anywhere(5, 4);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let o = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
    assert_refuted(&o, &cnf, &proof, "five guests, four chairs");
    let k = clauses.iter().position(|c| c.len() == 2).unwrap();
    let mut other = clauses.clone();
    other[k] = vec![-(vars as i64), -(vars as i64) + 1];
    let cnf2 = fx.path("other.cnf");
    write_cnf(&cnf2, vars, &other);
    assert_ne!(gate(&cnf2, &proof), "ok", "the gate took a proof for another formula");
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("match-sweep");
    // (21 guests on 20 chairs are beyond the search: those runs stop at a
    // conflict limit, and a cut pass then leaves no answer)
    for (name, (vars, clauses), whole, stop) in [
        ("a ring of 1,000 on 999", ring(1000, 999), "refuted", "--conflicts=1000000"),
        ("a ring of 1,000 on 1,000", ring(1000, 1000), "none", "--conflicts=1000000"),
        ("21 on 20", everyone_anywhere(21, 20), "refuted", "--conflicts=2000"),
    ] {
        let what = name.to_string();
        let cnf = fx.path("sweep.cnf");
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("sweep.drat");
        let free = solve(&cnf, &["--structmatch=1", stop], true, with_proof(&proof));
        assert_eq!(free.field("status"), whole, "{}", what);
        let full = free.number("work");
        assert!(full >= 3000, "{}: a toy of {} ticks is too small for this sweep", what, full);
        let fields = free.line().unwrap();
        // every limit from none to past the pass's whole work, in the
        // option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let mut whole_from: Option<u64> = None;
        for limit in 0..=top {
            let o = solve(&cnf, &["--structmatch=1", stop, &format!("--structmatchticks={}", limit)], true, with_proof(&proof));
            let here = format!("{}: a limit of {}K (the pass takes {})", what, limit, full);
            let spent = o.number("work");
            assert!(spent <= limit * 1000, "{}: the pass ran to {}", here, spent);
            match o.field("status").as_str() {
                "limit" => {
                    assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                    // the work is counted in units, eight to a tick, and printed
                    // rounded down: a cut at exactly the whole run's ticks is
                    // right when the run took a fraction of a tick more (bead
                    // SAT-playground-d96.134, a finding of part B)
                    assert!(limit * 1000 <= full, "{}: cut with room for all of it", here);
                    assert!(!o.field("where").is_empty(), "{}: where", here);
                    // nothing derived: the search answers, and rightly
                    assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: something written", here);
                    if whole == "refuted" {
                        assert!(matches!(o.code, 20 | 0), "{}: exit code {}", here, o.code);
                    } else {
                        assert_model(&o, &clauses, &here);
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
        assert!(first * 1000 >= full && (first - 1) * 1000 < full, "{}: whole from {}K, the work is {}", what, first, full);
        // tick by tick through the solver's own limit (SAT_LIMIT_TICKS): the
        // same, and a cut pass leaves a run that ends at that limit
        let step = (full / 41).max(1);
        let mut ticks = 0;
        while ticks <= full + step {
            let o = solve(&cnf, &["--structmatch=1", stop], true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
            let here = format!("{}: a tick limit of {} (the pass takes {})", what, ticks, full);
            assert!(o.number("work") <= ticks, "{}: the pass ran to {}", here, o.number("work"));
            if ticks >= full {
                assert_eq!(o.line().unwrap(), fields, "{}", here);
            } else {
                assert_eq!(o.field("status"), "limit", "{}: {:?}", here, o.line());
                assert!(matches!(o.code, 0 | 10 | 20), "{}: exit code {}", here, o.code);
                if o.code == 10 {
                    assert_model(&o, &clauses, &here);
                }
                assert!(o.code != 20 || whole == "refuted", "{}: a refutation of a formula with a model", here);
            }
            ticks += step;
        }
    }
}

#[test]
fn a_decline_is_the_same_search() {
    let fx = Fixture::new("match-declined");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    for n in [4usize, 7, 12] {
        let (vars, clauses) = everyone_anywhere(n, n);
        cases.push((format!("{} guests, {} chairs", n, n), vars, clauses));
        let (vars, clauses) = ring(3 * n, 3 * n);
        cases.push((format!("a ring of {}", 3 * n), vars, clauses));
    }
    // a seating that fits with one free chair only, and a second copy of it
    // in other variables: the search needs conflicts for it
    let (vars, clauses) = everyone_anywhere(9, 10);
    let mut two = clauses.clone();
    two.extend(clauses.iter().map(|c| c.iter().map(|&l| l + l.signum() * vars as i64).collect::<Vec<i64>>()));
    cases.push(("two copies of nine guests on ten chairs".to_string(), 2 * vars, two));
    for (what, vars, clauses) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} ({}, {})", what, if stock { "the pass alone" } else { "the shipped defaults" }, if proof.is_some() { "with a proof file" } else { "no proof file" });
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                let on = solve(&cnf, &["--structmatch=1"], stock, limits);
                let off = solve(&cnf, &[], stock, limits);
                assert!(off.line().is_none(), "{}", here);
                assert_eq!(on.field("status"), "none", "{}: {:?}", here, on.line());
                let work = on.number("work");
                assert!(work > 0, "{}: the pass's work is counted", here);
                assert_same_search(&on, &off, work, &here);
                assert_model(&on, clauses, &here);
                // cut at half its work: still the same search
                let cut = solve(&cnf, &["--structmatch=1", &format!("--structmatchticks={}", work / 2000)], stock, limits);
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
        let on = solve(&random, &["--structmatch=1"], stock, Limits::default());
        let off = solve(&random, &[], stock, Limits::default());
        let here = format!("random 3-SAT (stock {})", stock);
        assert_eq!(on.field("status"), "none", "{}: {:?}", here, on.line());
        assert_same_search(&on, &off, on.number("work"), &here);
    }
}

#[test]
fn where_the_stage_does_not_run_the_pass_says_so_and_stays_out() {
    let fx = Fixture::new("match-off");
    let (vars, clauses) = ring(12, 11);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let with = with_proof(&proof);
    let stdout = Limits { proof: Some("-"), ..Limits::default() };
    // (the options beside --structmatch=1, the limits, and the line)
    let cases: [(&[&str], Limits, &str); 4] = [
        // the proof on stdout: the stage has no file for its own proof
        (&[], stdout, "status=off where=no-proof-file"),
        // more clauses than the stage takes
        (&["--structclauses=10"], with, "status=overflow structclauses=10"),
        // told of a memory limit far below what the process holds
        (&["--memlimit=1"], with, "status=no-room where=stage"),
        // the limit of the stage's buffer is the stage's, with a proof or without
        (&["--structclauses=10"], Limits::default(), "status=overflow structclauses=10"),
    ];
    for (extra, limits, line) in cases {
        for stock in [true, false] {
            let here = format!("{:?} (stock {})", extra, stock);
            let mut options: Vec<&str> = vec!["--structmatch=1"];
            options.extend_from_slice(extra);
            let on = solve(&cnf, &options, stock, limits);
            let off = solve(&cnf, extra, stock, limits);
            assert!(on.stdout.lines().any(|l| l == format!("c structmatch {}", line)), "{}: wanted {}, got {:?}", here, line, on.line());
            assert_eq!((on.answer(), on.code), ("UNSATISFIABLE", 20), "{}", here);
            // the search is the one without the pass, to the tick (the
            // proof on stdout holds the search's own lines: the same)
            assert_same_search(&on, &off, 0, &here);
        }
    }
    // another pass that refutes first keeps its refutation
    let php = fx.path("php.cnf");
    common::php(7, &php);
    let o = solve(&php, &["--structmatch=1"], false, with);
    assert!(o.stdout.lines().any(|l| l == "c structmatch status=skipped where=refuted-before"), "{:?}\n{}", o.line(), o.stdout);
    assert_eq!(gate(&php, &proof), "ok");
}

#[test]
fn with_no_proof_file_asked_the_pass_refutes_by_its_own_check() {
    // as the other passes of the stage do: a run without a proof argument
    // has no file to write, and the pass's own check of every clause of its
    // argument is the whole check
    let fx = Fixture::new("match-no-proof");
    for (vars, clauses) in [everyone_anywhere(8, 7), ring(14, 13)] {
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let o = solve(&cnf, &["--structmatch=1"], true, Limits::default());
        assert_eq!((o.field("status"), o.field("proof_lines")), ("refuted".to_string(), "0".to_string()), "{:?}", o.line());
        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20));
        // the same counts as with a proof file, and the same work: the
        // proof is paid for whether it is written or not, so the pass's
        // verdict at a limit cannot depend on a proof being asked for
        let proof = fx.path("toy.drat");
        let p = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
        for name in ["pairs", "candidates", "rows", "row_literals", "columns", "largest_column", "matched", "witness_rows", "witness_columns"] {
            assert_eq!(o.field(name), p.field(name), "{}", name);
        }
        assert_eq!(o.number("work"), p.number("work"));
    }
}

#[test]
fn a_proof_that_cannot_be_written_is_no_refutation() {
    // The run may write 2,000 bytes to a file and no more; the pass's lines
    // for 21 guests on 20 chairs are far more. The pass finds its
    // contradiction, the write fails, and nothing is claimed: the stage
    // removes its files, and the search (stopped here before its first
    // conflict) has the say.
    let fx = Fixture::new("match-full");
    let (vars, clauses) = everyone_anywhere(21, 20);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    // (kissat's first preprocessing is off here: on these pigeons it would
    // write more than the 2,000 bytes itself)
    let whole = solve(&cnf, &["--structmatch=1", "--conflicts=0", "--preprocess=0"], true, with_proof(&proof));
    assert_eq!(whole.field("status"), "refuted", "the test needs the refutation: {:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 4000);
    let limits = Limits { file_size: Some(2000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &["--structmatch=1", "--conflicts=0", "--preprocess=0"], true, limits);
    assert_eq!((o.field("status"), o.field("where")), ("proof-failed".to_string(), "proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    assert_ne!(o.answer(), "UNSATISFIABLE", "an answer without its proof:\n{}", o.stdout);
    assert_eq!(o.code, 0, "the search was stopped before its first conflict:\n{}\n{}", o.stdout, o.stderr);
    assert!(!o.stdout.contains("derived clause"), "something derived:\n{}", o.stdout);
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
    // the counts up to the proof are the whole run's
    for name in ["rows", "columns", "matched"] {
        assert_eq!(o.field(name), whole.field(name), "{}", name);
    }
}

#[test]
fn the_same_run_gives_the_same_line_every_time() {
    let fx = Fixture::new("match-again");
    let (vars, clauses) = twice(12, 11);
    let dressed = shuffled(vars, &clauses, 3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &dressed);
    let first = solve(&cnf, &["--structmatch=1"], false, Limits::default());
    assert_eq!(first.field("status"), "refuted");
    for _ in 0..3 {
        let again = solve(&cnf, &["--structmatch=1"], false, Limits::default());
        assert_eq!(again.line(), first.line());
        assert_eq!(again.workclock(), first.workclock());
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
/// least the solver starts with until the pass has had all the room it
/// wants three times in a row. What must hold at every limit: the run ends
/// with a right answer, or dies on an allocation while no step of ours runs
/// and only where the run without the pass is at its own edge (the rule of
/// tests/room_steps.rs: within an eighth and a megabyte of what that run
/// needs); the pass's line says what it says with all the room it wants
/// (`whole`), or `no-room`; and `refuted` comes with no search. Both
/// outcomes must be seen. (Every table of this pass is of the formula's
/// size, and smaller than what the stage asks about before any pass
/// starts and than what the solver needs after it: in these sweeps the
/// "no" is the stage's, never one to a question of the pass's own.)
fn sweep_limits(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], whole: &str, has_model: bool) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let right = if has_model { 10 } else { 20 };
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    for stock in [true, false] {
        let what = format!("{} ({})", name, if stock { "the pass alone" } else { "the shipped defaults" });
        let free = solve(&cnf, &["--structmatch=1"], stock, Limits::default());
        assert_eq!((free.field("status").as_str(), free.code), (whole, right), "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &[], stock, under(bytes)), right, &format!("{}, the pass off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, &["--structmatch=1"], stock, under(mb << 20));
            let here = format!("{}, a real limit of {} MB (the run without the pass needs {})", what, mb, floor);
            mb += 1;
            if o.code != right {
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                assert!(
                    o.code == -1 && o.stderr.contains("memory allocation of") && step == "none" && mb - 1 < floor + floor / 8 + 1,
                    "{}: exit code {}, the allocator's step: {}; the pass's line {:?}; stderr:\n{}",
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
            // (with the shipped defaults a pass before this one can run
            // short and raise the stage's stop flag: then this one does not start)
            assert!(status == whole || status == "no-room" || (!stock && status == "stopped"), "{}: {:?}", here, o.line());
            if status == "refuted" {
                let wc = o.workclock();
                assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: refuted, and the search ran", here);
            }
            let key = if status == whole { status.clone() } else { format!("{} where={}", status, o.field("where")) };
            *seen.entry(key).or_default() += 1;
            let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room") || l.contains("status=short-of-room"));
            quiet = if status == whole && !room { quiet + 1 } else { 0 };
        }
        eprintln!("{}: limits {} to {} MB, the run without the pass needs {} MB; outcomes {:?}", what, start, mb - 1, floor, seen);
        let short: usize = seen.iter().filter(|(k, _)| k.starts_with("no-room")).map(|(_, n)| n).sum();
        assert!(seen.get(whole).copied().unwrap_or(0) > 0 && short > 0, "{}: both outcomes in the sweep: {:?}", what, seen);
    }
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("match-room");
    // tables that come from the formula's size: six guests with two
    // variables for each of five chairs (the toy the other passes of the
    // shipped defaults leave to this one), and one more clause over two
    // variables numbered 300,000 higher (five tables of the pass by
    // literal, 10 MB, for a formula of three hundred clauses)
    let (vars, mut clauses) = twice(6, 5);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high", vars + 300_001, &clauses, "refuted", false);
    // and a seating that fits
    let (vars, mut clauses) = twice(5, 5);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    sweep_limits(&fx, "high-fits", vars + 300_001, &clauses, "none", true);
}

// ---------------------------------------------------------------------------
// the tight sets (option structmatchtight, bead SAT-playground-d96.52)
// ---------------------------------------------------------------------------
//
// When the matching leaves no row out, the rows that no alternating path
// from a free column reaches have exactly as many columns as rows: each of
// them has exactly one true literal, and each of their columns its one true
// literal in one of them. With the option the pass hands the search the
// two-literal clauses "not both" of two literals of such a row in different
// columns, and the units "not x" for a literal x of such a column in another
// row, each with its lines in the stage's VeriPB file. What must hold: the
// toys get exactly those clauses, the checker accepts every line, and the
// clauses are true in every model (a refutation that uses them passes the
// gate); with the option 0 the run is the run without it, byte for byte;
// where it hands nothing the search is the one without it, the clock higher
// by its own work; its work limit cuts it at any point; short of memory it
// steps aside; a proof that cannot be written hands nothing.

/// The gate's VeriPB stage alone (`proof_gate.check_stream`): every line of
/// the stage's proof holds and states the formula it derived, whatever the
/// answer (for a run that ended with a model, or stopped).
fn stream(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools");
    let code = format!("import sys; sys.path.insert(0, {:?}); import proof_gate; print(proof_gate.check_stream({:?}, {:?}, 600))", root.display().to_string(), cnf.display().to_string(), proof.display().to_string());
    let out = Command::new("python3").arg("-c").arg(code).output().expect("run proof_gate.check_stream");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// The clauses the stage handed the search (`<proof>.derived.cnf`), each
/// with its literals in rising order.
fn handed(proof: &Path) -> std::collections::BTreeSet<Vec<i64>> {
    let text = fs::read_to_string(format!("{}.derived.cnf", proof.display())).unwrap_or_default();
    text.lines()
        .filter(|l| !l.is_empty() && !l.starts_with('p') && !l.starts_with('c'))
        .map(|l| {
            let mut c: Vec<i64> = l.split_whitespace().map(|t| t.parse::<i64>().unwrap()).filter(|&v| v != 0).collect();
            c.sort_unstable();
            c
        })
        .collect()
}

/// "Not both" of two literals of one row of an n by n seating, for every
/// row and every two of its literals (variables numbered guest by guest).
fn in_row_pairs(n: usize) -> std::collections::BTreeSet<Vec<i64>> {
    let mut out = std::collections::BTreeSet::new();
    for g in 0..n as i64 {
        for a in 0..n as i64 {
            for b in a + 1..n as i64 {
                out.insert(vec![-(n as i64 * g + b + 1), -(n as i64 * g + a + 1)]);
            }
        }
    }
    out
}

/// Four guests on four chairs (variables 1 to 16), and a fifth guest (the
/// clause 17 v 18 v 19) whose literal 17 is in chair 1's column, and whose
/// literals 18 and 19 have partners 20 and 21 outside every row: the four
/// guests are tight, the fifth has a chair to spare, and 17 is false in
/// every model.
fn with_a_unit() -> (usize, Vec<Vec<i64>>) {
    let (_, mut clauses) = everyone_anywhere(4, 4);
    clauses.push(vec![17, 18, 19]);
    for x in [1, 5, 9, 13] {
        clauses.push(vec![-17, -x]);
    }
    clauses.push(vec![-18, -20]);
    clauses.push(vec![-19, -21]);
    (21, clauses)
}

/// What a run said that does not depend on the clock: the answer, the
/// model, the pass's line and the work-clock line.
fn essentials(o: &Outcome) -> Vec<String> {
    o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("v ") || l.starts_with("c structmatch ") || l.starts_with("c workclock ")).map(str::to_string).collect()
}

/// Whether the run said anything of the tight sets: the pass's fields or
/// the stage's note. (The word alone is in the fixtures' folder names, which
/// the solver prints with the proof file's path.)
fn tight_said(o: &Outcome) -> bool {
    o.stdout.lines().any(|l| (l.starts_with("c structmatch ") && l.contains(" tight=")) || l.contains(" tight sets "))
}

fn tight_options(mode: &str) -> Vec<String> {
    vec!["--structmatch=1".to_string(), format!("--structmatchtight={}", mode)]
}

fn args(options: &[String]) -> Vec<&str> {
    options.iter().map(String::as_str).collect()
}

fn fixture(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)
}

#[test]
fn the_tight_sets_hand_their_clauses_with_lines_the_checker_accepts() {
    let fx = Fixture::new("match-tight");
    let (vars, clauses) = everyone_anywhere(4, 4);
    let pairs = in_row_pairs(4);
    for seed in 0..3u64 {
        let dressed = if seed == 0 { clauses.clone() } else { shuffled(vars, &clauses, seed) };
        let cnf = fx.path("four.cnf");
        write_cnf(&cnf, vars, &dressed);
        for mode in ["1", "2"] {
            for stock in [true, false] {
                let what = format!("four guests on four chairs, copy {}, mode {}, {}", seed, mode, if stock { "the pass alone" } else { "the shipped defaults" });
                let proof = fx.path("four.drat");
                let o = solve(&cnf, &args(&tight_options(mode)), stock, with_proof(&proof));
                assert_model(&o, &dressed, &what);
                eprintln!("{}: {:?}", what, o.line());
                if stock {
                    assert_eq!(
                        (o.field("tight"), o.number("tight_sets"), o.number("tight_rows"), o.number("tight_pairs"), o.number("tight_units")),
                        ("handed".to_string(), 1, 4, 24, 0),
                        "{}: {:?}",
                        what,
                        o.line()
                    );
                    let got = handed(&proof);
                    if seed == 0 {
                        assert_eq!(got, pairs, "{}", what);
                    } else {
                        assert!(got.len() == 24 && got.iter().all(|c| c.len() == 2), "{}: {:?}", what, got);
                    }
                }
                if o.field("tight") == "handed" {
                    assert_eq!(stream(&cnf, &proof), "ok", "{}", what);
                }
            }
        }
    }
    // the fifth guest: with every tight set, the 24 pairs and "not 17"; with
    // no column to spare only, nothing (the fifth guest leaves one free)
    let (vars, clauses) = with_a_unit();
    let cnf = fx.path("unit.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("unit.drat");
    let o = solve(&cnf, &args(&tight_options("2")), true, with_proof(&proof));
    assert_model(&o, &clauses, "the fifth guest, mode 2");
    assert_eq!((o.field("tight"), o.number("tight_pairs"), o.number("tight_units")), ("handed".to_string(), 24, 1), "{:?}", o.line());
    let mut want = pairs.clone();
    want.insert(vec![-17]);
    assert_eq!(handed(&proof), want);
    assert_eq!(stream(&cnf, &proof), "ok");
    let o = solve(&cnf, &args(&tight_options("1")), true, with_proof(&proof));
    assert_model(&o, &clauses, "the fifth guest, mode 1");
    assert_eq!((o.field("tight"), o.number("tight_sets"), o.number("tight_pairs"), o.number("tight_units")), ("none".to_string(), 0, 0, 0), "{:?}", o.line());
    assert!(handed(&proof).is_empty());
}

#[test]
fn the_tight_sets_are_on_by_default() {
    // (since 2026-12-27, the owner's call after the run on the clock; bead
    // SAT-playground-d96.52.1)  With no option at all the rounds with no free
    // column run (option 1): on seatings that fit with no chair to spare (two
    // variables a chair) the run is the run given --structmatchtight=1, byte
    // for byte (the answer, the model, the pass's line, the work clock and the
    // proof files), it hands the pairs of two literals of one guest's list on
    // two chairs, 4 C(n,2) a guest, and the checker accepts their lines; given
    // --structmatchtight=0 the run says nothing of the tight sets
    let fx = Fixture::new("match-tight-default");
    for n in [4usize, 6] {
        let what = format!("{} guests on {} chairs, two variables a chair, no option", n, n);
        let (vars, clauses) = twice(n, n);
        let cnf = fx.path(&format!("twice{}.cnf", n));
        write_cnf(&cnf, vars, &clauses);
        let (plain, given, zero) = (fx.path(&format!("twice{}.plain.drat", n)), fx.path(&format!("twice{}.given.drat", n)), fx.path(&format!("twice{}.zero.drat", n)));
        let a = shipped(&cnf, &plain, &[]);
        let b = shipped(&cnf, &given, &["--structmatchtight=1"]);
        let c = shipped(&cnf, &zero, &["--structmatchtight=0"]);
        assert_eq!(
            (a.field("tight"), a.number("tight_sets"), a.number("tight_rows"), a.number("tight_pairs"), a.number("tight_units")),
            ("handed".to_string(), 1, n as u64, (2 * n * n * (n - 1)) as u64, 0),
            "{}: {:?}",
            what,
            a.line()
        );
        assert_model(&a, &clauses, &what);
        assert_eq!(essentials(&a), essentials(&b), "{}", what);
        assert_eq!(a.code, b.code, "{}", what);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
            assert!(!tail.is_empty() || file(&plain).is_some(), "{}: no proof file", what);
            assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
        }
        assert_eq!(stream(&cnf, &plain), "ok", "{}", what);
        assert!(!tight_said(&c), "{}: {:?}", what, c.line());
        assert_model(&c, &clauses, &what);
    }
}

#[test]
fn a_changed_line_of_the_tight_sets_fails_the_check() {
    let fx = Fixture::new("match-tight-tamper");
    let (vars, clauses) = with_a_unit();
    let cnf = fx.path("unit.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("unit.drat");
    let o = solve(&cnf, &args(&tight_options("2")), true, with_proof(&proof));
    assert_eq!(o.field("tight"), "handed", "{:?}", o.line());
    assert_eq!(stream(&cnf, &proof), "ok");
    let pbp = format!("{}.pbp", proof.display());
    let der = format!("{}.derived.cnf", proof.display());
    let text = fs::read_to_string(&pbp).unwrap();
    let dtext = fs::read_to_string(&der).unwrap();
    let refused = |pbp_text: &str, der_text: &str, what: &str| {
        fs::write(&pbp, pbp_text).unwrap();
        fs::write(&der, der_text).unwrap();
        let verdict = stream(&cnf, &proof);
        assert!(verdict.starts_with("FAIL"), "{}: the checker said {}", what, verdict);
        fs::write(&pbp, &text).unwrap();
        fs::write(&der, &dtext).unwrap();
    };
    // a pair of two literals of different rows, in the proof and in the
    // derived formula (1 and 6: guest 1 on chair 1 and guest 2 on chair 2)
    let line = text.lines().find(|l| l.starts_with("rup 1 ~x2 1 ~x1 >= 1 : ~ ") || l.starts_with("rup 1 ~x1 1 ~x2 >= 1 : ~ ")).expect("the pair of 1 and 2");
    let bad = line.replace("~x2", "~x6");
    let dline = dtext.lines().find(|l| {
        let mut w: Vec<&str> = l.split_whitespace().collect();
        w.sort_unstable();
        w == ["-1", "-2", "0"]
    });
    let dline = dline.expect("the pair in the derived formula");
    refused(&text.replace(line, &bad), &dtext.replace(dline, "-1 -6 0"), "a pair of two rows");
    // the unit with its sign turned
    let unit = text.lines().find(|l| l.starts_with("rup 1 ~x17 >= 1 : ~ ")).expect("the unit");
    refused(&text.replace(unit, &unit.replace("~x17", "x17")), &dtext.replace("-17 0", "17 0"), "17 in place of not 17");
    // a sum of the proof's tree with a term left out
    let pol = text.lines().filter(|l| l.starts_with("pol ") && l.ends_with(" + ;")).last().expect("a sum");
    let mut words: Vec<&str> = pol.split_whitespace().collect();
    words.remove(2);
    words.remove(2);
    refused(&text.replace(pol, &words.join(" ")), &dtext, "a sum with a term left out");
}

#[test]
fn a_refutation_with_the_tight_sets_clauses_passes_the_gate() {
    // four guests on four chairs, and a guest-free variable 17 that seats
    // guest 1 on chairs 1 and 2 at once: the matching fits, and the pair
    // "not both 1 and 2" contradicts that at once. The search then refutes
    // the formula over the clauses it was handed, and the gate checks both
    // halves of the proof.
    let fx = Fixture::new("match-tight-unsat");
    let (_, mut clauses) = everyone_anywhere(4, 4);
    clauses.push(vec![17]);
    clauses.push(vec![-17, 1]);
    clauses.push(vec![-17, 2]);
    let cnf = fx.path("both.cnf");
    write_cnf(&cnf, 17, &clauses);
    for mode in ["1", "2"] {
        for stock in [true, false] {
            let what = format!("mode {}, {}", mode, if stock { "the pass alone" } else { "the shipped defaults" });
            let proof = fx.path("both.drat");
            let o = solve(&cnf, &args(&tight_options(mode)), stock, with_proof(&proof));
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}: {:?}", what, o.line());
            if stock {
                assert_eq!((o.field("status"), o.field("tight"), o.number("tight_pairs")), ("none".to_string(), "handed".to_string(), 24), "{}: {:?}", what, o.line());
                eprintln!("{}: {:?}", what, o.workclock());
            }
            assert_eq!(gate(&cnf, &proof), "ok", "{}", what);
        }
    }
}

#[test]
fn the_two_formulas_of_the_bead_get_their_clauses() {
    // sgen1-sat-180-100 (2024) and sgen3-n260-s62321009-sat (2023): 36 rows
    // of five in 36 columns, twice, and 52 rows of five in 52 columns, twice,
    // the second after the other choice of rows (the pass's own leaves
    // columns free). 360 and 520 pairs a round, of which the second round's
    // rows give 7 and 9 again: 713 and 1,031 clauses, each handed once. The
    // stage alone, and its lines through the checker.
    let fx = Fixture::new("match-tight-sgen");
    for (name, mode, sets, rows, pairs, alt) in [
        ("sgen1_sat_180_100.cnf", "1", 2, 72, 713, 0),
        ("sgen1_sat_180_100.cnf", "2", 2, 72, 713, 0),
        ("sgen3_n260_s62321009_sat.cnf", "1", 2, 104, 1031, 1),
        ("sgen3_n260_s62321009_sat.cnf", "2", 2, 104, 1031, 1),
    ] {
        let what = format!("{}, mode {}", name, mode);
        let cnf = fixture(name);
        let proof = fx.path("sgen.drat");
        let mut options = tight_options(mode);
        options.push("--conflicts=0".to_string());
        let started = std::time::Instant::now();
        let o = solve(&cnf, &args(&options), true, with_proof(&proof));
        let took = started.elapsed();
        assert_eq!(o.code, 0, "{}: stopped before the first conflict", what);
        assert_eq!(
            (o.field("tight"), o.number("tight_sets"), o.number("tight_rows"), o.number("tight_pairs"), o.number("tight_units")),
            ("handed".to_string(), sets, rows, pairs, 0),
            "{}: {:?}",
            what,
            o.line()
        );
        assert!(o.number("tight_alt") >= alt, "{}: {:?}", what, o.line());
        assert_eq!(handed(&proof).len() as u64, pairs, "{}", what);
        assert_eq!(stream(&cnf, &proof), "ok", "{}", what);
        assert!(took.as_secs() < 30, "{}: {:?}", what, took);
    }
}

#[test]
fn with_the_option_0_the_run_is_the_run_without_the_extension() {
    let fx = Fixture::new("match-tight-off");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    let (v, c) = everyone_anywhere(4, 4);
    cases.push(("four on four".to_string(), v, c));
    let (v, c) = with_a_unit();
    cases.push(("the fifth guest".to_string(), v, c));
    let (v, c) = ring(30, 30);
    cases.push(("a ring of 30".to_string(), v, c));
    let (v, c) = everyone_anywhere(6, 5);
    cases.push(("six on five".to_string(), v, c));
    for (what, vars, clauses) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            let (a, b) = (fx.path("a.drat"), fx.path("b.drat"));
            let plain = solve(&cnf, &["--structmatch=1"], stock, with_proof(&a));
            let zero = solve(&cnf, &["--structmatch=1", "--structmatchtight=0", "--structmatchtightrounds=9", "--structmatchtightticks=3"], stock, with_proof(&b));
            let here = format!("{} (stock {})", what, stock);
            assert_eq!(essentials(&plain), essentials(&zero), "{}", here);
            assert!(essentials(&plain).len() >= 3, "{}: {:?}", here, essentials(&plain));
            assert_eq!(plain.code, zero.code, "{}", here);
            assert!(!tight_said(&plain) && !tight_said(&zero), "{}: {:?}", here, zero.line());
            for tail in ["", ".pbp", ".derived.cnf"] {
                let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
                assert_eq!(file(&a), file(&b), "{}: proof file {:?}", here, tail);
            }
        }
    }
}

#[test]
fn where_the_tight_sets_hand_nothing_the_search_is_the_same() {
    // the fifth guest with no column to spare only; guests with chairs to
    // spare; two variables a chair; random 3-SAT (no pair clause)
    let fx = Fixture::new("match-tight-nothing");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>, &str)> = Vec::new();
    let (v, c) = with_a_unit();
    cases.push(("the fifth guest".to_string(), v, c, "1"));
    let (v, c) = everyone_anywhere(5, 7);
    cases.push(("five on seven".to_string(), v, c, "2"));
    let (v, c) = twice(4, 5);
    cases.push(("two variables a chair".to_string(), v, c, "2"));
    for (what, vars, clauses, mode) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} (stock {}, proof {})", what, stock, proof.is_some());
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                let on = solve(&cnf, &args(&tight_options(mode)), stock, limits);
                let off = solve(&cnf, &["--structmatch=1"], stock, limits);
                if on.line().is_none() || on.field("tight").is_empty() {
                    // (the shipped defaults: another pass answered first)
                    assert!(!stock, "{}: {:?}", here, on.line());
                    continue;
                }
                assert_eq!((on.field("tight"), on.number("tight_sets")), ("none".to_string(), 0), "{}: {:?}", here, on.line());
                let own = on.number("tight_work");
                assert!(own > 0, "{}: the work of the tight sets is counted", here);
                assert_eq!(on.number("work"), off.number("work") + own, "{}", here);
                assert_same_search(&on, &off, own, &here);
                assert_model(&on, clauses, &here);
            }
        }
    }
    let random = fx.path("random.cnf");
    common::random_3sat(200, 4.2, 11, &random);
    for stock in [true, false] {
        let on = solve(&random, &args(&tight_options("2")), stock, Limits::default());
        let off = solve(&random, &["--structmatch=1"], stock, Limits::default());
        assert_eq!(essentials(&on), essentials(&off), "random 3-SAT (stock {}): no pair clause, no matching, no tight sets", stock);
        assert!(!tight_said(&on), "{:?}", on.line());
    }
}

#[test]
fn the_work_limit_cuts_the_tight_sets_at_any_point() {
    // 30 guests on 30 chairs: one tight set, 13,050 pairs
    let fx = Fixture::new("match-tight-sweep");
    let (vars, clauses) = everyone_anywhere(30, 30);
    let cnf = fx.path("sweep.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("sweep.drat");
    let free = solve(&cnf, &args(&tight_options("1")), true, with_proof(&proof));
    assert_eq!((free.field("tight"), free.number("tight_pairs")), ("handed".to_string(), 30 * 435), "{:?}", free.line());
    let fields = free.line().unwrap();
    let whole = free.number("tight_work");
    let base = free.number("work") - whole;
    assert!(whole >= 20_000, "a toy of {} ticks is too small for this sweep", whole);
    let off = solve(&cnf, &["--structmatch=1"], true, with_proof(&proof));
    // every limit from none to past the whole work, in the option's unit
    // (1,000 ticks), counted from where the matching ended
    let mut whole_from: Option<u64> = None;
    for limit in 0..=whole / 1000 + 2 {
        let mut options = tight_options("1");
        options.push(format!("--structmatchtightticks={}", limit));
        let o = solve(&cnf, &args(&options), true, with_proof(&proof));
        let here = format!("a limit of {}K (the tight sets take {})", limit, whole);
        let own = o.number("tight_work");
        assert!(own <= limit * 1000, "{}: they ran to {}", here, own);
        assert_eq!(o.number("work") - own, base, "{}: the pass's own steps", here);
        match o.field("tight").as_str() {
            "limit" => {
                assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                // (a cut at exactly the whole work in ticks can be right: the
                // limit counts whole ticks, the work its units)
                assert!(limit * 1000 <= whole, "{}: cut with room for all of it", here);
                assert!(!o.field("tight_where").is_empty(), "{}: where", here);
                // the one set goes over whole or not at all: cut before it,
                // nothing is handed and the search is the one without it;
                // cut after it (in the next round's read), all of it is
                let got = handed(&proof);
                if got.is_empty() {
                    assert_eq!(o.number("tight_sets"), 0, "{}", here);
                    assert_same_search(&o, &off, own, &here);
                } else {
                    assert_eq!((o.number("tight_sets"), got.len() as u64), (1, 30 * 435), "{}", here);
                    assert_eq!(stream(&cnf, &proof), "ok", "{}", here);
                }
            }
            status => {
                assert_eq!(status, "handed", "{}: {:?}", here, o.line());
                let mut want = fields.clone();
                want.insert("tight_work".to_string(), whole.to_string());
                assert_eq!(o.line().unwrap(), want, "{}: every count of the whole run", here);
                whole_from.get_or_insert(limit);
            }
        }
    }
    let first = whole_from.expect("never the whole result");
    assert!(first * 1000 >= whole && (first - 1) * 1000 <= whole, "whole from {}K, the work is {}", first, whole);
    // through the run's own limit (SAT_LIMIT_TICKS): a cut extension leaves a
    // run that ends at that limit, with no answer or a model
    let all = free.number("work");
    let step = (whole / 37).max(1);
    let mut ticks = base;
    while ticks <= all + step {
        let o = solve(&cnf, &args(&tight_options("1")), true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
        let here = format!("a tick limit of {} (the pass takes {})", ticks, all);
        assert!(o.number("work") <= ticks, "{}: the pass ran to {}", here, o.number("work"));
        if ticks > all {
            assert_eq!(o.field("tight"), "handed", "{}: {:?}", here, o.line());
        } else if o.field("tight") == "limit" {
            let n = handed(&proof).len() as u64;
            assert!(n == 0 || n == 30 * 435, "{}: {} clauses", here, n);
            assert_eq!(o.number("tight_sets"), (n > 0) as u64, "{}", here);
        }
        assert!(matches!(o.code, 0 | 10), "{}: exit code {}", here, o.code);
        if o.code == 10 {
            assert_model(&o, &clauses, &here);
        }
        ticks += step;
    }
}

#[test]
fn a_proof_of_the_tight_sets_that_cannot_be_written_hands_nothing() {
    // the run may write 20,000 bytes to a file; the lines of 30 guests on 30
    // chairs are far more. The tight sets fail at their write, nothing is
    // handed, the stage removes its files and the search has the say
    let fx = Fixture::new("match-tight-full");
    let (vars, clauses) = everyone_anywhere(30, 30);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let mut options = tight_options("1");
    options.extend(["--conflicts=0".to_string(), "--preprocess=0".to_string()]);
    let whole = solve(&cnf, &args(&options), true, with_proof(&proof));
    assert_eq!(whole.field("tight"), "handed", "{:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 100_000);
    let limits = Limits { file_size: Some(20_000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &args(&options), true, limits);
    assert_eq!((o.field("tight"), o.field("tight_where")), ("proof-failed".to_string(), "tight-proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    // (the search may find a model before its first conflict)
    assert!(matches!(o.code, 0 | 10), "exit code {}:\n{}\n{}", o.code, o.stdout, o.stderr);
    if o.code == 10 {
        assert_model(&o, &clauses, "after the failed write");
    }
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
    for name in ["status", "rows", "columns", "matched", "tight_pairs", "tight_sets"] {
        assert_eq!(o.field(name), if name.starts_with("tight") { "0".to_string() } else { whole.field(name) }, "{}", name);
    }
}

#[test]
fn short_of_memory_the_tight_sets_step_aside() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // 40 guests on 40 chairs: 31,200 pairs to hand, whose room (about 8 MB)
    // is asked for before the first line is written. Under a real limit the
    // stage's own question before its first pass (192 bytes a clause, 16 a
    // literal and a quarter of the limit) covers that room, so the stage
    // steps aside first, and from the first limit at which it runs the pass
    // and the tight sets have their room (measured 2026-12-26: up to 25 MB
    // the stage says no-room, from 26 MB the 31,200 clauses are handed). The
    // tight sets' own refusals, one question after the other, are a unit
    // test (`every_question_to_the_memory_guard_answered_no_ends_the_tight_sets`).
    let fx = Fixture::new("match-tight-room");
    let (vars, clauses) = everyone_anywhere(40, 40);
    let cnf = fx.path("room.cnf");
    write_cnf(&cnf, vars, &clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    let options = tight_options("1");
    for stock in [true, false] {
        let what = if stock { "the pass alone" } else { "the shipped defaults" };
        let free = solve(&cnf, &args(&options), stock, Limits::default());
        assert_eq!((free.field("tight").as_str(), free.code), ("handed", 10), "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &["--structmatch=1"], stock, under(bytes)), 10, &format!("{}, the tight sets off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, &args(&options), stock, under(mb << 20));
            let here = format!("{}, a real limit of {} MB (the run without the tight sets needs {})", what, mb, floor);
            mb += 1;
            if o.code != 10 {
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                assert!(
                    o.code == -1 && o.stderr.contains("memory allocation of") && step == "none" && mb - 1 < floor + floor / 8 + 1,
                    "{}: exit code {}, the allocator's step: {}; the pass's line {:?}; stderr:\n{}",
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
            assert_model(&o, &clauses, &here);
            let (status, tight) = (o.field("status"), o.field("tight"));
            assert!(matches!(tight.as_str(), "handed" | "no-room" | "stopped" | ""), "{}: {:?}", here, o.line());
            assert!(!tight.is_empty() || status != "none", "{}: {:?}", here, o.line());
            let key = if tight == "handed" {
                tight.clone()
            } else if !tight.is_empty() {
                format!("tight {} where={}", tight, o.field("tight_where"))
            } else {
                format!("pass {} where={}", status, o.field("where"))
            };
            *seen.entry(key).or_default() += 1;
            let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("no-room") || l.contains("status=short-of-room"));
            quiet = if tight == "handed" && !room { quiet + 1 } else { 0 };
        }
        eprintln!("{}: limits {} to {} MB, the run without the tight sets needs {} MB; outcomes {:?}", what, start, mb - 1, floor, seen);
        // (the sweep went from a limit at which a step stepped aside to one
        // at which everything was handed)
        let short: usize = seen.iter().filter(|(k, _)| k.contains("no-room")).map(|(_, n)| n).sum();
        assert!(seen.get("handed").copied().unwrap_or(0) > 0 && short > 0, "{}: both outcomes in the sweep: {:?}", what, seen);
    }
}

// ---------------------------------------------------------------------------
// the column clauses of the tight sets and their units (option
// structmatchlift, bead SAT-playground-d96.134)
// ---------------------------------------------------------------------------
//
// In every model each column of a tight set T has its one true literal in a
// row of T. So the clause of the column's literals in rows of T holds (the
// column clause), and so does every literal g that each of those literals
// implies by a two-literal clause (-x v g) of the formula (a guard), and a
// column with one such literal makes it true. With option 2 the step hands
// the search the guards and those literals; with option 1 the column clauses
// too, each with its lines in the stage's VeriPB file. Once a unit is handed,
// the next round reads the formula as unit propagation from every unit known
// leaves it, finds rows and columns there and matches again: a matching that
// leaves a row out refutes the formula, with the pass's witness on the
// shortened clauses, each derived first from its clause of the input and
// the units. What must hold: the relativized pigeonhole formulas are
// refuted in the stage with a proof the gate accepts, as written and in
// renamed copies, alone and with the shipped defaults; where a model exists
// it survives and every line checks; with the option 0 the run is the run
// without the step, byte for byte; where it hands nothing the search is the
// one without it, the clock higher by its own work; its work limit cuts it
// at any point; short of memory it steps aside.

/// The relativized pigeonhole formula of n pigeons with m holes in its
/// second system, in the 2022 track's layout: pigeon i sits in one of the
/// holes, x(i,j) (rows of n literals, first); two pigeons never share a
/// hole; a pigeon in hole j makes the guard g(j) true; and a true guard
/// takes a hole y(j,k) of m in a second system, (-g(j) v y(j,1) v .. v
/// y(j,m)), two of them never the same one, (-g(a) v -g(b) v -y(a,k) v
/// -y(b,k)). Every hole is taken, so every guard is true: with m = n - 1
/// (the track's formulas) there is no model, with m = n there are models.
fn relativized(n: usize, m: usize) -> (usize, Vec<Vec<i64>>) {
    let (n, m) = (n as i64, m as i64);
    let x = |i: i64, j: i64| n * (i - 1) + j;
    let y = |j: i64, k: i64| n * n + m * (j - 1) + k;
    let g = |j: i64| n * n + n * m + j;
    let mut clauses: Vec<Vec<i64>> = (1..=n).map(|i| (1..=n).map(|j| x(i, j)).collect()).collect();
    for j in 1..=n {
        for a in 1..=n {
            for b in a + 1..=n {
                clauses.push(vec![-x(a, j), -x(b, j)]);
            }
        }
    }
    for j in 1..=n {
        for i in 1..=n {
            clauses.push(vec![-x(i, j), g(j)]);
        }
    }
    for j in 1..=n {
        let mut c = vec![-g(j)];
        c.extend((1..=m).map(|k| y(j, k)));
        clauses.push(c);
    }
    for k in 1..=m {
        for a in 1..=n {
            for b in a + 1..=n {
                clauses.push(vec![-g(a), -g(b), -y(a, k), -y(b, k)]);
            }
        }
    }
    ((n * n + n * m + n) as usize, clauses)
}

/// n guests on n chairs with a guard for each chair (a guest on chair j
/// makes g(j) true, variables n^2 + j): every model has every guard true,
/// and the guards shorten nothing that matters.
fn guarded(n: usize) -> (usize, Vec<Vec<i64>>) {
    let (_, mut clauses) = everyone_anywhere(n, n);
    let k = n as i64;
    for j in 1..=k {
        for i in 0..k {
            clauses.push(vec![-(k * i + j), k * k + j]);
        }
    }
    (n * n + n, clauses)
}

/// Rows (1 v 2 v 3), (4 v 5 v 6) and (7 v 8 v 9), columns {1, 2, 4, 5, 7}
/// and {3, 6, 8} with their pair clauses, and 9 in a column of its own (its
/// partner 10 is in no row). The three rows are a tight set, and 9 is the
/// one literal of a row of it in its column: true in every model (with 9
/// false, 7 or 8 is true; with 7 the first two rows need 3 and 6, which
/// share a column, and with 8 they need two of the first column).
fn one_in_a_column() -> (usize, Vec<Vec<i64>>) {
    let mut clauses = vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 9]];
    for group in [&[1, 2, 4, 5, 7][..], &[3, 6, 8][..]] {
        for a in 0..group.len() {
            for b in a + 1..group.len() {
                clauses.push(vec![-group[a], -group[b]]);
            }
        }
    }
    clauses.push(vec![-9, -10]);
    (10, clauses)
}

/// A DIMACS file read back.
fn read_cnf(path: &Path) -> (usize, Vec<Vec<i64>>) {
    let text = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
    let mut vars = 0usize;
    let mut clauses = Vec::new();
    let mut c = Vec::new();
    for l in text.lines() {
        let l = l.trim();
        if l.starts_with('c') || l.is_empty() {
            continue;
        }
        if let Some(h) = l.strip_prefix("p cnf ") {
            vars = h.split_whitespace().next().unwrap().parse().unwrap();
            continue;
        }
        for t in l.split_whitespace() {
            let v: i64 = t.parse().unwrap();
            if v == 0 {
                clauses.push(std::mem::take(&mut c));
            } else {
                c.push(v);
            }
        }
    }
    (vars, clauses)
}

fn lift_options(mode: &str, lift: &str) -> Vec<String> {
    let mut options = tight_options(mode);
    options.push(format!("--structmatchlift={}", lift));
    options
}

/// Whether the pass's line has a field of the step.
fn lift_said(o: &Outcome) -> bool {
    o.line().is_some_and(|m| m.keys().any(|k| k.starts_with("lift_")))
}

/// The run refuted a relativized formula of n pigeons in the stage by the
/// step: one tight set of the n pigeons, its n guards handed (and with
/// option 1 its n column clauses), one read of the formula they shorten, a
/// witness of n rows in n - 1 columns there, no search, and the proof
/// through the gate.
fn assert_lifted(o: &Outcome, cnf: &Path, proof: &Path, n: u64, lift: &str, what: &str) {
    assert_eq!((o.field("status"), o.field("tight")), ("none".to_string(), "refuted".to_string()), "{}: {:?}\n{}", what, o.line(), o.stderr);
    assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}", what);
    let wc = o.workclock();
    assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: the search ran", what);
    let cols = if lift == "1" { n } else { 0 };
    assert_eq!(
        (o.number("tight_sets"), o.number("tight_rows"), o.number("tight_pairs"), o.number("tight_units")),
        (1, n, n * n * (n - 1) / 2, 0),
        "{}: {:?}",
        what,
        o.line()
    );
    assert_eq!(
        (o.number("lift_clauses"), o.number("lift_units"), o.number("lift_reads"), o.number("lift_fixed"), o.number("lift_shortened")),
        (cols, n, 1, n, n + n * (n - 1) / 2 * (n - 1)),
        "{}: {:?}",
        what,
        o.line()
    );
    assert_eq!((o.number("lift_witness_rows"), o.number("lift_witness_columns")), (n, n - 1), "{}: {:?}", what, o.line());
    assert!(o.number("lift_work") > 0 && o.number("lift_work") < o.number("tight_work"), "{}: {:?}", what, o.line());
    let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap_or_else(|e| panic!("{}: the stage's proof: {}", what, e));
    assert!(pbp.ends_with("rup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"), "{}: the proof's end:\n{}", what, &pbp[pbp.len().saturating_sub(300)..]);
    assert_eq!(gate(cnf, proof), "ok", "{}: the gate", what);
}

#[test]
fn the_column_clauses_and_units_refute_the_relativized_pigeons() {
    // the generated formulas of 3 to 6 pigeons, and the two smallest of the
    // tracks: rphp_p14_r14 (2022) and rphp_p20_r20 (2023)
    let fx = Fixture::new("match-lift");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>, u64, bool)> = Vec::new();
    for n in 3..=6 {
        let (v, c) = relativized(n, n - 1);
        cases.push((format!("{} pigeons", n), v, c, n as u64, false));
    }
    for (name, n) in [("rphp_p14_r14.cnf", 14u64), ("rphp_p20_r20.cnf", 20)] {
        let (v, c) = read_cnf(&fixture(name));
        assert_eq!((v, c), relativized(n as usize, n as usize - 1), "{}: the generator writes the track's file", name);
        let (v, c) = read_cnf(&fixture(name));
        cases.push((name.to_string(), v, c, n, true));
    }
    for (what, vars, clauses, n, track) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        let proof = fx.path("case.drat");
        for mode in ["1", "2"] {
            for lift in ["2", "1"] {
                let here = format!("{}, mode {}, lift {}, the pass alone", what, mode, lift);
                let o = solve(&cnf, &args(&lift_options(mode, lift)), true, with_proof(&proof));
                eprintln!("{}: {:?}", here, o.line());
                assert_lifted(&o, &cnf, &proof, *n, lift, &here);
            }
        }
        // the shipped defaults: the symmetry pass comes first and refutes
        // these files by itself; without it the step does
        for lift in ["2", "1"] {
            let here = format!("{}, lift {}, the shipped defaults", what, lift);
            let given = format!("--structmatchlift={}", lift);
            let o = shipped(&cnf, &proof, &[&given]);
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}: {:?}", here, o.line());
            assert_eq!(gate(&cnf, &proof), "ok", "{}", here);
            eprintln!("{}: {:?}", here, o.line());
            let o = shipped(&cnf, &proof, &[&given, "--structsym=0"]);
            if *track {
                assert_lifted(&o, &cnf, &proof, *n, lift, &format!("{}, symmetry off", here));
            } else {
                assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, symmetry off: {:?}", here, o.line());
                assert_eq!(gate(&cnf, &proof), "ok", "{}, symmetry off", here);
            }
        }
    }
}

#[test]
fn renamed_copies_of_the_pigeons_are_refuted_the_same_way() {
    // rphp_p14_r14 with its variables renamed, its clauses and their
    // literals in another order, and a third or half of its variables
    // flipped: the same counts on the line, and the gate accepts the proof
    let fx = Fixture::new("match-lift-copies");
    let (vars, clauses) = read_cnf(&fixture("rphp_p14_r14.cnf"));
    for (seed, flips) in [(1u64, 3usize), (2, 3), (3, 2), (4, 2)] {
        let copy = dressed(vars, &clauses, seed, flips);
        let cnf = fx.path("copy.cnf");
        write_cnf(&cnf, vars, &copy);
        let proof = fx.path("copy.drat");
        for lift in ["2", "1"] {
            let what = format!("copy {} (one variable in {} flipped), lift {}", seed, flips, lift);
            let o = solve(&cnf, &args(&lift_options("1", lift)), true, with_proof(&proof));
            assert_lifted(&o, &cnf, &proof, 14, lift, &what);
            let o = shipped(&cnf, &proof, &[&format!("--structmatchlift={}", lift), "--structsym=0"]);
            assert_lifted(&o, &cnf, &proof, 14, lift, &format!("{}, the shipped defaults, symmetry off", what));
        }
    }
}

#[test]
fn the_units_of_the_column_clauses_are_on_by_default() {
    // (since 2026-12-28, the owner's call after the run on the clock; bead
    // SAT-playground-d96.134.2)  With no option of the step (option 2, the
    // units alone) rphp_p14_r14 is refuted in the stage with no conflict once
    // the symmetry pass is off (it comes first and refutes these files by
    // itself), the run is the run given --structmatchlift=2, byte for byte
    // (the answer, the pass's line, the work clock and the proof files), and
    // the gate accepts the proof; given --structmatchlift=0 the run has no
    // field of the step
    let fx = Fixture::new("match-lift-default");
    let cnf = fixture("rphp_p14_r14.cnf");
    let (plain, given, zero) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("zero.drat"));
    let a = shipped(&cnf, &plain, &["--structsym=0"]);
    assert_lifted(&a, &cnf, &plain, 14, "2", "rphp_p14_r14, no option");
    let b = shipped(&cnf, &given, &["--structmatchlift=2", "--structsym=0"]);
    assert_eq!((essentials(&a), a.code), (essentials(&b), b.code), "rphp_p14_r14, no option");
    for tail in ["", ".pbp", ".derived.cnf"] {
        let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
        assert!(!tail.is_empty() || file(&plain).is_some(), "rphp_p14_r14, no option: no proof file");
        assert_eq!(file(&plain), file(&given), "rphp_p14_r14, no option: proof file {:?}", tail);
    }
    let c = shipped(&cnf, &zero, &["--structmatchlift=0", "--structsym=0", "--conflicts=0"]);
    assert!(!lift_said(&c), "rphp_p14_r14, given 0: {:?}", c.line());
}

/// The toy of the solver README's "Two counting arguments checked by
/// VeriPB" (`log/item3-2026-12-27/activate-toy/input.cnf`): x1A = 1,
/// x1B = 2, x2A = 3, x2B = 4, gA = 5, gB = 6, yA = 7, yB = 8.
fn activation_toy() -> (usize, Vec<Vec<i64>>) {
    let clauses = vec![
        vec![1, 2],
        vec![3, 4],
        vec![-1, -3],
        vec![-2, -4],
        vec![-1, 5],
        vec![-3, 5],
        vec![-2, 6],
        vec![-4, 6],
        vec![-5, 7],
        vec![-6, 8],
        vec![-5, -6, -7, -8],
    ];
    (8, clauses)
}

#[test]
fn on_the_toy_of_the_counting_arguments_the_tight_sets_find_the_guards_by_themselves() {
    // The pass reads the toy as five rows, not two: (1 2), (3 4), (-1 -3),
    // (-2 -4) and the four-literal clause, whose literals all have a "not
    // both" partner (-5 excludes 1 and 3, -6 excludes 2 and 4, -7 excludes
    // 5, -8 excludes 6). Its six columns are {1 3 -5}, {2 4 -6}, {-1 -2},
    // {-3 -4}, {-7} and {-8}: a column is free, so option 1 of the tight
    // sets takes no set and the step never begins. Option 2 takes the four
    // two-literal rows in their four columns, and its units "not x" for the
    // literals of those columns that lie in the fifth row are 5 and 6, the
    // guards themselves: the step finds no column clause and no unit that
    // is not handed already, and unit propagation refutes the formula (7,
    // 8, then the four-literal clause). Renamed copies, with the sign of a
    // half or a third of the variables exchanged, are refuted too, and
    // every proof passes the gate. In another order of the clauses option 2
    // can take the set of (1 2) and (3 4) alone: its units are 5 and 6 as
    // before, and its column clauses (1 3) and (2 4), which are the in-row
    // pairs of (-1 -3) and (-2 -4) when those rows are in the set, are new
    // and handed with the step's option 1. The four-literal clause is a row
    // in every order (no other candidate has its literals) and never in a
    // set (its four columns), so the guards are always the units of the
    // tight sets' own, and the step never hands a unit here.
    let fx = Fixture::new("match-lift-toy");
    let (vars, clauses) = activation_toy();
    let proof = fx.path("toy.drat");
    for (seed, flips) in [(0u64, 0usize), (1, 2), (2, 3), (3, 2)] {
        let copy = if seed == 0 { clauses.clone() } else { dressed(vars, &clauses, seed, flips) };
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &copy);
        for lift in ["1", "2"] {
            let what = format!("toy copy {}, lift {}, option 1 of the tight sets", seed, lift);
            let o = solve(&cnf, &args(&lift_options("1", lift)), true, with_proof(&proof));
            eprintln!("{}: {:?}", what, o.line());
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}: {:?}", what, o.line());
            assert_eq!((o.number("tight_sets"), o.number("lift_work")), (0, 0), "{}: {:?}", what, o.line());
            assert_eq!(gate(&cnf, &proof), "ok", "{}", what);
            let what = format!("toy copy {}, lift {}, option 2 of the tight sets", seed, lift);
            let o = solve(&cnf, &args(&lift_options("2", lift)), true, with_proof(&proof));
            eprintln!("{}: {:?}", what, o.line());
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}: {:?}", what, o.line());
            assert_eq!((o.number("lift_units"), o.number("lift_reads"), o.number("tight_units")), (0, 0, 2), "{}: {:?}", what, o.line());
            if lift == "2" {
                assert_eq!(o.number("lift_clauses"), 0, "{}: {:?}", what, o.line());
            }
            assert_eq!(gate(&cnf, &proof), "ok", "{}", what);
            if seed == 0 {
                assert_eq!(
                    (o.field("tight"), o.number("tight_sets"), o.number("tight_rows"), o.number("tight_pairs"), o.number("lift_clauses")),
                    ("handed".to_string(), 1, 4, 4, 0),
                    "{}: {:?}",
                    what,
                    o.line()
                );
            }
        }
        // the shipped defaults: the symmetry pass refutes the toy first
        let o = shipped(&cnf, &proof, &["--structmatchlift=1"]);
        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "toy copy {}, the shipped defaults", seed);
        assert_eq!(gate(&cnf, &proof), "ok", "toy copy {}, the shipped defaults", seed);
    }
}

#[test]
fn where_a_model_exists_the_units_hold_and_the_model_survives() {
    let fx = Fixture::new("match-lift-models");
    // 9 is true in every model: handed as a unit; with option 1 the clauses
    // of the two other columns too
    let (vars, clauses) = one_in_a_column();
    let cnf = fx.path("one.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("one.drat");
    for lift in ["2", "1"] {
        let what = format!("one in a column, lift {}", lift);
        let o = solve(&cnf, &args(&lift_options("1", lift)), true, with_proof(&proof));
        assert_model(&o, &clauses, &what);
        assert_eq!(
            (o.field("tight"), o.number("tight_pairs"), o.number("lift_units"), o.number("lift_reads"), o.number("lift_clauses")),
            ("handed".to_string(), 7, 1, 1, if lift == "1" { 2 } else { 0 }),
            "{}: {:?}",
            what,
            o.line()
        );
        let got = handed(&proof);
        assert!(got.contains(&vec![9]), "{}: {:?}", what, got);
        assert_eq!(got.contains(&vec![1, 2, 4, 5, 7]) && got.contains(&vec![3, 6, 8]), lift == "1", "{}: {:?}", what, got);
        assert_eq!(stream(&cnf, &proof), "ok", "{}", what);
    }
    // the guards of n guests on n chairs, as written and in a renamed copy:
    // handed, the model survives, the lines check
    for n in [4usize, 6] {
        let (vars, clauses) = guarded(n);
        for seed in [0u64, 5] {
            let dressed = if seed == 0 { clauses.clone() } else { shuffled(vars, &clauses, seed) };
            let cnf = fx.path("guarded.cnf");
            write_cnf(&cnf, vars, &dressed);
            let proof = fx.path("guarded.drat");
            for mode in ["1", "2"] {
                for lift in ["2", "1"] {
                    let what = format!("{} guarded guests, copy {}, mode {}, lift {}", n, seed, mode, lift);
                    let o = solve(&cnf, &args(&lift_options(mode, lift)), true, with_proof(&proof));
                    assert_model(&o, &dressed, &what);
                    assert_eq!((o.field("tight"), o.number("lift_units"), o.number("lift_reads")), ("handed".to_string(), n as u64, 1), "{}: {:?}", what, o.line());
                    if seed == 0 {
                        let got = handed(&proof);
                        for j in 1..=n as i64 {
                            assert!(got.contains(&vec![(n * n) as i64 + j]), "{}: g({}) not handed: {:?}", what, j, got.iter().filter(|c| c.len() == 1).collect::<Vec<_>>());
                        }
                    }
                    assert_eq!(stream(&cnf, &proof), "ok", "{}", what);
                    let o = shipped(&cnf, &proof, &[&format!("--structmatchlift={}", lift), &format!("--structmatchtight={}", mode)]);
                    assert_model(&o, &dressed, &format!("{}, the shipped defaults", what));
                }
            }
        }
    }
    // a second system with a hole for every guard: the guards are handed,
    // and on the formula they shorten the second system is a tight set of
    // its own, whose pairs come from the shortened clauses (each derived
    // first); the model survives and every line checks
    for n in [5usize, 6] {
        let (vars, clauses) = relativized(n, n);
        let cnf = fx.path("roomy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("roomy.drat");
        for lift in ["2", "1"] {
            let what = format!("{} pigeons, {} holes in the second system, lift {}", n, n, lift);
            let o = solve(&cnf, &args(&lift_options("1", lift)), true, with_proof(&proof));
            assert_model(&o, &clauses, &what);
            let m = n as u64;
            assert_eq!(
                (o.field("tight"), o.number("tight_sets"), o.number("tight_rows"), o.number("tight_pairs"), o.number("lift_units"), o.number("lift_reads")),
                ("handed".to_string(), 2, 2 * m, 2 * (m * m * (m - 1) / 2), m, 1),
                "{}: {:?}",
                what,
                o.line()
            );
            assert_eq!(o.number("lift_clauses"), if lift == "1" { 2 * m } else { 0 }, "{}: {:?}", what, o.line());
            assert_eq!(stream(&cnf, &proof), "ok", "{}", what);
        }
    }
}

#[test]
fn with_the_option_0_the_run_is_the_run_without_the_step() {
    // the run with the step's 0 (the test helper's, and the stock list's) and
    // the run given 0 and its limit as well are the same, byte for byte, with
    // and without the tight sets' modes, and have no field of the step; with
    // the shipped defaults the run with no option is the run given 2 (the
    // default since 2026-12-28, bead d96.134.2), byte for byte, and given 0
    // the run has no field of the step
    let fx = Fixture::new("match-lift-off");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>)> = Vec::new();
    let (v, c) = relativized(4, 3);
    cases.push(("four pigeons".to_string(), v, c));
    let (v, c) = guarded(3);
    cases.push(("three guarded guests".to_string(), v, c));
    let (v, c) = one_in_a_column();
    cases.push(("one in a column".to_string(), v, c));
    let (v, c) = everyone_anywhere(4, 4);
    cases.push(("four on four".to_string(), v, c));
    let (v, c) = with_a_unit();
    cases.push(("the fifth guest".to_string(), v, c));
    for (what, vars, clauses) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for mode in ["1", "2"] {
            for stock in [true, false] {
                let (a, b) = (fx.path("a.drat"), fx.path("b.drat"));
                let plain = solve(&cnf, &args(&tight_options(mode)), stock, with_proof(&a));
                let mut zero = tight_options(mode);
                zero.extend(["--structmatchlift=0".to_string(), "--structmatchliftticks=3".to_string()]);
                let zero = solve(&cnf, &args(&zero), stock, with_proof(&b));
                let here = format!("{}, mode {} (stock {})", what, mode, stock);
                assert_eq!(essentials(&plain), essentials(&zero), "{}", here);
                assert!(essentials(&plain).len() >= 3, "{}: {:?}", here, essentials(&plain));
                assert_eq!(plain.code, zero.code, "{}", here);
                assert!(!lift_said(&plain) && !lift_said(&zero), "{}: {:?}", here, zero.line());
                for tail in ["", ".pbp", ".derived.cnf"] {
                    let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
                    assert_eq!(file(&a), file(&b), "{}: proof file {:?}", here, tail);
                }
            }
        }
        let (a, b) = (fx.path("a.drat"), fx.path("b.drat"));
        let none = shipped(&cnf, &a, &[]);
        let given = shipped(&cnf, &b, &["--structmatchlift=2"]);
        assert_eq!((essentials(&none), none.code), (essentials(&given), given.code), "{}, no option", what);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
            assert_eq!(file(&a), file(&b), "{}, no option: proof file {:?}", what, tail);
        }
        let zero = shipped(&cnf, &b, &["--structmatchlift=0"]);
        assert!(!lift_said(&zero), "{}, given 0: {:?}", what, zero.line());
    }
}

#[test]
fn where_the_step_hands_nothing_the_search_is_the_same() {
    // tight sets with no guard and, with option 2, no column clause: four on
    // four, two variables a chair, and the fifth guest (whose one guard,
    // "not 17", the tight sets of mode 2 hand already)
    let fx = Fixture::new("match-lift-nothing");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>, &str)> = Vec::new();
    let (v, c) = everyone_anywhere(4, 4);
    cases.push(("four on four".to_string(), v, c, "1"));
    let (v, c) = twice(4, 4);
    cases.push(("two variables a chair".to_string(), v, c, "2"));
    let (v, c) = with_a_unit();
    cases.push(("the fifth guest".to_string(), v, c, "2"));
    for (what, vars, clauses, mode) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some((fx.path("on.drat"), fx.path("off.drat")))] {
                let here = format!("{} (stock {}, proof {})", what, stock, proof.is_some());
                let (lon, loff) = match &proof {
                    Some((a, b)) => (with_proof(a), with_proof(b)),
                    None => (Limits::default(), Limits::default()),
                };
                let on = solve(&cnf, &args(&lift_options(mode, "2")), stock, lon);
                let off = solve(&cnf, &args(&tight_options(mode)), stock, loff);
                if on.line().is_none() || on.field("tight").is_empty() {
                    // (the shipped defaults: another pass answered first)
                    assert!(!stock, "{}: {:?}", here, on.line());
                    continue;
                }
                assert_eq!(on.field("tight"), off.field("tight"), "{}: {:?}", here, on.line());
                assert_eq!((on.number("lift_clauses"), on.number("lift_units"), on.number("lift_reads")), (0, 0, 0), "{}: {:?}", here, on.line());
                let own = on.number("lift_work");
                assert_eq!(on.number("tight_work"), off.number("tight_work") + own, "{}", here);
                assert_eq!(on.number("work"), off.number("work") + own, "{}", here);
                for name in ["tight_sets", "tight_rows", "tight_pairs", "tight_units", "tight_lines", "tight_rounds"] {
                    assert_eq!(on.field(name), off.field(name), "{}: {}", here, name);
                }
                assert_same_search(&on, &off, own, &here);
                assert_model(&on, clauses, &here);
                if let Some((a, b)) = &proof {
                    assert_eq!(handed(a), handed(b), "{}: the clauses handed", here);
                }
            }
        }
    }
    let random = fx.path("random.cnf");
    common::random_3sat(200, 4.2, 11, &random);
    for stock in [true, false] {
        let on = solve(&random, &args(&lift_options("2", "1")), stock, Limits::default());
        let off = solve(&random, &["--structmatch=1"], stock, Limits::default());
        assert_eq!(essentials(&on), essentials(&off), "random 3-SAT (stock {}): no pair clause, no matching, no tight sets", stock);
        assert!(!tight_said(&on) && !lift_said(&on), "{:?}", on.line());
    }
}

#[test]
fn the_work_limit_cuts_the_step_at_any_point() {
    // rphp_p14_r14 with the step's own limit from none to past its whole
    // work, in the option's unit (1,000 ticks): the step does at most its
    // limit; up to its whole work the run is cut (nothing refuted, what was
    // handed through the checker, and with nothing handed the search the
    // one without the tight sets), and from there on refuted with every
    // count of the run without a limit
    let fx = Fixture::new("match-lift-sweep");
    let cnf = fixture("rphp_p14_r14.cnf");
    let (_, clauses) = read_cnf(&cnf);
    let proof = fx.path("sweep.drat");
    let with = |more: &[String]| {
        let mut o = lift_options("1", "2");
        o.push("--conflicts=0".to_string());
        o.extend(more.iter().cloned());
        o
    };
    let free = solve(&cnf, &args(&with(&[])), true, with_proof(&proof));
    assert_eq!(free.field("tight"), "refuted", "{:?}", free.line());
    let fields = free.line().unwrap();
    let whole = free.number("lift_work");
    let base = free.number("work") - free.number("tight_work");
    assert!(whole >= 20_000, "a formula of {} ticks of the step is too small for this sweep", whole);
    let off = solve(&cnf, &["--structmatch=1", "--conflicts=0"], true, with_proof(&proof));
    let mut whole_from: Option<u64> = None;
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for limit in 0..=whole / 1000 + 2 {
        let o = solve(&cnf, &args(&with(&[format!("--structmatchliftticks={}", limit)])), true, with_proof(&proof));
        let here = format!("a limit of {}K (the step takes {})", limit, whole);
        let own = o.number("lift_work");
        assert!(own <= limit * 1000, "{}: it ran to {}", here, own);
        assert_eq!(o.number("work") - o.number("tight_work"), base, "{}: the pass's own steps", here);
        match o.field("tight").as_str() {
            "limit" => {
                assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                // (a cut at exactly the whole work in ticks can be right: the
                // limit counts whole ticks, the work its units)
                assert!(limit * 1000 <= whole, "{}: cut with room for all of it", here);
                assert_eq!(o.code, 0, "{}: no answer before the first conflict", here);
                let got = handed(&proof);
                if got.is_empty() {
                    assert_eq!(o.number("tight_sets"), 0, "{}", here);
                    assert_same_search(&o, &off, o.number("tight_work"), &here);
                } else {
                    assert_eq!((o.number("tight_sets"), o.number("lift_units")), (1, 14), "{}: {:?}", here, o.line());
                    assert_eq!(stream(&cnf, &proof), "ok", "{}", here);
                }
                *seen.entry(format!("limit where={} handed={}", o.field("tight_where"), got.len())).or_default() += 1;
            }
            status => {
                assert_eq!(status, "refuted", "{}: {:?}", here, o.line());
                assert_eq!(o.line().unwrap(), fields, "{}: every count of the whole run", here);
                assert_eq!(o.code, 20, "{}", here);
                whole_from.get_or_insert(limit);
                *seen.entry("refuted".to_string()).or_default() += 1;
            }
        }
    }
    eprintln!("the step's limit: {:?}", seen);
    let first = whole_from.expect("never the whole result");
    assert!(first * 1000 >= whole && (first - 1) * 1000 <= whole, "whole from {}K, the work is {}", first, whole);
    assert_eq!(gate(&cnf, &proof), "ok", "the last run's proof");
    // through the run's own limit (SAT_LIMIT_TICKS): the pass never passes
    // it, and a run that the limit cuts ends with no answer
    let all = free.number("work");
    let step = (whole / 23).max(1);
    let mut ticks = base;
    while ticks <= all + step {
        let o = solve(&cnf, &args(&with(&[])), true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
        let here = format!("a tick limit of {} (the pass takes {})", ticks, all);
        assert!(o.number("work") <= ticks, "{}: the pass ran to {}", here, o.number("work"));
        if ticks > all {
            assert_eq!(o.field("tight"), "refuted", "{}: {:?}", here, o.line());
        }
        match o.code {
            20 => {
                assert_eq!(o.field("tight"), "refuted", "{}: {:?}", here, o.line());
                assert_eq!(gate(&cnf, &proof), "ok", "{}", here);
            }
            0 => assert_ne!(o.field("tight"), "refuted", "{}: {:?}", here, o.line()),
            code => panic!("{}: exit code {}", here, code),
        }
        assert!(o.code != 10, "{}: a model of {} clauses", here, clauses.len());
        ticks += step;
    }
}

#[test]
fn short_of_memory_the_step_steps_aside() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // 40 guarded guests on 40 chairs: 31,200 pairs and 40 guards to hand,
    // then a read of the formula they shorten (a copy of the formula, its
    // lists by literal, and a trail). As with the tight sets, the stage's own
    // question before its first pass covers that room under a real limit;
    // the step's own refusals, one question after the other, are a unit test
    // (`every_question_to_the_memory_guard_answered_no_ends_the_tight_sets`).
    let fx = Fixture::new("match-lift-room");
    let (vars, clauses) = guarded(40);
    let cnf = fx.path("room.cnf");
    write_cnf(&cnf, vars, &clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    let options = lift_options("1", "2");
    for stock in [true, false] {
        let what = if stock { "the pass alone" } else { "the shipped defaults" };
        let free = solve(&cnf, &args(&options), stock, Limits::default());
        assert_eq!((free.field("tight").as_str(), free.number("lift_units"), free.code), ("handed", 40, 10), "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &args(&tight_options("1")), stock, under(bytes)), 10, &format!("{}, the step off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, &args(&options), stock, under(mb << 20));
            let here = format!("{}, a real limit of {} MB (the run without the step needs {})", what, mb, floor);
            mb += 1;
            if o.code != 10 {
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                assert!(
                    o.code == -1 && o.stderr.contains("memory allocation of") && step == "none" && mb - 1 < floor + floor / 8 + 1,
                    "{}: exit code {}, the allocator's step: {}; the pass's line {:?}; stderr:\n{}",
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
            assert_model(&o, &clauses, &here);
            let (status, tight) = (o.field("status"), o.field("tight"));
            assert!(matches!(tight.as_str(), "handed" | "no-room" | "stopped" | ""), "{}: {:?}", here, o.line());
            assert!(!tight.is_empty() || status != "none", "{}: {:?}", here, o.line());
            let full = tight == "handed" && o.number("lift_units") == 40;
            let key = if full {
                "handed".to_string()
            } else if !tight.is_empty() {
                format!("tight {} where={} lift_units={}", tight, o.field("tight_where"), o.field("lift_units"))
            } else {
                format!("pass {} where={}", status, o.field("where"))
            };
            *seen.entry(key).or_default() += 1;
            let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("no-room") || l.contains("status=short-of-room"));
            quiet = if full && !room { quiet + 1 } else { 0 };
        }
        eprintln!("{}: limits {} to {} MB, the run without the step needs {} MB; outcomes {:?}", what, start, mb - 1, floor, seen);
        let short: usize = seen.iter().filter(|(k, _)| k.contains("no-room")).map(|(_, n)| n).sum();
        assert!(seen.get("handed").copied().unwrap_or(0) > 0 && short > 0, "{}: both outcomes in the sweep: {:?}", what, seen);
    }
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // the room for the empty clause and its kept line is asked before the
    // proof's first line: under real limits a run answers, the proof
    // through the gate, or dies while no step runs (tests/common/emptyroom.rs)
    let fx = Fixture::new("match-room-empty");
    let (vars, clauses) = twice(6, 5);
    let cnf = fx.path("twice.cnf");
    write_cnf(&cnf, vars, &clauses);
    common::emptyroom::sweep(&fx, "matching", &cnf, &["--structmatch=1"], &["c structmatch status=refuted"]);
}
