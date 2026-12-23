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
/// the runs that are meant to be without the pass. The later option wins.
/// `the_pass_is_on_by_default` runs the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.args(["--structmatch=0", "--structexcl=0"]);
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
            assert_same_search(&a, &c, a.number("work"), &what);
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
                    assert!(limit * 1000 < full, "{}: cut with room for all of it", here);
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
