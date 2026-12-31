//! The pairing pass (bead SAT-playground-d96.17, src/structpair.rs,
//! `--structpair`, on by default since 2026-12-05): groups "exactly one of these" read off
//! the formula by unit propagation; when some of them use every variable an
//! even number of times and ask for an odd number of ones, the formula is
//! refuted before the search, with a proof in the stage's VeriPB file.
//!
//! The toys are the ones `tools/pair_parity.py toy` writes: "pair up n
//! points, every two may pair", with "at most one" written as plain
//! two-literal clauses (`direct`) or with helper variables (`counter`).
//! `dump_the_toys` (ignored) writes them to a folder so they can be compared
//! with the tool's, byte for byte.
//!
//! What must hold: an odd number of points is refuted with a proof the gate
//! accepts, as written and in renamed copies; an even number is left to the
//! search, and the search is then the one without the pass, step for step
//! (the work clock higher by the pass's own work and by nothing else); the
//! work limit cuts the pass at any point without harm; short of memory the
//! pass steps aside; a proof that cannot be written is no refutation.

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

/// `tools/pair_parity.py toy KIND N`: a variable for every two of n points,
/// every point in exactly one pair. No model when n is odd.
fn toy(counter: bool, n: usize) -> (usize, Vec<Vec<i64>>) {
    let mut var: BTreeMap<(usize, usize), i64> = BTreeMap::new();
    for i in 0..n {
        for j in i + 1..n {
            let next = var.len() as i64 + 1;
            var.insert((i, j), next);
        }
    }
    let mut nv = var.len();
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for i in 0..n {
        let star: Vec<i64> = (0..n).filter(|&j| j != i).map(|j| var[&(i.min(j), i.max(j))]).collect();
        clauses.push(star.clone());
        if !counter {
            for a in 0..star.len() {
                for b in a + 1..star.len() {
                    clauses.push(vec![-star[a], -star[b]]);
                }
            }
        } else if star.len() > 1 {
            // s[k]: one of the first k + 1 is true
            let s: Vec<i64> = (0..star.len() - 1).map(|k| (nv + 1 + k) as i64).collect();
            nv += star.len() - 1;
            for k in 0..star.len() - 1 {
                clauses.push(vec![-star[k], s[k]]);
                if k > 0 {
                    clauses.push(vec![-s[k - 1], s[k]]);
                    clauses.push(vec![-star[k], -s[k - 1]]);
                }
            }
            clauses.push(vec![-star[star.len() - 1], -s[s.len() - 1]]);
        }
    }
    (nv, clauses)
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
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structpair "))?;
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
/// The pass is off unless `options` turn it on, in both kinds of run: the
/// stock list names `--structpair=0`, and a run with the shipped defaults
/// is given it here (the pass is on by default since 2026-12-05, and these
/// tests compare a run with the pass to the same run without it). The later
/// option wins. `the_pass_is_on_by_default` runs the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.arg("--structpair=0");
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

fn kind(counter: bool) -> &'static str {
    if counter {
        "counter"
    } else {
        "direct"
    }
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
fn odd_toys_are_refuted_with_a_checked_proof_and_even_ones_are_left_alone() {
    let fx = Fixture::new("pair-toys");
    for counter in [false, true] {
        for n in 3..=9usize {
            let what = format!("{} {}", kind(counter), n);
            let (vars, clauses) = toy(counter, n);
            let cnf = fx.path(&format!("{}{}.cnf", kind(counter), n));
            write_cnf(&cnf, vars, &clauses);
            let proof = fx.path(&format!("{}{}.drat", kind(counter), n));
            let o = solve(&cnf, &["--structpair=1"], true, with_proof(&proof));
            assert_eq!(o.number("vars") as usize, vars, "{}", what);
            assert_eq!(o.number("clauses") as usize, clauses.len(), "{}", what);
            if n == 3 {
                // every pair fails as a literal by itself: that is not this
                // pass's argument, and the search answers
                assert_eq!(o.field("status"), "root-conflict", "{}: {:?}", what, o.line());
                assert_eq!(o.answer(), "UNSATISFIABLE", "{}", what);
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: the pass wrote a proof", what);
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the search's own proof", what);
            } else if n % 2 == 1 {
                assert_refuted(&o, &cnf, &proof, &what);
                // n points, each in one group of n - 1 pairs
                assert_eq!(o.number("picked") as usize, n, "{}", what);
                assert_eq!(o.field("picked_sizes"), format!("{}-{}", n - 1, n - 1), "{}", what);
                // the tool's proof has four lines more: its heading and its end
                let lines = n * (1 + (n - 1) * (n - 2) / 2 + (n - 3)) + 4;
                assert_eq!(o.number("proof_lines") as usize, lines, "{}", what);
                let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
                assert_eq!(pbp.lines().count(), lines + 4, "{}: the lines in the file", what);
                assert_eq!(o.number("work"), o.workclock()["work"], "{}: the pass's work is the run's", what);
            } else {
                assert_eq!(o.field("status"), "none", "{}: {:?}", what, o.line());
                assert_model(&o, &clauses, &what);
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: the pass derived something", what);
                assert!(!o.stdout.contains("derived clause"), "{}:\n{}", what, o.stdout);
            }
            // with the shipped defaults around it: the same answer, a line,
            // and whatever refuted it is accepted by the gate
            let proof = fx.path(&format!("{}{}.shipped.drat", kind(counter), n));
            let o = solve(&cnf, &["--structpair=1"], false, with_proof(&proof));
            assert!(o.line().is_some(), "{}: no line with the shipped defaults", what);
            if n % 2 == 1 {
                assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, the shipped defaults", what);
                assert_eq!(gate(&cnf, &proof), "ok", "{}, the shipped defaults: {:?}", what, o.line());
                let status = o.field("status");
                assert!(matches!(status.as_str(), "refuted" | "root-conflict" | "skipped"), "{}, the shipped defaults: {:?}", what, o.line());
            } else {
                assert_eq!(o.field("status"), "none", "{}, the shipped defaults: {:?}", what, o.line());
                assert_model(&o, &clauses, &what);
            }
            // off: no line
            let off = solve(&cnf, &[], true, Limits::default());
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
fn the_pass_is_on_by_default() {
    // (since 2026-12-05, the owner's call after the run on both tracks; bead
    // SAT-playground-d96.17.1)  With no option at all the pass runs: an odd
    // toy is refuted by it, with the answer, the pass's line, the work and
    // the proof files of a run that is given --structpair=1, and the gate
    // accepts the proof; an even toy gets its line and a model, and the
    // search is the one of a run with --structpair=0 with the clock higher
    // by the pass's own work. With --structpair=0 there is no line.
    let fx = Fixture::new("pair-default");
    let told = |o: &Outcome| -> Vec<String> {
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structpair ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    for counter in [false, true] {
        for n in [6usize, 7, 9] {
            let what = format!("{} {}, no option", kind(counter), n);
            let (vars, clauses) = toy(counter, n);
            let cnf = fx.path(&format!("{}{}.cnf", kind(counter), n));
            write_cnf(&cnf, vars, &clauses);
            let (plain, given, off) = (fx.path(&format!("{}{}.plain.drat", kind(counter), n)), fx.path(&format!("{}{}.given.drat", kind(counter), n)), fx.path(&format!("{}{}.off.drat", kind(counter), n)));
            let a = shipped(&cnf, &plain, &[]);
            let b = shipped(&cnf, &given, &["--structpair=1"]);
            let c = shipped(&cnf, &off, &["--structpair=0"]);
            assert!(a.line().is_some(), "{}: no line of the pass", what);
            assert!(c.line().is_none(), "{}: a line with --structpair=0", what);
            assert_eq!(told(&a), told(&b), "{}", what);
            for tail in ["", ".pbp", ".derived.cnf"] {
                let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
                assert!(!tail.is_empty() || file(&plain).is_some(), "{}: no proof file", what);
                assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
            }
            if n % 2 == 1 {
                assert_refuted(&a, &cnf, &plain, &what);
                assert_eq!(c.answer(), "UNSATISFIABLE", "{}: the run with the pass off", what);
            } else {
                assert_eq!(a.field("status"), "none", "{}: {:?}", what, a.line());
                assert_model(&a, &clauses, &what);
                assert_same_search(&a, &c, a.number("work"), &what);
            }
        }
    }
}

#[test]
fn renamed_copies_come_out_the_same() {
    let fx = Fixture::new("pair-renamed");
    for counter in [false, true] {
        for n in [4usize, 5, 6, 7, 9] {
            let (vars, clauses) = toy(counter, n);
            for seed in 1..=4u64 {
                let what = format!("{} {} in dress {}", kind(counter), n, seed);
                let dressed = shuffled(vars, &clauses, seed);
                let cnf = fx.path("dressed.cnf");
                write_cnf(&cnf, vars, &dressed);
                let proof = fx.path("dressed.drat");
                let o = solve(&cnf, &["--structpair=1"], true, with_proof(&proof));
                if n % 2 == 1 {
                    // (the picked groups can be another mix that adds up the
                    // same way, and with flipped variables even their number
                    // can be even: what is odd is the number of ones asked for)
                    assert_refuted(&o, &cnf, &proof, &what);
                    assert!(o.number("picked") >= 2, "{}: {:?}", what, o.line());
                } else {
                    assert_eq!(o.field("status"), "none", "{}: {:?}", what, o.line());
                    assert_model(&o, &dressed, &what);
                }
            }
        }
    }
}

#[test]
fn an_untidy_file_is_read_as_the_stage_reads_it() {
    // A clause with x and not x (it says nothing), a literal written twice,
    // a clause that is there twice, comment lines, and a heading that
    // declares more variables than the formula uses. The proof names the
    // file's clauses by number, every clause counted: it must still pass.
    let fx = Fixture::new("pair-untidy");
    let (vars, clauses) = toy(false, 7);
    let tidy = fx.path("tidy.cnf");
    write_cnf(&tidy, vars, &clauses);
    let proof = fx.path("tidy.drat");
    let t = solve(&tidy, &["--structpair=1"], true, with_proof(&proof));
    assert_refuted(&t, &tidy, &proof, "the tidy toy");
    let mut text = format!("c seven points\np cnf {} {}\n", vars + 3, clauses.len() + 3);
    for (i, c) in clauses.iter().enumerate() {
        let mut lits: Vec<String> = c.iter().map(|l| l.to_string()).collect();
        if i == 0 {
            lits.insert(1, lits[0].clone()); // the first literal twice
            text.push_str("5 -5 6 0\nc a clause that says nothing\n");
        }
        text.push_str(&format!("{} 0\n", lits.join(" ")));
        if i == 3 || i == 40 {
            text.push_str(&format!("{} 0\n", lits.join(" "))); // once more
        }
    }
    let untidy = fx.path("untidy.cnf");
    fs::write(&untidy, text).unwrap();
    let proof = fx.path("untidy.drat");
    let u = solve(&untidy, &["--structpair=1"], true, with_proof(&proof));
    assert_refuted(&u, &untidy, &proof, "the untidy toy");
    assert_eq!(u.number("clauses") as usize, clauses.len() + 3, "every clause of the file is counted");
    assert_eq!(u.number("vars") as usize, vars, "the variables the formula uses");
    for name in ["root_units", "rounds", "failed", "exclusions", "groups", "largest_group", "picked", "picked_sizes", "proof_lines"] {
        assert_eq!(u.field(name), t.field(name), "{}", name);
    }
    // and with the shipped defaults around it
    let u = solve(&untidy, &["--structpair=1"], false, with_proof(&proof));
    assert_eq!((u.answer(), u.code), ("UNSATISFIABLE", 20));
    assert_eq!(gate(&untidy, &proof), "ok", "{:?}", u.line());
}

#[test]
fn a_tampered_proof_fails_the_gate() {
    let fx = Fixture::new("pair-tamper");
    let (vars, clauses) = toy(true, 7);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let o = solve(&cnf, &["--structpair=1"], true, with_proof(&proof));
    assert_refuted(&o, &cnf, &proof, "seven points");
    let pbp = fx.path("toy.drat.pbp");
    let text = fs::read_to_string(&pbp).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    // the two sums are the two lines before the last addition (which the
    // empty clause and the stage's three closing lines follow): with one
    // group left out of both, nothing adds up to a contradiction and the
    // checker must say so
    let sums = [lines.len() - 7, lines.len() - 6];
    for &i in &sums {
        assert!(lines[i].starts_with("pol ") && lines[i].ends_with(" 2 d ;") && lines[i].split_whitespace().count() == 7 + 6 + 4, "a sum over seven groups: {}", lines[i]);
    }
    assert!(lines[lines.len() - 5].starts_with("pol ") && lines[lines.len() - 5].ends_with(" + ;"), "{}", lines[lines.len() - 5]);
    let mut tampered: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    for &i in &sums {
        // "pol a b + c + ... g + 2 d ;": drop the last "g +"
        let terms: Vec<&str> = lines[i].split_whitespace().collect();
        let keep = terms.len() - 5;
        tampered[i] = format!("{} 2 d ;", terms[..keep].join(" "));
    }
    fs::write(&pbp, tampered.join("\n") + "\n").unwrap();
    let verdict = gate(&cnf, &proof);
    assert!(verdict.starts_with("FAIL"), "one group left out of both sums: {}", verdict);
    // and a proof without its last two steps concludes nothing. (The last
    // addition is itself "0 >= 1", so the line after it, the empty clause,
    // can be left out alone and the checker still accepts: both go.)
    let n = lines.len();
    let cut: String = lines.iter().enumerate().filter(|(i, _)| *i != n - 5 && *i != n - 4).map(|(_, l)| format!("{}\n", l)).collect();
    assert_eq!(lines[n - 4], "rup >= 1 ;");
    fs::write(&pbp, cut).unwrap();
    let verdict = gate(&cnf, &proof);
    assert!(verdict.starts_with("FAIL"), "the last addition and the empty clause left out: {}", verdict);
    // the proof as written passes again
    fs::write(&pbp, &text).unwrap();
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("pair-sweep");
    for (counter, n) in [(true, 9usize), (false, 9), (true, 6)] {
        let what = format!("{} {}", kind(counter), n);
        let (vars, clauses) = toy(counter, n);
        let cnf = fx.path(&format!("{}{}.cnf", kind(counter), n));
        write_cnf(&cnf, vars, &clauses);
        let proof = fx.path("sweep.drat");
        let free = solve(&cnf, &["--structpair=1"], true, with_proof(&proof));
        let whole = if n % 2 == 1 { "refuted" } else { "none" };
        assert_eq!(free.field("status"), whole, "{}", what);
        let full = free.number("work");
        let fields = free.line().unwrap();
        // every limit from none to past the pass's whole work, in the
        // option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let mut whole_from: Option<u64> = None;
        for limit in 0..=top {
            let o = solve(&cnf, &["--structpair=1", &format!("--structpairticks={}", limit)], true, with_proof(&proof));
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
                    if n % 2 == 1 {
                        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}", here);
                        assert!(o.workclock()["conflicts"] > 0, "{}: the search did not run", here);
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
            let o = solve(&cnf, &["--structpair=1"], true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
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
                assert!(o.code != 20 || n % 2 == 1, "{}: a refutation of a formula with a model", here);
            }
            ticks += step;
        }
    }
}

#[test]
fn a_decline_is_the_same_search() {
    let fx = Fixture::new("pair-declined");
    let mut cases: Vec<(String, usize, Vec<Vec<i64>>, &str)> = Vec::new();
    for counter in [false, true] {
        for n in [4usize, 6, 8] {
            let (vars, clauses) = toy(counter, n);
            cases.push((format!("{} {}", kind(counter), n), vars, clauses, "none"));
        }
        // failed literals alone refute three points: the pass steps aside
        let (vars, clauses) = toy(counter, 3);
        cases.push((format!("{} 3", kind(counter)), vars, clauses, "root-conflict"));
    }
    // a formula with a model that the search needs conflicts for: an even
    // matching toy, each "exactly one" hidden behind a second copy in other
    // variables that an equality chain ties to the first
    let (vars, clauses) = toy(true, 8);
    let mut two = clauses.clone();
    two.extend(clauses.iter().map(|c| c.iter().map(|&l| l + l.signum() * vars as i64).collect::<Vec<i64>>()));
    cases.push(("two copies of counter 8".to_string(), 2 * vars, two, "none"));
    for (what, vars, clauses, status) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} ({}, {})", what, if stock { "the pass alone" } else { "the shipped defaults" }, if proof.is_some() { "with a proof file" } else { "no proof file" });
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                // (`structexcl`, on by default since 2026-12-23, probes literals
                // too and refutes three points in the stage, and so do the units
                // of the tight sets' column clauses, `structmatchlift`, on by
                // default since 2026-12-28: off for them, and the cancellation
                // pass, on by default since the same day, with them, so that
                // the solver behind the stage is what is compared; on the direct
                // toy the parity pass refutes first and the pass is skipped,
                // below)
                let extra: &[&str] = if !stock && *status == "root-conflict" { &["--structexcl=0", "--structmatchlift=0", "--structcancel=0"] } else { &[] };
                let on = solve(&cnf, &[extra, &["--structpair=1"]].concat(), stock, limits);
                let off = solve(&cnf, extra, stock, limits);
                assert!(off.line().is_none(), "{}", here);
                if !stock && on.field("status") == "skipped" {
                    // another pass of the shipped defaults refuted it first
                    assert_eq!(on.field("where"), "refuted-before", "{}: {:?}", here, on.line());
                    assert_same_search(&on, &off, 0, &here);
                    continue;
                }
                assert_eq!(on.field("status"), *status, "{}: {:?}", here, on.line());
                let work = on.number("work");
                assert!(work > 0, "{}: the pass's work is counted", here);
                assert_same_search(&on, &off, work, &here);
                if on.code == 10 {
                    assert_model(&on, clauses, &here);
                }
                // cut at half its work: still the same search
                let half = format!("--structpairticks={}", work / 2000);
                let cut = solve(&cnf, &[extra, &["--structpair=1", half.as_str()]].concat(), stock, limits);
                if work >= 2000 {
                    assert_eq!(cut.field("status"), "limit", "{}: {:?}", here, cut.line());
                }
                assert_same_search(&cut, &off, cut.number("work"), &format!("{}, cut", here));
            }
        }
    }
    // other kinds of formula: nothing found, the search untouched
    let php = fx.path("php.cnf");
    common::php(7, &php);
    let random = fx.path("random.cnf");
    common::random_3sat(200, 4.2, 11, &random);
    for cnf in [&php, &random] {
        for stock in [true, false] {
            let on = solve(cnf, &["--structpair=1"], stock, Limits::default());
            let off = solve(cnf, &[], stock, Limits::default());
            let here = format!("{} (stock {})", cnf.display(), stock);
            let status = on.field("status");
            assert!(matches!(status.as_str(), "none" | "skipped"), "{}: {:?}", here, on.line());
            let work = if status == "none" { on.number("work") } else { 0 };
            assert_same_search(&on, &off, work, &here);
        }
    }
}

#[test]
fn where_the_stage_does_not_run_the_pass_says_so_and_stays_out() {
    let fx = Fixture::new("pair-off");
    let (vars, clauses) = toy(true, 7);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let with = with_proof(&proof);
    let stdout = Limits { proof: Some("-"), ..Limits::default() };
    // (the options beside --structpair=1, the limits, and the line)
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
            let mut options: Vec<&str> = vec!["--structpair=1"];
            options.extend_from_slice(extra);
            let on = solve(&cnf, &options, stock, limits);
            let off = solve(&cnf, extra, stock, limits);
            assert!(on.stdout.lines().any(|l| l == format!("c structpair {}", line)), "{}: wanted {}, got {:?}", here, line, on.line());
            assert_eq!((on.answer(), on.code), ("UNSATISFIABLE", 20), "{}", here);
            // the search is the one without the pass, to the tick (the
            // proof on stdout holds the search's own lines: the same)
            assert_same_search(&on, &off, 0, &here);
        }
    }
    // another pass that refutes first keeps its refutation
    let php = fx.path("php.cnf");
    common::php(7, &php);
    let o = solve(&php, &["--structpair=1"], false, with);
    assert!(o.stdout.lines().any(|l| l == "c structpair status=skipped where=refuted-before"), "{:?}\n{}", o.line(), o.stdout);
    assert_eq!(gate(&php, &proof), "ok");
}

#[test]
fn with_no_proof_file_asked_the_pass_refutes_by_its_own_check() {
    // as the other passes of the stage do: a run without a proof argument
    // has no file to write, and the pass's own check of every clause of its
    // argument is the whole check
    let fx = Fixture::new("pair-no-proof");
    for counter in [false, true] {
        let (vars, clauses) = toy(counter, 7);
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let o = solve(&cnf, &["--structpair=1"], true, Limits::default());
        assert_eq!((o.field("status"), o.field("proof_lines")), ("refuted".to_string(), "0".to_string()), "{:?}", o.line());
        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20));
        // the same counts as with a proof file, and the same work: the
        // proof is paid for whether it is written or not, so the pass's
        // verdict at a limit cannot depend on a proof being asked for
        let proof = fx.path("toy.drat");
        let p = solve(&cnf, &["--structpair=1"], true, with_proof(&proof));
        for name in ["root_units", "rounds", "failed", "exclusions", "demands", "groups", "largest_group", "picked", "picked_sizes", "watched"] {
            assert_eq!(o.field(name), p.field(name), "{}", name);
        }
        assert_eq!(o.number("work"), p.number("work"));
    }
}

#[test]
fn a_proof_that_cannot_be_written_is_no_refutation() {
    // The run may write 2,000 bytes to a file and no more; the pass's lines
    // for seven points are 5,000. The pass finds its contradiction, the
    // write fails, and nothing is claimed: the stage removes its files, and
    // the search (stopped here before its first conflict) has the say.
    let fx = Fixture::new("pair-full");
    let (vars, clauses) = toy(false, 7);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    let whole = solve(&cnf, &["--structpair=1", "--conflicts=0"], true, with_proof(&proof));
    assert_eq!(whole.field("status"), "refuted", "the test needs the refutation: {:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 4000);
    let limits = Limits { file_size: Some(2000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &["--structpair=1", "--conflicts=0"], true, limits);
    assert_eq!((o.field("status"), o.field("where")), ("proof-failed".to_string(), "proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    assert_ne!(o.answer(), "UNSATISFIABLE", "an answer without its proof:\n{}", o.stdout);
    assert_eq!(o.code, 0, "the search was stopped before its first conflict:\n{}\n{}", o.stdout, o.stderr);
    assert!(!o.stdout.contains("derived clause"), "something derived:\n{}", o.stdout);
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
    // the counts up to the proof are the whole run's
    for name in ["groups", "exclusions", "watched"] {
        assert_eq!(o.field(name), whole.field(name), "{}", name);
    }
}

#[test]
fn the_same_run_gives_the_same_line_every_time() {
    let fx = Fixture::new("pair-again");
    let (vars, clauses) = toy(true, 9);
    let dressed = shuffled(vars, &clauses, 3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &dressed);
    let first = solve(&cnf, &["--structpair=1"], false, Limits::default());
    assert!(first.line().is_some());
    for _ in 0..3 {
        let again = solve(&cnf, &["--structpair=1"], false, Limits::default());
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

/// x1 -> x2 -> ... -> xm. Each of the 2 m literals makes propagation set
/// about half of the others, so the pass's lists of "what follows from a
/// literal" hold m * m entries where the formula has m clauses: memory that
/// grows with what the pass finds, not with the formula. Nothing pairs up.
fn chain(m: usize) -> (usize, Vec<Vec<i64>>) {
    (m, (1..m as i64).map(|i| vec![-i, i + 1]).collect())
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
/// outcomes must be seen, and with `own` a "no" to one of the pass's own
/// questions (not the stage's).
fn sweep_limits(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], whole: &str, has_model: bool, own: bool) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let right = if has_model { 10 } else { 20 };
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    for stock in [true, false] {
        let what = format!("{} ({})", name, if stock { "the pass alone" } else { "the shipped defaults" });
        let free = solve(&cnf, &["--structpair=1"], stock, Limits::default());
        assert_eq!((free.field("status").as_str(), free.code), (whole, right), "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &[], stock, under(bytes)), right, &format!("{}, the pass off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, &["--structpair=1"], stock, under(mb << 20));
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
        if own {
            let own_refusals: usize = seen.iter().filter(|(k, _)| k.starts_with("no-room") && !k.ends_with("where=stage") && !k.ends_with("where=buffer")).map(|(_, n)| n).sum();
            assert!(own_refusals > 0, "{}: no limit where the pass itself was refused memory: {:?}", what, seen);
        }
    }
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("pair-room");
    // lists that grow with what the pass finds: 1,500 clauses, and 2.25
    // million entries of "what follows" (27 MB in three lists)
    let (vars, clauses) = chain(1500);
    sweep_limits(&fx, "chain", vars, &clauses, "none", true, true);
}

#[test]
fn large_tables_of_the_formula_s_size_are_asked_for_first() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("pair-room-tables");
    // tables that come from the formula's size: nine points, and one more
    // clause over two variables numbered 120,000 higher (19 MB of tables
    // for a formula of 190 clauses)
    let (vars, mut clauses) = toy(true, 9);
    clauses.push(vec![vars as i64 + 120_000, vars as i64 + 120_001]);
    sweep_limits(&fx, "high", vars + 120_001, &clauses, "refuted", false, false);
}

/// Not a test: writes the toys to the folder named by SAT_PAIR_TOYS, for a
/// byte-for-byte comparison with `tools/pair_parity.py toy`.
#[test]
#[ignore]
fn dump_the_toys() {
    let Ok(dir) = std::env::var("SAT_PAIR_TOYS") else { return };
    for counter in [false, true] {
        for n in 3..=9 {
            let (vars, clauses) = toy(counter, n);
            write_cnf(&Path::new(&dir).join(format!("{}{}.cnf", kind(counter), n)), vars, &clauses);
        }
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
    let fx = Fixture::new("pair-room-empty");
    let (vars, clauses) = toy(false, 5);
    let cnf = fx.path("toy5.cnf");
    write_cnf(&cnf, vars, &clauses);
    common::emptyroom::sweep(&fx, "pairing", &cnf, &["--structpair=1"], &["c structpair status=refuted"]);
}
