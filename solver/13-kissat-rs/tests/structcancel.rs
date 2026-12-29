//! The cancellation pass derives only the empty clause. Run it alone in
//! the structure stage unless a test asks for the shipped defaults.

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

fn shuffled(vars: usize, clauses: &[Vec<i64>], seed: u64, flip: bool) -> Vec<Vec<i64>> {
    let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(0x1234_5678_9abc_def1);
    let mut next = move |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % below
    };
    let mut perm: Vec<i64> = (1..=vars as i64).collect();
    for i in (1..vars).rev() {
        perm.swap(i, next(i + 1));
    }
    let sign: Vec<i64> = (0..vars).map(|i| if flip && perm[i] % 2 == 0 { -1 } else { 1 }).collect();
    let mut out: Vec<Vec<i64>> = clauses
        .iter()
        .map(|c| {
            let mut d: Vec<i64> = c
                .iter()
                .map(|&l| perm[l.unsigned_abs() as usize - 1] * sign[l.unsigned_abs() as usize - 1] * l.signum())
                .collect();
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
    /// The fields of the pass's `c structcancel` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structcancel "))?;
        Some(
            l.split_whitespace()
                .filter_map(|kv| kv.split_once('='))
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
        )
    }
    fn field(&self, name: &str) -> String {
        self.line().and_then(|m| m.get(name).cloned()).unwrap_or_default()
    }
    fn number(&self, name: &str) -> u64 {
        self.field(name).parse().unwrap_or_else(|_| panic!("no number {} in {:?}", name, self.line()))
    }
    fn workclock(&self) -> BTreeMap<String, u64> {
        let l = self
            .stdout
            .lines()
            .rev()
            .find_map(|l| l.strip_prefix("c workclock "))
            .unwrap_or_else(|| panic!("no workclock line:\n{}\n{}", self.stdout, self.stderr));
        l.split_whitespace()
            .filter_map(|kv| kv.split_once('='))
            .map(|(k, v)| (k.to_string(), v.parse().unwrap()))
            .collect()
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

/// Run the solver. `stock`: the structure passes and engines of the shipped
/// defaults off (the pass alone in the stage, once a test turns it on).
///
/// The pass is off unless `options` turn it on: the stock list names it, and
/// a run with the shipped defaults is given `--structcancel=0` here (the pass
/// is on by default since 2026-12-28, and these tests compare a run with the
/// pass to the same run without it). The later option wins.
/// `the_pass_is_on_by_default` runs the binary with no option.
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    } else {
        cmd.arg(OFF);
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
                    let r = libc::rlimit {
                        rlim_cur: bytes as libc::rlim_t,
                        rlim_max: bytes as libc::rlim_t,
                    };
                    if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
                if let Some(bytes) = file_size {
                    // a write past the limit fails with an error instead of
                    // ending the process with a signal
                    libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                    let r = libc::rlimit {
                        rlim_cur: bytes as libc::rlim_t,
                        rlim_max: bytes as libc::rlim_t,
                    };
                    if libc::setrlimit(libc::RLIMIT_FSIZE, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
                Ok(())
            });
        }
    }
    let out = cmd.output().expect("run sat-solver");
    Outcome {
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        code: out.status.code().unwrap_or(-1),
    }
}

fn with_proof(proof: &Path) -> Limits<'_> {
    Limits {
        proof: Some(proof.to_str().unwrap()),
        ..Limits::default()
    }
}

/// The repository's proof gate on an UNSATISFIABLE answer: "ok" or why not.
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

/// The run answered "satisfiable" and its model satisfies every clause.
fn assert_model(o: &Outcome, clauses: &[Vec<i64>], what: &str) {
    assert_eq!(
        o.code,
        10,
        "{}: exit code; stdout:\n{}\nstderr:\n{}",
        what,
        o.stdout
            .lines()
            .filter(|l| l.starts_with("c struct") || l.starts_with("s "))
            .collect::<Vec<_>>()
            .join("\n"),
        o.stderr
    );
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
        assert!(
            c.iter().any(|&y| truth.get(&y.abs()).copied() == Some(y > 0)),
            "{}: the model leaves the clause {:?} false",
            what,
            c
        );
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
        assert_eq!(
            a.get(k).copied(),
            Some(v + add),
            "{}: work-clock field {} (the pass's own work is {})",
            what,
            k,
            extra
        );
    }
    assert_eq!(a.len(), b.len(), "{}: the work-clock lines have other fields", what);
}

const ON: &str = "--structcancel=1";
const OFF: &str = "--structcancel=0";

fn toy() -> Vec<Vec<i64>> {
    vec![vec![1, 2], vec![-1, -4], vec![-1, 3], vec![-4, 3], vec![-2, -3], vec![-2, 4], vec![-3, 4]]
}

fn example(m: usize) -> (usize, Vec<Vec<i64>>) {
    if m == 2 {
        return (4, toy());
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/php{m}e{m}.cnf"));
    let text = fs::read_to_string(path).unwrap();
    let clauses = text
        .lines()
        .skip(1)
        .map(|line| {
            let mut ls: Vec<i64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
            assert_eq!(ls.pop(), Some(0));
            ls
        })
        .collect();
    (m * (m + 1), clauses)
}

fn refuted(o: &Outcome, cnf: &Path, proof: &Path) {
    assert_eq!(o.field("status"), "refuted", "{:?} {}", o.line(), o.stderr);
    assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20));
    let wc = o.workclock();
    assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0));
    let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
    assert!(pbp.contains("rup >= 1 :") && pbp.contains("del id ") && pbp.contains("conclusion UNSAT"));
    assert_eq!(gate(cnf, proof), "ok");
}

#[test]
fn cancellation_on_originals_and_renamed_copies() {
    let fx = Fixture::new("cancel-targets");
    let cnf = fx.path("target.cnf");
    let proof = fx.path("target.drat");
    for m in [2, 12, 14] {
        let (n, cs) = example(m);
        for seed in 0..=6 {
            let copy = if seed == 0 { cs.clone() } else { shuffled(n, &cs, seed, seed % 2 == 0) };
            write_cnf(&cnf, n, &copy);
            let o = solve(&cnf, &[ON, "--conflicts=0"], true, with_proof(&proof));
            refuted(&o, &cnf, &proof);
            assert_eq!(o.number("forced"), m as u64);
            if m != 2 {
                assert_eq!(o.number("kept"), m as u64);
                let both = solve(&cnf, &[ON, "--conflicts=0"], false, with_proof(&proof));
                refuted(&both, &cnf, &proof);
            }
            let no_file = solve(&cnf, &[ON, "--conflicts=0"], true, Limits::default());
            assert_eq!(no_file.line(), o.line());
            assert_eq!(no_file.code, 20);
        }
    }
}

#[test]
fn each_damaged_premise_has_a_model() {
    let fx = Fixture::new("cancel-damage");
    let cnf = fx.path("sat.cnf");
    let proof = fx.path("sat.drat");
    for m in [2, 12, 14] {
        let (n, cs) = example(m);
        for kind in 0..3 {
            let mut copy = cs.clone();
            match kind {
                0 => {
                    copy.remove(1);
                }
                1 => {
                    let i = if m == 2 { 2 } else { 1 + m * m * (m - 1) / 2 };
                    copy.remove(i);
                }
                _ => copy[0].push(n as i64 + 1),
            }
            write_cnf(&cnf, n + (kind == 2) as usize, &copy);
            let o = solve(&cnf, &[ON, "--conflicts=20000"], true, with_proof(&proof));
            let here = format!("clique size {m} change {kind}");
            assert_eq!(o.field("status"), "none", "{here} {:?}", o.line());
            assert_model(&o, &copy, &here);
        }
    }
}

#[test]
fn without_the_required_clause_the_sum_only_forces_literals() {
    let fx = Fixture::new("cancel-shape");
    let cnf = fx.path("sat.cnf");
    let cs = &toy()[1..];
    write_cnf(&cnf, 4, cs);
    for stock in [true, false] {
        let on = solve(&cnf, &[ON], stock, Limits::default());
        let off = solve(&cnf, &[OFF], stock, Limits::default());
        assert_model(&on, cs, "without (s or t)");
        assert_eq!(on.field("status"), "none", "{:?}", on.line());
        assert_eq!(on.number("forced"), 2);
        assert_same_search(&on, &off, on.number("work"), "without (s or t)");
    }
}

#[test]
fn either_sign_of_one_variable_is_impossible() {
    let fx = Fixture::new("cancel-signs");
    let cnf = fx.path("both.cnf");
    let proof = fx.path("both.drat");
    // One copy forces s false and another forces its negation false.
    let mut cs = toy()[1..].to_vec();
    cs.extend([vec![1, -7], vec![1, 6], vec![-7, 6], vec![-5, -6], vec![-5, 7], vec![-6, 7]]);
    write_cnf(&cnf, 7, &cs);
    let o = solve(&cnf, &[ON], true, with_proof(&proof));
    refuted(&o, &cnf, &proof);
    assert_eq!(o.number("both"), 1);
    // Count every positive balance, including those after the first
    // conflicting variable. Here they are 1, -1, 2, -3, 4, 5, -6 and 7.
    assert_eq!(o.number("forced"), 8);
}

#[test]
fn identical_clauses_and_tautologies_keep_their_input_numbers() {
    let fx = Fixture::new("cancel-extra");
    let cnf = fx.path("extra.cnf");
    let proof = fx.path("extra.drat");
    let mut cs = vec![vec![-1, 1], vec![-4, -4, 3], vec![3, -4]];
    cs.extend(toy());
    write_cnf(&cnf, 4, &cs);
    let o = solve(&cnf, &[ON], true, with_proof(&proof));
    refuted(&o, &cnf, &proof);
    // Keep only the repeated-literal version of the implication.
    cs.retain(|c| c != &[-4, 3] && c != &[3, -4]);
    write_cnf(&cnf, 4, &cs);
    let o = solve(&cnf, &[ON], true, with_proof(&proof));
    assert_eq!(o.field("status"), "none");
    assert_eq!(o.code, 20);
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn every_thousand_tick_limit_and_the_last_fraction_of_a_tick() {
    let fx = Fixture::new("cancel-limit");
    let cnf = fx.path("limit.cnf");
    let proof = fx.path("limit.drat");
    let (n, cs) = example(14);
    write_cnf(&cnf, n, &cs);
    let full = solve(&cnf, &[ON, "--conflicts=0"], true, with_proof(&proof));
    refuted(&full, &cnf, &proof);
    let units = full.number("units");
    assert!(units > 24000);
    let check = |o: &Outcome, ticks: u64| {
        assert!(o.number("units") <= 8 * ticks);
        assert_eq!(o.number("work"), o.number("units") / 8);
        if 8 * ticks < units {
            assert_eq!(o.field("status"), "limit", "{:?}", o.line());
            assert_eq!(o.code, 0);
            assert_eq!(o.number("lines"), 0);
        } else {
            assert_eq!(o.line(), full.line());
            refuted(o, &cnf, &proof);
        }
    };
    for k in 0..=units / 8000 + 2 {
        check(
            &solve(&cnf, &[ON, "--conflicts=0", &format!("--structcancelticks={k}")], true, with_proof(&proof)),
            k * 1000,
        );
    }
    for ticks in units / 8 - 1..=units / 8 + 1 {
        check(
            &solve(
                &cnf,
                &[ON, "--conflicts=0"],
                true,
                Limits {
                    ticks: Some(ticks),
                    ..with_proof(&proof)
                },
            ),
            ticks,
        );
    }
}

/// Run the binary with nothing but `options`, the formula and a proof file.
fn bare(cnf: &Path, proof: &Path, options: &[&str]) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.args(options).arg(cnf).arg(proof).output().expect("run sat-solver");
    Outcome {
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        code: out.status.code().unwrap_or(-1),
    }
}

#[test]
fn the_pass_is_on_by_default() {
    // (since 2026-12-28, the owner's call after the run on the clock; bead
    // SAT-playground-d96.134.2)  With no option at all the pass runs:
    // php12e12, as written and in a renamed copy with half of its variables
    // flipped, is refuted by it with no conflict, and the run is the run
    // given --structcancel=1, byte for byte (the answer, the pass's line, the
    // work clock and the proof files), and the gate accepts the proof; given
    // --structcancel=0 the run has no line of the pass
    let fx = Fixture::new("cancel-default");
    let cnf = fx.path("default.cnf");
    let (plain, given, zero) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("zero.drat"));
    let (n, cs) = example(12);
    for seed in [0u64, 2] {
        let what = format!("php12e12, copy {}, no option", seed);
        let copy = if seed == 0 { cs.clone() } else { shuffled(n, &cs, seed, true) };
        write_cnf(&cnf, n, &copy);
        let a = bare(&cnf, &plain, &[]);
        refuted(&a, &cnf, &plain);
        assert_eq!(a.number("kept"), 12, "{}: {:?}", what, a.line());
        let b = bare(&cnf, &given, &[ON]);
        assert_eq!(a.line(), b.line(), "{}", what);
        assert_eq!((a.answer(), a.code), (b.answer(), b.code), "{}", what);
        assert_eq!(a.workclock(), b.workclock(), "{}", what);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
            assert!(!tail.is_empty() || file(&plain).is_some(), "{}: no proof file", what);
            assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", what, tail);
        }
        let c = bare(&cnf, &zero, &[OFF, "--conflicts=0"]);
        assert_eq!(c.line(), None, "{}, given 0", what);
    }
}

#[test]
fn the_zero_option_runs_no_part_of_the_pass() {
    let fx = Fixture::new("cancel-off");
    let cnf = fx.path("off.cnf");
    let proof = fx.path("off.drat");
    let files = || ["", ".pbp", ".derived.cnf"].map(|s| fs::read(format!("{}{s}", proof.display())).ok());
    for cs in [toy(), toy()[1..].to_vec()] {
        write_cnf(&cnf, 4, &cs);
        for stock in [true, false] {
            let plain = solve(&cnf, &[], stock, with_proof(&proof));
            let before = files();
            let off = solve(&cnf, &[OFF], stock, with_proof(&proof));
            assert_eq!(plain.line(), None);
            assert_eq!(off.line(), None);
            assert_same_search(&off, &plain, 0, "off");
            assert_eq!(files(), before);
            if off.code == 10 {
                assert_model(&off, &cs, "off");
            } else {
                assert_eq!(off.code, 20);
                assert_eq!(gate(&cnf, &proof), "ok");
            }
        }
    }
}

#[test]
fn no_room_for_the_stage_or_no_proof_file() {
    let fx = Fixture::new("cancel-stage");
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, 4, &toy());
    let o = solve(&cnf, &[ON, "--structclauses=1"], true, Limits::default());
    assert_eq!(o.field("status"), "overflow");
    assert_eq!(o.code, 20);
    let o = solve(
        &cnf,
        &[ON],
        true,
        Limits {
            proof: Some("-"),
            ..Limits::default()
        },
    );
    assert_eq!(o.field("status"), "off");
    assert_eq!(o.code, 20);
    let proof = fx.path("limited.drat");
    let o = solve(
        &cnf,
        &[ON, "--conflicts=0"],
        true,
        Limits {
            file_size: Some(64),
            ..with_proof(&proof)
        },
    );
    assert_eq!(o.field("status"), "proof-failed", "{:?}", o.line());
    assert_ne!(o.field("status"), "refuted");
}

// All assignments, including the noise variables.
fn has_model(n: usize, cs: &[Vec<i64>]) -> bool {
    let mut found = false;
    for assignment in 0..1usize << n {
        let satisfied = cs.iter().all(|cl| {
            cl.iter().any(|x| {
                let bit = x.unsigned_abs() as usize - 1;
                (assignment & (1 << bit) != 0) == (*x > 0)
            })
        });
        found |= satisfied;
    }
    found
}

#[test]
fn planted_cliques_with_noise_agree_with_exhaustive_search() {
    let fx = Fixture::new("cancel-fuzz");
    let cnf = fx.path("random.cnf");
    let proof = fx.path("random.drat");
    let mut state = 153799u64;
    let mut pick = |n: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 32) as usize) % n
    };
    let (mut acted, mut sat) = (0, 0);
    for trial in 0..240 {
        // Two to four cliques. Member i implies the disjunction of the
        // next clique's non-source members. Their sums cancel in a cycle.
        let count = 2 + pick(3);
        let width = 2 + pick(12 / count - 1);
        let n = count * width;
        let lit = |i: usize, j: usize| (1 + i * width + j) as i64;
        let mut cs: Vec<Vec<i64>> = vec![(0..count).map(|i| lit(i, 0)).collect()];
        for i in 0..count {
            let r = (i + 1) % count;
            for j in 0..width {
                let x = lit(i, j);
                let mut implication = vec![-x];
                implication.extend((1..width).map(|p| lit(r, p)));
                cs.push(implication);
                for k in 0..j {
                    cs.push(vec![-x, -lit(i, k)]);
                }
            }
        }
        match trial % 5 {
            0 => {
                cs.remove(0);
            }
            1 => {
                cs.remove(pick(cs.len()));
            }
            2 => {
                cs.push(cs[pick(cs.len())].clone());
            }
            3 => {
                let i = pick(cs.len());
                let l = cs[i][0];
                cs[i].push(l);
            }
            _ => {}
        }
        for _ in 0..pick(6) {
            cs.push((0..1 + pick(5)).map(|_| (1 + pick(n) as i64) * if pick(2) == 1 { 1 } else { -1 }).collect());
        }
        let cs = shuffled(n, &cs, trial as u64 + 19, true);
        write_cnf(&cnf, n, &cs);
        let o = solve(&cnf, &[ON], true, with_proof(&proof));
        assert!(matches!(o.field("status").as_str(), "none" | "refuted"), "trial {trial} {:?}", o.line());
        if has_model(n, &cs) {
            sat += 1;
            assert_eq!(o.field("status"), "none", "trial {trial}");
            assert_model(&o, &cs, &format!("trial {trial}"));
        } else {
            assert_eq!(o.code, 20, "trial {trial}");
            if o.field("status") == "refuted" {
                acted += 1;
                assert_eq!(o.workclock()["conflicts"], 0);
            }
            assert_eq!(gate(&cnf, &proof), "ok", "trial {trial}");
        }
    }
    eprintln!("240 formulas, {sat} with models, {acted} refuted by cancellation");
    assert!(sat > 20 && acted > 30);
}

#[test]
fn long_sum_and_deletion_lists_use_several_lines() {
    let fx = Fixture::new("cancel-tree");
    let cnf = fx.path("copies.cnf");
    let proof = fx.path("copies.drat");
    let mut cs = Vec::new();
    for i in 0..525 {
        for cl in toy() {
            cs.push(cl.iter().map(|l| l.signum() * (l.abs() + 4 * i)).collect());
        }
    }
    write_cnf(&cnf, 2100, &cs);
    let o = solve(&cnf, &[ON, "--conflicts=0"], true, with_proof(&proof));
    refuted(&o, &cnf, &proof);
    assert!(o.number("kept") > 1024);
    let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).unwrap();
    assert!(pbp.lines().filter(|l| l.starts_with("del id ")).count() > 1);
}

#[test]
fn a_prior_refutation_or_a_refused_stage_does_not_start_cancellation() {
    let fx = Fixture::new("cancel-skip");
    let cnf = fx.path("pigeons.cnf");
    let proof = fx.path("pigeons.drat");
    common::php(5, &cnf);
    let o = solve(&cnf, &["--structmatch=1", ON], true, with_proof(&proof));
    assert_eq!(o.field("where"), "refuted-before");
    assert_eq!(gate(&cnf, &proof), "ok");
    let o = solve(&cnf, &["--memlimit=1", ON], true, with_proof(&proof));
    assert_eq!(o.field("status"), "no-room");
    assert_eq!(o.code, 20);
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn real_memory_limits_a_megabyte_apart() {
    let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut limit) } != 0 || limit.rlim_cur != libc::RLIM_INFINITY {
        eprintln!("skipped under an address-space limit");
        return;
    }
    // The repeated implication makes the input tables large. The stage's
    // own memory check can stop the pass before it makes its first table.
    let fx = Fixture::new("cancel-memory");
    let cnf = fx.path("sat.cnf");
    let mut cs = toy()[1..].to_vec();
    cs.resize(20_000, vec![-4, 3]);
    write_cnf(&cnf, 4, &cs);
    for stock in [true, false] {
        let mut refused = 0;
        let mut full = 0;
        let mut first = None;
        for mb in 1..=4096 {
            let limits = Limits {
                address_space: Some(mb << 20),
                ..Limits::default()
            };
            let off = solve(&cnf, &[OFF], stock, limits);
            let on = solve(&cnf, &[ON], stock, limits);
            let here = format!("stock={stock} limit={mb} MiB");
            if off.code == 10 {
                assert_model(&off, &cs, &here);
                first.get_or_insert(mb);
            }
            if on.code != 10 {
                // Only the loader or the search itself may run out of
                // memory near the lowest limit at which the input fits.
                assert!(first.is_none_or(|floor| mb <= floor + floor / 8 + 1), "{here}: {:?}", on.line());
                assert!(!on.stdout.contains("c room-failed step=structure"), "{here}");
                assert!(matches!(on.code, -1 | 127), "{here}: {} {}", on.code, on.stderr);
                continue;
            }
            assert_model(&on, &cs, &here);
            match on.field("status").as_str() {
                "no-room" => {
                    refused += 1;
                    full = 0;
                }
                "none" => {
                    assert_eq!(on.number("forced"), 2, "{here}");
                    full += 1;
                    if full == 3 {
                        eprintln!("{here}: {refused} refusals, first model with the option off at {first:?} MiB");
                        break;
                    }
                }
                _ => panic!("{here}: {:?}", on.line()),
            }
        }
        assert!(first.is_some() && refused > 0 && full == 3);
    }
}
