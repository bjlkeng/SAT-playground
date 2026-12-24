//! The tensor rank pass (bead SAT-playground-d96.53, src/structtensor.rs,
//! `--structtensor=1`, off by default): a formula that says "this constant
//! tensor over GF(2) is a sum of t rank-one tensors" is read back, and where
//! a flattening of the tensor has t + 1 linearly independent columns the
//! equations of those columns go to a helper solver, whose refutation
//! refutes the formula.
//!
//! The toys are the ones `tools/tensor_read.py gen` writes; `toy` below is
//! that writer again (the factor variables first, then each triple's
//! products and chain variables).
//!
//! What must hold: a toy whose tensor has a flattening of rank above t is
//! refuted with the search not used, under any names, signs and orders, in
//! the stage, past the stage's clause limit and with the proof on stdout,
//! and every proof passes the gate; where the rank says nothing, or the
//! formula is of another kind, the search is the one without the pass, step
//! for step (the work clock higher by the pass's own work and by nothing
//! else); the work limit cuts the pass at any point without harm; a stop
//! request ends it; short of memory it steps aside; under a limit on the
//! size of a file an answer comes only with its whole proof; and the
//! control split has its copy of the formula wherever the pass steps aside.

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
        for l in c {
            write!(out, "{} ", l).unwrap();
        }
        writeln!(out, "0").unwrap();
    }
}

/// x xor y xor z = c as four clauses: the clause with the negations `mask`
/// forbids the values with as many ones as it has negations.
fn xor3(x: i64, y: i64, z: i64, c: bool, out: &mut Vec<Vec<i64>>) {
    for mask in 0..8u32 {
        if (mask.count_ones() % 2 == 1) != c {
            out.push([x, y, z].into_iter().enumerate().map(|(k, v)| if mask >> k & 1 == 1 { -v } else { v }).collect());
        }
    }
}

/// The formula "the tensor `bit` is a sum of t rank-one tensors": a factor
/// variable for every index of the three classes and every term; for every
/// triple (i, j, k) that `keep` takes, t products p <-> (a and b and c) and
/// a chain of XOR gates that says their XOR is bit(i, j, k).
fn toy(dims: [usize; 3], t: usize, bit: &dyn Fn(usize, usize, usize) -> bool, keep: &dyn Fn(usize, usize, usize) -> bool) -> (usize, Vec<Vec<i64>>) {
    let mut nv = 0i64;
    let mut new = || {
        nv += 1;
        nv
    };
    let fac: Vec<Vec<Vec<i64>>> = dims.iter().map(|&d| (0..d).map(|_| (0..t).map(|_| new()).collect()).collect()).collect();
    let mut out: Vec<Vec<i64>> = Vec::new();
    for i in 0..dims[0] {
        for j in 0..dims[1] {
            for k in 0..dims[2] {
                if !keep(i, j, k) {
                    continue;
                }
                let mut ps = Vec::new();
                for l in 0..t {
                    let p = new();
                    let (x, y, z) = (fac[0][i][l], fac[1][j][l], fac[2][k][l]);
                    out.extend([vec![-p, x], vec![-p, y], vec![-p, z], vec![p, -x, -y, -z]]);
                    ps.push(p);
                }
                let mut cur = ps[0];
                for &p in &ps[1..t - 2] {
                    let next = new();
                    xor3(cur, p, next, false, &mut out);
                    cur = next;
                }
                xor3(cur, ps[t - 2], ps[t - 1], bit(i, j, k), &mut out);
            }
        }
    }
    (nv as usize, out)
}

fn all(_: usize, _: usize, _: usize) -> bool {
    true
}

/// Polynomial multiplication: the coefficient of x^k in a product takes
/// a(i) b(j) for i + j = k.
fn poly(i: usize, j: usize, k: usize) -> bool {
    i + j == k
}

/// 2 x 2 matrix multiplication (its rank is seven).
fn matmul(i: usize, j: usize, k: usize) -> bool {
    i % 2 == j / 2 && i / 2 == k / 2 && j % 2 == k % 2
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
fn shuffled(nv: usize, clauses: &[Vec<i64>], seed: u64) -> Vec<Vec<i64>> {
    let mut rng = Rng(seed);
    let mut perm: Vec<i64> = (1..=nv as i64).collect();
    for i in (1..nv).rev() {
        perm.swap(i, rng.below(i + 1));
    }
    let sign: Vec<i64> = (0..=nv).map(|_| if rng.below(2) == 0 { 1 } else { -1 }).collect();
    let mut out: Vec<Vec<i64>> = clauses
        .iter()
        .map(|c| {
            let mut d: Vec<i64> = c.iter().map(|&l| perm[l.unsigned_abs() as usize - 1] * sign[l.unsigned_abs() as usize] * l.signum()).collect();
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
    /// The fields of the pass's last `c structtensor` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().rev().find_map(|l| l.strip_prefix("c structtensor "))?;
        Some(l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
    }
    /// How many lines the pass printed.
    fn lines(&self) -> usize {
        self.stdout.lines().filter(|l| l.starts_with("c structtensor ")).count()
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
    /// The pass's line without the field that is a time.
    fn counts(&self) -> BTreeMap<String, String> {
        let mut m = self.line().expect("the pass's line");
        m.remove("ms");
        m
    }
}

/// What a run is given beside its options.
#[derive(Default, Clone, Copy)]
struct Limits<'a> {
    /// A real address-space limit, in bytes.
    address_space: Option<u64>,
    /// A real limit on the size of a file the run writes, in bytes: a write
    /// past it fails with an error (the signal that would end the process is
    /// ignored).
    file_size: Option<u64>,
    /// SAT_LIMIT_TICKS.
    ticks: Option<u64>,
    /// SAT_CTL_VARS: the variables the control split (src/control.rs) splits
    /// on, when `--ctlsplit=1` is among the options.
    ctl_vars: Option<&'a str>,
    /// The proof argument ("-": the proof goes to stdout, as text).
    proof: Option<&'a str>,
}

/// Run the solver. `stock`: the structure passes and engines of the shipped
/// defaults off (the pass alone in the stage). The pass is off unless
/// `options` name it: these tests were written while it was off by default,
/// and since it is on by default (2026-12-24, bead SAT-playground-d96.122)
/// this helper gives its 0 unless the options name it
/// (`the_pass_is_on_by_default` runs the binary with nothing given, through
/// `run_binary`).
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let named = options.iter().any(|o| o.starts_with("--structtensor="));
    let mut all: Vec<&str> = if named { Vec::new() } else { vec!["--structtensor=0"] };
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
    if let Some(bytes) = limits.file_size {
        unsafe {
            cmd.pre_exec(move || {
                libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                if libc::setrlimit(libc::RLIMIT_FSIZE, &r) != 0 {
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

/// The run answered "satisfiable" and its model satisfies every clause.
fn assert_model(o: &Outcome, clauses: &[Vec<i64>], what: &str) {
    assert_eq!((o.code, o.answer()), (10, "SATISFIABLE"), "{}: {:?}\n{}", what, o.line(), o.stderr);
    let mut truth: BTreeMap<i64, bool> = BTreeMap::new();
    for l in o.stdout.lines().filter_map(|l| l.strip_prefix("v ")) {
        for t in l.split_whitespace() {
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

/// The pass refuted the formula by itself: its line says so, the answer is
/// "unsatisfiable", and the search made no decision and met no conflict.
fn assert_refuted(o: &Outcome, what: &str) {
    assert_eq!(o.field("status"), "refuted", "{}: {:?}\n{}", what, o.line(), o.stderr);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", what);
    assert_eq!(o.lines(), 1, "{}: one line of the pass", what);
    let wc = o.workclock();
    assert_eq!((wc["conflicts"], wc["decisions"], wc["search_ticks"]), (0, 0, 0), "{}: the search ran", what);
    // the whole work of the run is the pass's
    assert_eq!(wc["ticks"], o.number("work"), "{}: work on the clock that is not the pass's", what);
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
    // and the model, where there is one
    let model = |o: &Outcome| o.stdout.lines().filter(|l| l.starts_with("v ")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(model(on), model(off), "{}: the model", what);
}

/// The answer of a run in which the pass stepped aside, checked: a model
/// against every clause; a refutation, with proof files (`proofs`: the
/// run's own and the comparison run's), through the gate on the run's own
/// file, which is the comparison run's byte for byte, since the pass wrote
/// nothing into it.
fn assert_answer_checked(on: &Outcome, cnf: &Path, clauses: &[Vec<i64>], proofs: Option<(&Path, &Path)>, what: &str) {
    match on.code {
        10 => assert_model(on, clauses, what),
        20 => {
            if let Some((own, other)) = proofs {
                assert_eq!(gate(cnf, own), "ok", "{}: the gate on the proof of the run with the pass", what);
                assert_eq!(fs::read(own).unwrap(), fs::read(other).unwrap(), "{}: the proof is not the search's own", what);
            }
        }
        code => assert_eq!(code, 0, "{}: exit code", what),
    }
}

fn place(stock: bool) -> &'static str {
    if stock {
        "the pass alone"
    } else {
        "the shipped defaults"
    }
}

/// The toys whose tensor has a flattening of rank above t: name, classes,
/// terms, tensor, and what the pass's line says of the core (columns, rows,
/// equations).
type Bit = &'static dyn Fn(usize, usize, usize) -> bool;

fn refutable() -> Vec<(&'static str, [usize; 3], usize, Bit, (usize, usize, usize))> {
    vec![
        // a table that names the pair (i, j): four columns of one row each,
        // and the core is the whole formula
        ("pairs 2 x 2, three terms", [2, 2, 4], 3, &|i, j, k| k == 2 * i + j, (4, 4, 16)),
        // polynomial multiplication 4 x 4: seven columns, the four lightest
        // have 1, 1, 2 and 2 rows
        ("polynomials 4 x 4, three terms", [4, 4, 7], 3, &poly, (4, 6, 24)),
        // 2 x 2 matrix multiplication: every flattening has rank four
        ("matrices 2 x 2, three terms", [4, 4, 4], 3, &matmul, (4, 8, 32)),
        // four terms: an equation has a chain variable
        ("polynomials 3 x 3, four terms", [3, 3, 5], 4, &poly, (5, 9, 45)),
        ("polynomials 4 x 4, four terms", [4, 4, 7], 4, &poly, (5, 9, 45)),
        // five terms: two chain variables
        ("pairs 2 x 3, five terms", [2, 3, 6], 5, &|i, j, k| k == 3 * i + j, (6, 6, 36)),
    ]
}

#[test]
fn a_tensor_of_rank_above_t_is_refuted_and_the_proof_passes_the_gate() {
    let fx = Fixture::new("tensor-refuted");
    for (what, dims, t, bit, (columns, rows, equations)) in refutable() {
        let (vars, clauses) = toy(dims, t, bit, &all);
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        for stock in [true, false] {
            let here = format!("{} ({})", what, place(stock));
            // no proof file: the helper's word is the answer
            let bare = solve(&cnf, &["--structtensor=1"], stock, plain());
            assert_refuted(&bare, &here);
            assert_eq!((bare.number("terms"), bare.number("columns"), bare.number("rows"), bare.number("equations")), (t as u64, columns as u64, rows as u64, equations as u64), "{}: {:?}", here, bare.line());
            assert_eq!(bare.number("clauses"), (equations * 8 * (t - 1)) as u64, "{}", here);
            let mut d: Vec<usize> = bare.field("dims").split('x').map(|x| x.parse().unwrap()).collect();
            let mut want = dims.to_vec();
            d.sort_unstable();
            want.sort_unstable();
            assert_eq!(d, want, "{}: the classes", here);
            // a proof file, as text and in the binary format: the same line
            // of the pass (it costs the same with a proof and without), and
            // the proof passes the gate
            for binary in [false, true] {
                let proof = fx.path(if binary { "toy.drat.bin" } else { "toy.drat" });
                let mut options = vec!["--structtensor=1"];
                if !binary {
                    options.push("--no-binary");
                }
                let o = solve(&cnf, &options, stock, with_proof(&proof));
                assert_refuted(&o, &here);
                assert_eq!(o.counts(), bare.counts(), "{}: the pass's line with a proof file", here);
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate (binary {})", here, binary);
                // nothing of the stage's own files is left to mislead it
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists() && !Path::new(&format!("{}.derived.cnf", proof.display())).exists(), "{}: a file of the stage beside the proof", here);
            }
            // off: no line
            let off = solve(&cnf, &["--conflicts=0"], stock, plain());
            assert!(off.line().is_none(), "{}: a line with the option off", here);
        }
    }
}

#[test]
fn the_pass_is_on_by_default() {
    // (on by default since 2026-12-24, the owner's call: bead
    // SAT-playground-d96.122) With no option at all the run is the run given
    // --structtensor=1: the answer, the pass's line but for its time, every
    // field of the work clock and the proof file, which passes the gate;
    // given --structtensor=0 there is no line of the pass.
    let fx = Fixture::new("tensor-default");
    for (what, dims, t, bit, _) in refutable() {
        let (vars, clauses) = toy(dims, t, bit, &all);
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        let (plain_proof, given_proof) = (fx.path("plain.drat"), fx.path("given.drat"));
        let a = run_binary(&cnf, &[], false, with_proof(&plain_proof));
        let b = run_binary(&cnf, &["--structtensor=1"], false, with_proof(&given_proof));
        let c = run_binary(&cnf, &["--structtensor=0", "--conflicts=0"], false, plain());
        assert_refuted(&a, what);
        assert_eq!((a.answer(), a.counts()), (b.answer(), b.counts()), "{}: no option against --structtensor=1", what);
        assert_eq!(a.workclock(), b.workclock(), "{}: the work clock", what);
        assert_eq!(fs::read(&plain_proof).unwrap(), fs::read(&given_proof).unwrap(), "{}: the proof file", what);
        assert_eq!(gate(&cnf, &plain_proof), "ok", "{}: the gate", what);
        assert!(c.line().is_none(), "{}: a line of the pass with --structtensor=0", what);
    }
}

#[test]
fn the_reading_goes_by_meaning_not_by_names_or_order() {
    let fx = Fixture::new("tensor-shuffled");
    for (what, dims, t, bit, (columns, rows, equations)) in refutable() {
        let (vars, clauses) = toy(dims, t, bit, &all);
        for seed in 1..5u64 {
            let again = shuffled(vars, &clauses, seed * 7919 + t as u64);
            let cnf = fx.path("toy.cnf");
            let proof = fx.path("toy.drat");
            write_cnf(&cnf, vars, &again);
            let here = format!("{}, shuffle {}", what, seed);
            let o = solve(&cnf, &["--structtensor=1", "--no-binary"], seed % 2 == 0, with_proof(&proof));
            assert_refuted(&o, &here);
            assert_eq!((o.number("terms"), o.number("columns"), o.number("rows"), o.number("equations")), (t as u64, columns as u64, rows as u64, equations as u64), "{}: {:?}", here, o.line());
            assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
        }
    }
}

#[test]
fn a_rank_within_the_bound_leaves_the_search_alone() {
    let fx = Fixture::new("tensor-within");
    let cases: Vec<(&str, [usize; 3], usize, Bit, u64)> = vec![
        // 2 x 2 matrix multiplication with seven terms: it has a model
        ("matrices 2 x 2, seven terms", [4, 4, 4], 7, &matmul, 4),
        // and with four: every flattening has rank four, the bound says
        // nothing, and the search has to refute it
        ("matrices 2 x 2, four terms", [4, 4, 4], 4, &matmul, 4),
        // a tensor of 3 x 3 x 3 with no flattening of rank above three
        ("a 3 x 3 x 3 table, three terms", [3, 3, 3], 3, &|i, j, k| (i + 2 * j + k) % 3 == 0 || (i == j && j == k), 3),
        // polynomials 2 x 2 with three terms (Karatsuba: a model)
        ("polynomials 2 x 2, three terms", [2, 2, 3], 3, &poly, 3),
        ("polynomials 3 x 3, five terms", [3, 3, 5], 5, &poly, 5),
    ];
    for (what, dims, t, bit, rank) in cases {
        let (vars, clauses) = toy(dims, t, bit, &all);
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        for stock in [true, false] {
            for with_file in [false, true] {
                let here = format!("{} ({}, {})", what, place(stock), if with_file { "with a proof file" } else { "no proof file" });
                // each run has a proof file of its own: the one that is
                // checked below is the run's with the pass
                let (proof_on, proof_off) = (fx.path("on.drat"), fx.path("off.drat"));
                let (limits_on, limits_off) = if with_file { (with_proof(&proof_on), with_proof(&proof_off)) } else { (plain(), plain()) };
                let on = solve(&cnf, &["--structtensor=1", "--conflicts=200000"], stock, limits_on);
                let off = solve(&cnf, &["--conflicts=200000"], stock, limits_off);
                assert_eq!((on.field("status"), on.number("rank"), on.number("terms")), ("rank-within-bound".to_string(), rank, t as u64), "{}: {:?}", here, on.line());
                assert!(off.line().is_none(), "{}", here);
                let work = on.number("work");
                assert!(work > 0, "{}: the reading's work is counted", here);
                assert_same_search(&on, &off, work, &here);
                assert_answer_checked(&on, &cnf, &clauses, with_file.then_some((&proof_on, &proof_off)), &here);
            }
        }
    }
}

#[test]
fn what_is_not_of_the_form_is_declined_and_the_search_is_the_old_one() {
    let fx = Fixture::new("tensor-declined");
    let (vars, base) = toy([4, 4, 7], 3, &poly, &all);
    let mut cases: Vec<(&str, usize, Vec<Vec<i64>>, &str)> = Vec::new();
    // one clause with a literal more: the lengths do not fit
    let mut c = base.clone();
    c[20] = vec![1, 2, 3, 4, 5];
    cases.push(("a clause of five literals", vars, c, "lengths"));
    // eight more clauses of three literals over new variables: the count
    // still is a multiple of eight, the counts of the lengths do not fit
    let mut c = base.clone();
    for k in 0..8 {
        let v = vars as i64 + 1 + 3 * k;
        c.push(vec![v, v + 1, v + 2]);
    }
    cases.push(("eight clauses that belong to nothing", vars + 24, c, "counts"));
    // a product's input negated in its four-literal clause
    let mut c = base.clone();
    let k = c.iter().position(|c| c.len() == 4).unwrap();
    c[k][1] = -c[k][1];
    cases.push(("a product with an input the wrong way", vars, c, "product"));
    // one clause of a gate with a negation more
    let mut c = base.clone();
    let k = c.iter().position(|c| c.len() == 3).unwrap();
    c[k][0] = -c[k][0];
    cases.push(("a gate with no parity", vars, c, "gate"));
    // triples left out: the tensor is not whole
    let (pv, part) = toy([4, 4, 4], 3, &poly, &|i, j, _| i + j <= 3);
    cases.push(("triples left out", pv, part, "partial"));
    // a class of one index: a matrix, not a tensor
    let (tv, thin) = toy([4, 4, 1], 3, &|i, j, _| i == j, &all);
    cases.push(("a class of one index", tv, thin, "thin"));
    for (what, vars, clauses, at) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            for with_file in [false, true] {
                let here = format!("{} ({}, {})", what, place(stock), if with_file { "with a proof file" } else { "no proof file" });
                let (proof_on, proof_off) = (fx.path("on.drat"), fx.path("off.drat"));
                let (limits_on, limits_off) = if with_file { (with_proof(&proof_on), with_proof(&proof_off)) } else { (plain(), plain()) };
                let on = solve(&cnf, &["--structtensor=1", "--conflicts=200000"], stock, limits_on);
                let off = solve(&cnf, &["--conflicts=200000"], stock, limits_off);
                assert_eq!(on.field("status"), "not-a-tensor", "{}: {:?}", here, on.line());
                assert!(on.field("at").starts_with(at), "{}: {:?}", here, on.line());
                assert!(off.line().is_none(), "{}", here);
                let work = on.number("work");
                assert!(work > 0, "{}: work past the first test is counted", here);
                assert_same_search(&on, &off, work, &here);
                assert_answer_checked(&on, &cnf, clauses, with_file.then_some((&proof_on, &proof_off)), &here);
            }
        }
    }
    // formulas of other kinds end at the first test, with no work at all:
    // seven pigeons (133 clauses) and random clauses of three literals (604
    // of them: no multiple of eight)
    let php = fx.path("php.cnf");
    common::php(6, &php);
    let sat = fx.path("random.cnf");
    common::random_3sat(151, 4.0, 7, &sat);
    for cnf in [&php, &sat] {
        for stock in [true, false] {
            let on = solve(cnf, &["--structtensor=1"], stock, plain());
            let off = solve(cnf, &[], stock, plain());
            assert_eq!((on.field("status"), on.field("at"), on.field("work")), ("not-a-tensor".to_string(), "first-clauses".to_string(), "0".to_string()), "{:?}", on.line());
            assert_same_search(&on, &off, 0, "another formula");
        }
    }
    // 600 random clauses of three literals pass the first test (a multiple
    // of eight, short clauses): the walk over the lengths goes through them,
    // a unit a clause, and the counts of the lengths end the pass
    common::random_3sat(150, 4.0, 7, &sat);
    for stock in [true, false] {
        let on = solve(&sat, &["--structtensor=1"], stock, plain());
        let off = solve(&sat, &[], stock, plain());
        assert_eq!((on.field("status"), on.field("at"), on.field("work")), ("not-a-tensor".to_string(), "counts".to_string(), "75".to_string()), "{:?}", on.line());
        assert_same_search(&on, &off, 75, "600 random clauses");
    }
}

/// The control split's line at the exit without its field `pre` (the work
/// done before the split, which counts this pass's work in), and that field.
fn split_line(o: &Outcome) -> (String, u64) {
    let line = o.stdout.lines().find(|l| l.starts_with("c control ctlsplit")).unwrap_or("");
    let pre = line.split_whitespace().find_map(|t| t.strip_prefix("pre=")).map_or(0, |v| v.parse().unwrap());
    (line.split_whitespace().filter(|t| !t.starts_with("pre=")).collect::<Vec<_>>().join(" "), pre)
}

#[test]
fn a_formula_past_the_stage_s_clause_limit_is_read_too() {
    // one of the two formulas the pass was built for has 12.5 million
    // clauses, past structclauses: the pass has a clause limit of its own
    let fx = Fixture::new("tensor-large");
    let (vars, clauses) = toy([4, 4, 7], 4, &poly, &all);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    for stock in [true, false] {
        let here = format!("past structclauses ({})", place(stock));
        let whole = solve(&cnf, &["--structtensor=1"], stock, plain());
        assert_refuted(&whole, &here);
        for binary in [false, true] {
            let proof = fx.path("toy.drat");
            let mut options = vec!["--structtensor=1", "--structclauses=10"];
            if !binary {
                options.push("--no-binary");
            }
            let o = solve(&cnf, &options, stock, with_proof(&proof));
            assert_refuted(&o, &here);
            // the same reading, the same core, the same helper run
            assert_eq!(o.counts(), whole.counts(), "{}: the pass's line", here);
            assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate (binary {})", here, binary);
        }
        // past the pass's own limit it says so and the search answers
        let o = solve(&cnf, &["--structtensor=1", "--structclauses=10", "--structtensorclauses=10"], stock, plain());
        assert_eq!(o.field("status"), "overflow", "{}: {:?}", here, o.line());
        assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}: the search's answer", here);
        let off = solve(&cnf, &["--structclauses=10"], stock, plain());
        assert_same_search(&o, &off, 0, &here);
    }
    // the free-choice reading's lines say that a pass refuted the formula
    let o = solve(&cnf, &["--structtensor=1", "--structclauses=10", "--freeread=1"], false, plain());
    assert_refuted(&o, "past structclauses, the reading on");
    assert!(o.stdout.lines().any(|l| l == "c freeread status=skipped (a pass refuted the formula)"), "the reading's line:\n{}", o.stdout);
}

#[test]
fn past_the_stage_s_clause_limit_a_decline_leaves_the_search_alone() {
    // Past structclauses the formula is in the stage's buffer for this pass
    // alone (the pass by itself, or with the control split), or for the
    // free-choice reading too (the shipped defaults). When the pass
    // declines, the buffer goes to the solver, the control split has the
    // formula it has without the pass, and the search is the old one.
    let fx = Fixture::new("tensor-large-declined");
    let (wv, within) = toy([4, 4, 4], 4, &matmul, &all);
    let (pv, part) = toy([4, 4, 4], 3, &poly, &|i, j, _| i + j <= 3);
    let (a, b, c, d) = (fx.path("within.cnf"), fx.path("part.cnf"), fx.path("php.cnf"), fx.path("random.cnf"));
    write_cnf(&a, wv, &within);
    write_cnf(&b, pv, &part);
    common::php(6, &c);
    common::random_3sat(150, 4.0, 7, &d);
    for (cnf, status, clauses) in [(&a, "rank-within-bound", Some(&within)), (&b, "not-a-tensor", Some(&part)), (&c, "not-a-tensor", None), (&d, "not-a-tensor", None)] {
        for (stock, extra) in [(true, "--ctlsplit=0"), (true, "--ctlsplit=1"), (false, "--ctlsplit=1")] {
            let here = format!("{} ({}, {})", cnf.display(), place(stock), extra);
            let on = solve(cnf, &["--structtensor=1", "--structclauses=10", "--conflicts=200000", extra], stock, plain());
            let off = solve(cnf, &["--structclauses=10", "--conflicts=200000", extra], stock, plain());
            assert_eq!(on.field("status"), status, "{}: {:?}", here, on.line());
            assert!(off.line().is_none(), "{}", here);
            let work = on.number("work");
            assert_same_search(&on, &off, work, &here);
            let ((split_on, pre_on), (split_off, pre_off)) = (split_line(&on), split_line(&off));
            assert_eq!(split_on, split_off, "{}: the control split's line", here);
            assert_eq!(split_on.contains("ctlsplit=1"), extra == "--ctlsplit=1", "{}: {}", here, split_on);
            assert_eq!(pre_on, pre_off + if split_on.contains("ctlsplit=1") { work } else { 0 }, "{}: the work before the split", here);
            if let (10, Some(clauses)) = (on.code, clauses) {
                assert_model(&on, clauses, &here);
            }
        }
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
fn the_pass_runs_with_the_proof_on_stdout() {
    // The other passes of the stage write a proof file of their own beside
    // the solver's, and are off when the proof goes to stdout. This pass
    // writes its lines into the solver's proof, wherever that goes.
    let fx = Fixture::new("tensor-stdout");
    let (vars, clauses) = toy([4, 4, 7], 4, &poly, &all);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    for stock in [true, false] {
        for past in [false, true] {
            let here = format!("the proof on stdout ({}{})", place(stock), if past { ", past structclauses" } else { "" });
            let mut options = vec!["--structtensor=1"];
            if past {
                options.push("--structclauses=10");
            }
            let o = solve(&cnf, &options, stock, Limits { proof: Some("-"), ..plain() });
            assert_refuted(&o, &here);
            let proof = fx.path("stdout.drat");
            proof_on_stdout(&o, &proof);
            assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
            // the question about memory is still asked first
            let o = solve(&cnf, &[&options[..], &["--memlimit=1", "--conflicts=2000"]].concat(), stock, Limits { proof: Some("-"), ..plain() });
            assert_eq!(o.field("status"), "no-room", "{}, told of a limit of 1 MB: {:?}", here, o.line());
            assert!(o.code == 0 || o.code == 20, "{}: exit code {}", here, o.code);
        }
    }
    // where the pass declines, the search is the one without the pass
    let (wv, within) = toy([4, 4, 4], 4, &matmul, &all);
    let (a, b) = (fx.path("within.cnf"), fx.path("php.cnf"));
    write_cnf(&a, wv, &within);
    common::php(6, &b);
    for (cnf, status) in [(&a, "rank-within-bound"), (&b, "not-a-tensor")] {
        for stock in [true, false] {
            let here = format!("{}, the proof on stdout ({})", cnf.display(), place(stock));
            let on = solve(cnf, &["--structtensor=1"], stock, Limits { proof: Some("-"), ..plain() });
            let off = solve(cnf, &[], stock, Limits { proof: Some("-"), ..plain() });
            assert_eq!(on.field("status"), status, "{}: {:?}", here, on.line());
            assert!(off.line().is_none(), "{}", here);
            let work = on.number("work");
            assert_same_search(&on, &off, work, &here);
            assert_eq!((on.code, on.answer()), (20, "UNSATISFIABLE"), "{}", here);
            // the search's own proof is whole: the pass wrote nothing into it
            let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
            proof_on_stdout(&on, &p);
            proof_on_stdout(&off, &q);
            assert_eq!(fs::read(&p).unwrap(), fs::read(&q).unwrap(), "{}: the proof", here);
            assert_eq!(gate(cnf, &p), "ok", "{}: the gate", here);
        }
    }
}

#[test]
fn a_decline_leaves_the_control_split_its_formula() {
    // The control split (src/control.rs) asks sub-solvers about the cases
    // of a few variables and wants the formula as parsed for them. With the
    // stage off the parse keeps a copy for it. With the stage on for this
    // pass alone, the buffer has to become that copy wherever the pass
    // steps aside: with a proof file, with no proof, with the proof on
    // stdout (where the stage cannot write its own proof file; there a
    // decline once left the split with no formula, and "unsatisfiable"
    // became "unknown"), and past the stage's clause limit.
    let fx = Fixture::new("tensor-split");
    let split = ["--ctlsplit=1", "--ctlsplitbits=3", "--ctlsplitratio=100000", "--conflicts=0"];
    // seven pigeons in six holes: declined at the first test, and the split
    // refutes its eight cases; the pairs table with four terms: read, the
    // rank is within the bound, and the split's cases have models
    let (php, within) = (fx.path("php6.cnf"), fx.path("within.cnf"));
    common::php(6, &php);
    let (wv, wc) = toy([2, 2, 4], 4, &|i, j, k| k == 2 * i + j, &all);
    write_cnf(&within, wv, &wc);
    let control = |o: &Outcome| o.stdout.lines().filter(|l| l.starts_with("c control ")).map(str::to_string).collect::<Vec<_>>();
    // the split's lines without `pre=`, the work clock when the split began,
    // and that field's value
    let but_pre = |o: &Outcome| control(o).iter().map(|l| l.split(' ').filter(|f| !f.starts_with("pre=")).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>();
    let pre = |o: &Outcome| -> u64 { control(o).iter().flat_map(|l| l.split(' ')).find_map(|f| f.strip_prefix("pre=")).expect("a pre field").parse().unwrap() };
    for (cnf, status, answer, clauses) in [(&php, "not-a-tensor", 20, None), (&within, "rank-within-bound", 10, Some(&wc))] {
        for past in [false, true] {
            for kind in ["no proof", "a proof file", "the proof on stdout"] {
                let here = format!("{}, {}{}", cnf.display(), kind, if past { ", past structclauses" } else { "" });
                let (p, q) = (fx.path("on.drat"), fx.path("off.drat"));
                for path in [&p, &q] {
                    let _ = fs::remove_file(path);
                }
                let run = |on: bool| {
                    let mut options: Vec<&str> = split.to_vec();
                    if on {
                        options.push("--structtensor=1");
                    }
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
                assert_eq!(on.field("status"), status, "{}: {:?}", here, on.line());
                assert!(off.line().is_none(), "{}", here);
                // the split ran in the run without the pass, and does the same with it
                let split_ran = |o: &Outcome| control(o).iter().any(|l| l.starts_with("c control ctlsplit=1 status=") && !l.contains("status=no-formula") && !l.contains(" cases=0 "));
                assert!(split_ran(&off), "{}: no split in the run without the pass:\n{}", here, off.stdout);
                assert_eq!(but_pre(&on), but_pre(&off), "{}: the split's lines", here);
                assert_eq!(pre(&on), pre(&off) + on.number("work"), "{}: the work clock when the split began", here);
                assert_same_search(&on, &off, on.number("work"), &here);
                assert_eq!(on.code, answer, "{}: the answer", here);
                match clauses {
                    Some(clauses) => assert_model(&on, clauses, &here),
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
fn a_refutation_of_the_pass_is_answered_only_with_its_whole_proof() {
    // The pass's refutation is lines in the solver's own proof file. Under a
    // limit on the size of a file the run writes, an answer "unsatisfiable"
    // has to come with a proof the gate accepts: a proof whose end cannot be
    // written is no answer (bead SAT-playground-d96.106; the build before
    // that change answered beside the cut proof at every limit below), and
    // a piece of the proof that cannot be written in the middle of a run
    // ends the run, as in kissat. The first toy's proof is under a thousand
    // bytes, which stay in the proof's buffer until the last flush. The
    // second toy's proof is several pieces of the buffer's size (five terms:
    // the helper needs tens of thousands of conflicts), as the proofs of the
    // two formulas the pass was built for are; it runs with the pass alone,
    // since the stage's other files are the first toy's business.
    let fx = Fixture::new("tensor-fsize");
    let piece: u64 = 1 << 20; // src/proof.rs, SIZE_BUFFER
    let toys: [(&str, [usize; 3], usize, Bit, bool); 2] =
        [("pairs 2 x 2, three terms", [2, 2, 4], 3, &|i, j, k| k == 2 * i + j, false), ("polynomials 6 x 6, five terms", [6, 6, 11], 5, &poly, true)];
    for (name, dims, t, bit, pieces) in toys {
        let (vars, clauses) = toy(dims, t, bit, &all);
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, vars, &clauses);
        for stock in [true, false] {
            if pieces && !stock {
                continue;
            }
            let here = format!("{} ({})", name, place(stock));
            let proof = fx.path("proof.out");
            let side = [fx.path("proof.out.pbp"), fx.path("proof.out.derived.cnf")];
            let clean = || {
                for path in side.iter().chain([&proof]) {
                    let _ = fs::remove_file(path);
                }
            };
            clean();
            let o = solve(&cnf, &["--structtensor=1"], stock, with_proof(&proof));
            assert_refuted(&o, &here);
            assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
            let size = fs::metadata(&proof).unwrap().len();
            assert_eq!(size > 2 * piece, pieces, "{}: a proof of {} bytes", here, size);
            let last = size / piece * piece; // where the last piece begins
            let mut limits: Vec<u64> = if pieces {
                // the first piece cut, the second, the last, the last byte
                vec![piece - 1, piece + 1, last + 1, size - 1, size, 2 * size]
            } else {
                vec![0, 1, 64, size / 2, size - 2, size - 1, size, size + 1, 2 * size]
            };
            limits.sort();
            limits.dedup();
            let (mut answered, mut silent) = (0, 0);
            for &limit in &limits {
                clean();
                let o = solve(&cnf, &["--structtensor=1"], stock, Limits { file_size: Some(limit), ..with_proof(&proof) });
                match o.answer() {
                    "UNSATISFIABLE" => {
                        assert_eq!(o.code, 20, "{}, limit {}", here, limit);
                        assert!(limit >= size, "{}: an answer under a limit of {} bytes, and the pass's proof has {}", here, limit, size);
                        assert_eq!(gate(&cnf, &proof), "ok", "{}, limit {}: an answer with a proof the gate rejects", here, limit);
                        answered += 1;
                    }
                    "none" => {
                        assert_ne!(o.code, 20, "{}, limit {}", here, limit);
                        assert!(limit < size, "{}: no answer under a limit of {} bytes, and the pass's proof has {}\n{}", here, limit, size, o.stderr);
                        silent += 1;
                    }
                    other => panic!("{}, limit {}: {}", here, limit, other),
                }
            }
            // both happen: the sweep would test nothing if every run answered or none did
            assert!(answered >= 2 && silent >= 4, "{}: answered {} silent {} of the limits {:?}", here, answered, silent, limits);
        }
    }
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("tensor-sweep");
    let (vars, clauses) = toy([4, 4, 7], 4, &poly, &all);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    for with_file in [false, true] {
        let limits = if with_file { with_proof(&proof) } else { plain() };
        let free = solve(&cnf, &["--structtensor=1"], true, limits);
        assert_refuted(&free, "no limit");
        let full = free.number("work");
        let fields = free.counts();
        // every limit from none to well past the pass's whole work, in the
        // option's unit (1,000 ticks). The helper is given seven eighths of
        // what the limit leaves it, so the pass first runs to its end some
        // way above its own work.
        let top = full / 1000 * 5 / 4 + 4;
        let step = (top / 150).max(1);
        let mut limits_k: Vec<u64> = (0..top).step_by(step as usize).collect();
        limits_k.push(top);
        let mut whole_from: Option<u64> = None;
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        for limit in limits_k {
            let o = solve(&cnf, &["--structtensor=1", &format!("--structtensorticks={}", limit), "--conflicts=0"], true, limits);
            let here = format!("a limit of {}K (the pass takes {}), proof file {}", limit, full, with_file);
            let status = o.field("status");
            let spent = o.number("work");
            assert!(spent <= limit * 1000, "{}: the pass ran to {}", here, spent);
            *seen.entry(format!("{} {}", status, o.field("at"))).or_default() += 1;
            match status.as_str() {
                "refuted" => {
                    assert_refuted(&o, &here);
                    assert_eq!(o.counts(), fields, "{}: every count of the whole run", here);
                    if with_file {
                        assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
                    }
                    whole_from.get_or_insert(limit);
                }
                "limit" | "open" | "no-budget-for-proof" => {
                    assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                    // nothing derived: the search starts from the formula
                    // (and stops at its conflict limit)
                    assert_eq!((o.code, o.answer()), (0, "UNKNOWN"), "{}", here);
                }
                other => panic!("{}: status {}", here, other),
            }
        }
        let first = whole_from.unwrap_or_else(|| panic!("never refuted; seen {:?}", seen));
        assert!(first * 1000 >= full, "refuted from {}K, the work is {}", first, full);
        // the pass was cut in the reading, in the helper and at the proof
        assert!(seen.keys().any(|k| k.starts_with("limit ") && !k.ends_with("helper")) && seen.keys().any(|k| k.starts_with("open")), "the cuts seen: {:?}", seen);
        // tick by tick through the solver's own limit (SAT_LIMIT_TICKS): the
        // pass never runs past it, and a cut pass leaves a run that ends there
        let step = (full / 61).max(1);
        let mut ticks = 0;
        while ticks <= 2 * full {
            let o = solve(&cnf, &["--structtensor=1"], true, Limits { ticks: Some(ticks), ..limits });
            let here = format!("a tick limit of {} (the pass takes {})", ticks, full);
            assert!(o.number("work") <= ticks, "{}: the pass ran to {}", here, o.number("work"));
            if o.field("status") == "refuted" {
                assert_refuted(&o, &here);
                assert_eq!(o.counts(), fields, "{}", here);
            } else {
                assert!(matches!(o.field("status").as_str(), "limit" | "open" | "no-budget-for-proof"), "{}: {:?}", here, o.line());
                assert!(ticks < full * 8 / 7 + 1000, "{}: cut with room for the whole pass: {:?}", here, o.line());
                assert!(matches!(o.code, 0 | 20), "{}: exit code {}", here, o.code);
            }
            ticks += step;
        }
    }
    // cut and then answered by the search: the answer is right, and with a
    // proof file the search's proof passes the gate (the pass wrote nothing)
    let (vars, clauses) = toy([2, 2, 4], 3, &|i, j, k| k == 2 * i + j, &all);
    let cnf = fx.path("small.cnf");
    write_cnf(&cnf, vars, &clauses);
    let full = solve(&cnf, &["--structtensor=1"], true, plain()).number("work");
    for limit in 0..=full / 1000 + 1 {
        let o = solve(&cnf, &["--structtensor=1", &format!("--structtensorticks={}", limit), "--no-binary"], true, with_proof(&proof));
        let here = format!("a limit of {}K of {}, then the search", limit, full);
        assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
        assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", here);
        if o.field("status") != "refuted" {
            let off = solve(&cnf, &["--no-binary"], true, with_proof(&fx.path("off.drat")));
            assert_same_search(&o, &off, o.number("work"), &here);
            assert_eq!(fs::read(&proof).unwrap(), fs::read(fx.path("off.drat")).unwrap(), "{}: the search's proof", here);
        }
    }
}

#[test]
fn a_time_limit_ends_the_helper() {
    // Seven columns of one row each with six terms: the helper does not
    // refute these 49 equations in minutes (the pass's limit would end it
    // after about two). A time limit of two seconds raises the stop flag,
    // the helper ends at its next look, nothing is derived and the run ends
    // with no answer.
    let fx = Fixture::new("tensor-time");
    let (vars, clauses) = toy([3, 3, 9], 6, &|i, j, k| k == 3 * i + j, &all);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("toy.drat");
    for limits in [plain(), with_proof(&proof)] {
        let started = std::time::Instant::now();
        let o = solve(&cnf, &["--structtensor=1", "--time=2"], true, limits);
        assert_eq!((o.field("status"), o.field("at")), ("stopped".to_string(), "helper".to_string()), "{:?}", o.line());
        assert_eq!((o.code, o.answer()), (0, "UNKNOWN"));
        assert!(started.elapsed().as_secs() < 60, "the run took {} s", started.elapsed().as_secs());
        // the helper's work is on the run's clock (the search then starts,
        // and ends at its first look at the flag)
        let wc = o.workclock();
        assert!(wc["ticks"] >= o.number("work") && wc["conflicts"] == 0, "the clock {:?}, the pass {:?}", wc, o.line());
        assert!(o.number("helper") > 0 && o.number("conflicts") > 0, "{:?}", o.line());
    }
    // nothing was written into the proof
    assert_eq!(fs::metadata(&proof).map(|m| m.len()).unwrap_or(0), 0, "lines in the proof of a run with no answer");
}

/// True when this process has no address-space limit of its own (the sweep
/// below sets one for the solver).
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    let fx = Fixture::new("tensor-room");
    // polynomials 16 x 16 with four terms: 190,464 clauses, and the pass's
    // tables come to a few megabytes
    let (vars, clauses) = toy([16, 16, 31], 4, &poly, &all);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, vars, &clauses);
    // told of a limit far below what the process holds: every question is
    // answered "no", the pass does not run, the search goes on
    for past in [false, true] {
        let mut options = vec!["--structtensor=1", "--memlimit=1", "--conflicts=2000"];
        if past {
            options.push("--structclauses=10");
        }
        let o = solve(&cnf, &options, true, plain());
        assert_eq!(o.field("status"), "no-room", "{:?}", o.line());
        assert!(o.code == 0 || o.code == 20, "exit code {}; stderr:\n{}", o.code, o.stderr);
    }
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let proof = fx.path("toy.drat");
    sweep_limits(&cnf, None, "the toy, no proof file");
    sweep_limits(&cnf, Some(&proof), "the toy, with a proof file");
}

/// The formula at `cnf` under real address-space limits a megabyte apart,
/// from the least the run without the pass lives with: the run ends with an
/// answer or at its conflict limit, never on a failed allocation while the
/// pass runs (and on one at all only just above that least limit, see
/// below), a refutation's proof passes the gate, and the pass's line says
/// "refuted" (what it says with all the memory it wants), "no-room" or
/// "stopped". Once in the stage as it is, and once past the stage's clause
/// limit, where the formula is in the buffer for this pass alone and goes
/// to the solver piece by piece afterwards.
///
/// In the stage both outcomes are seen: a quarter of the limit has to be
/// free before any pass of the stage runs. Past the stage's clause limit
/// the pass asks for its own tables only, and they are smaller than what
/// the solver needs to hold the formula; a run in which the pass refutes
/// never loads the formula's clauses, so there the pass runs to its end at
/// every limit under which the formula can be read at all, also below what
/// the run without the pass needs (`a_table_that_finds_no_room_ends_the_pass`
/// has the refusals of the pass's own tables, under a limit it is told of).
fn sweep_limits(cnf: &Path, proof: Option<&Path>, what: &str) {
    let ended = |o: &Outcome| o.code == 20 || o.code == 0;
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
        let on: &[&str] = if past { &["--structtensor=1", "--conflicts=2000", "--structclauses=10"] } else { &["--structtensor=1", "--conflicts=2000"] };
        let place = format!("{}, {}", what, if past { "past structclauses" } else { "in the stage" });
        // the same run with the pass cut at its first charge: the formula is
        // in the stage's buffer all the same, and the pass makes no table
        let mut cut: Vec<&str> = on.to_vec();
        cut.push("--structtensorticks=0");
        let lives_cut = |mb: u64| ended(&solve(cnf, &cut, true, limits(mb)));
        let (mut low, mut high) = (least.saturating_sub(1), least + 256);
        assert!(lives_cut(high), "{}: the pass cut at its first charge, with 256 MB to spare", place);
        while high - low > 1 {
            let mid = (low + high) / 2;
            if lives_cut(mid) {
                high = mid;
            } else {
                low = mid;
            }
        }
        let cut_least = high;
        let mut statuses: BTreeMap<String, usize> = BTreeMap::new();
        let mut look = |mb: u64, note: &str| {
            let o = solve(cnf, on, true, limits(mb));
            let here = format!("{}, a real limit of {} MB ({})", place, mb, note);
            if !ended(&o) {
                // The stage reads the formula into a buffer first, so right
                // at the least limit a run with any pass of the stage on can
                // need a little more than the run without. Such a death is
                // allowed when all of this holds. It is the allocator's,
                // while no step of ours runs (the formula is being loaded,
                // or the search runs). It is the buffer's and not this
                // pass's: the run with the pass cut at its first charge
                // does not live below this limit either. And it is within
                // an eighth and a megabyte above what the run without the
                // pass needs, the rule of tests/room_steps.rs.
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                let band = (least << 20) + (least << 20) / 8 + (1 << 20);
                assert!(
                    o.code == -1 && step == "none" && mb <= cut_least && (mb << 20) < band,
                    "{}: exit code {}, the allocator's step: {}; with the pass cut at its first charge the run lives from {} MB; the pass's line {:?}; stderr:\n{}",
                    here,
                    o.code,
                    step,
                    cut_least,
                    o.line(),
                    o.stderr
                );
                *statuses.entry(format!("died after {}", o.field("status"))).or_default() += 1;
                return;
            }
            let status = o.field("status");
            assert!(status == "refuted" || status == "no-room" || status == "stopped", "{}: status {:?}", here, o.line());
            if status == "refuted" {
                assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
                if let Some(proof) = proof {
                    assert_eq!(gate(cnf, proof), "ok", "{}: the gate", here);
                }
            } else if o.code == 20 {
                // nothing derived: the search runs on the formula, and may
                // refute it within its conflict limit; its proof is its own
                if let Some(proof) = proof {
                    assert_eq!(gate(cnf, proof), "ok", "{}: the gate on the search's proof", here);
                }
            }
            *statuses.entry(status).or_default() += 1;
        };
        for mb in least.saturating_sub(if past { 8 } else { 0 })..least + 48 {
            look(mb, &format!("the run without the pass needs {}", least));
        }
        let o = solve(cnf, on, true, limits(least + 256));
        assert_eq!(o.field("status"), "refuted", "{}, with 256 MB to spare: {:?}", place, o.line());
        // in the stage a quarter of the limit has to be free before any pass
        // runs, so the pass first runs to its end some way above (past
        // structclauses the pass asks for its own tables only): find where,
        // and go through that stretch a megabyte at a time too
        let whole = |mb: u64| solve(cnf, on, true, limits(mb)).field("status") == "refuted";
        let (mut low, mut high) = (least.saturating_sub(1), least + 256);
        while high - low > 1 {
            let mid = (low + high) / 2;
            if whole(mid) {
                high = mid;
            } else {
                low = mid;
            }
        }
        for mb in high.saturating_sub(8).max(least)..high + 8 {
            look(mb, &format!("the pass first runs to its end at {}", high));
        }
        eprintln!("{}: the run without the pass needs {} MB, with the pass cut at its first charge {} MB, the pass first runs to its end at {} MB; outcomes {:?}", place, least, cut_least, high, statuses);
        // in the stage both outcomes were seen: the pass ran to its end, and
        // the pass stepped aside for lack of memory (also where the run then
        // died of the buffer, see above)
        let short: usize = statuses.iter().filter(|(status, _)| status.ends_with("no-room") || status.ends_with("stopped")).map(|(_, n)| n).sum();
        assert!(statuses.get("refuted").copied().unwrap_or(0) > 0 && (past || short > 0), "{}: the outcomes in the sweeps: {:?}", place, statuses);
    }
}

#[test]
fn a_table_that_finds_no_room_ends_the_pass() {
    // The reading's tables by variable are made one after the other, each
    // asked for first. A toy whose variable numbers are 2,000 apart (1.2
    // million numbers for 620 variables) makes them megabytes; told of a
    // limit a megabyte higher each time (`--memlimit`: nothing fails for
    // real, every question is answered against the told limit), the stage
    // is refused its buffer, then the pass one table or another, then
    // nothing. A refusal ends the pass at once, with nothing derived, and
    // the search answers.
    let fx = Fixture::new("tensor-room-tables");
    let (vars, clauses) = toy([4, 4, 7], 4, &poly, &all);
    let spread = 2000;
    let sparse: Vec<Vec<i64>> = clauses.iter().map(|c| c.iter().map(|&l| l * spread).collect()).collect();
    let cnf = fx.path("sparse.cnf");
    write_cnf(&cnf, vars * spread as usize, &sparse);
    let run = |mb: u64| solve(&cnf, &["--structtensor=1", "--structclauses=10", &format!("--memlimit={}", mb)], true, plain());
    let free = solve(&cnf, &["--structtensor=1", "--structclauses=10"], true, plain());
    assert_refuted(&free, "the spread toy, no limit");
    // the least told limit under which the pass runs to its end
    let whole = |mb: u64| run(mb).field("status") == "refuted";
    let (mut low, mut high) = (1u64, 8192u64);
    assert!(!whole(low) && whole(high), "the two ends of the search");
    while high - low > 1 {
        let mid = (low + high) / 2;
        if whole(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    // the least told limit under which the stage gets its buffer
    let buffered = |mb: u64| {
        let o = run(mb);
        !(o.field("status") == "no-room" && o.field("where") == "buffer")
    };
    let (mut none, mut some) = (1u64, high);
    assert!(!buffered(none), "a megabyte is no room for the buffer");
    while some - none > 1 {
        let mid = (none + some) / 2;
        if buffered(mid) {
            some = mid;
        } else {
            none = mid;
        }
    }
    assert!(some < high, "between the buffer ({} MB) and the whole pass ({} MB) there are the tables", some, high);
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for mb in some.saturating_sub(4).max(1)..high + 8 {
        let o = run(mb);
        let here = format!("told of a limit of {} MB (the pass runs to its end from {})", mb, high);
        match o.field("status").as_str() {
            "refuted" => {
                assert!(mb >= high, "{}: {:?}", here, o.line());
                assert_refuted(&o, &here);
                assert_eq!(o.counts(), free.counts(), "{}: the pass's line", here);
                *seen.entry("refuted".to_string()).or_default() += 1;
            }
            "no-room" => {
                assert!(mb < high, "{}: {:?}", here, o.line());
                // nothing derived: the search refutes the formula itself
                assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", here);
                *seen.entry(format!("no-room {}{} work {}", o.field("where"), o.field("at"), o.field("work"))).or_default() += 1;
            }
            other => panic!("{}: status {} {:?}", here, other, o.line()),
        }
    }
    eprintln!("the stage has its buffer from {} MB, the pass runs to its end from {} MB; outcomes {:?}", some, high, seen);
    // refused at the buffer, and at more than one table of the reading
    let tables = seen.keys().filter(|k| k.starts_with("no-room products")).count();
    assert!(seen.keys().any(|k| k.starts_with("no-room buffer")) && tables >= 2 && seen.contains_key("refuted"), "the refusals seen: {:?}", seen);
}

#[test]
fn the_incremental_test_mode_turns_the_pass_off() {
    // (src/assume.rs: a solver that is asked again runs without the stage)
    let fx = Fixture::new("tensor-inccnf");
    let (vars, clauses) = toy([2, 2, 4], 3, &|i, j, k| k == 2 * i + j, &all);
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
    let _ = vars;
    let o = solve(&cnf, &["--inccnf=1", "--structtensor=1"], false, plain());
    assert!(o.line().is_none(), "a line of the pass in the incremental mode:\n{}", o.stdout);
    assert!(o.stdout.contains("UNSATISFIABLE"), "the question's answer:\n{}", o.stdout);
}
