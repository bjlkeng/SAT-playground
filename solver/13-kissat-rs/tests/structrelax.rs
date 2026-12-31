//! Rows of relaxed constraints under a budget (beads SAT-playground-d96.76
//! and d96.77; src/structrelax.rs; `--structrelax`, off by default): a
//! relaxation literal b has the clauses (b x y) and (b -x -y), a budget "at
//! most k of the b" is a cardinality network that ends in a unit clause, and
//! the pairs (x, y) form rows. When fewer rows can go without a relaxation
//! than the budget leaves, the formula is refuted before the search, with a
//! cutting-planes derivation in the stage's VeriPB file.
//!
//! The toys are the ones of tools/relax_toy_proof.py: n rows of two variables
//! of which at most one may be "x" and one "y", and a double round robin of
//! four or six teams with a budget of breaks.
//!
//! What must hold: a toy whose budget is below what its rows need is refuted
//! with a proof the gate accepts, as written and in renamed copies; a toy
//! whose budget suffices is left to the search, and the search is then the
//! one without the pass, step for step (the work clock higher by the pass's
//! own work and by nothing else); with the option off there is no line; the
//! work limit cuts the pass at any point without harm; short of memory the
//! pass steps aside; a proof that cannot be written is no refutation.
//!
//! A budget equal to what the rows need (`--structrelaxtight`, 1 or 2): the
//! pass hands clauses to the search, each a kept line of the stage's VeriPB
//! file; the model printed is over the file's variables and satisfies the
//! file; a formula that the search then refutes passes both stages of the
//! gate; a changed clause among those handed over fails it; a cut, a proof
//! that cannot be written or a lack of memory hands over nothing.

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

/// A formula being written.
#[derive(Default, Clone)]
struct Enc {
    nv: i64,
    c: Vec<Vec<i64>>,
}

impl Enc {
    fn var(&mut self) -> i64 {
        self.nv += 1;
        self.nv
    }
    fn vars(&mut self, n: usize) -> Vec<i64> {
        (0..n).map(|_| self.var()).collect()
    }
    fn add(&mut self, c: &[i64]) {
        self.c.push(c.to_vec());
    }
}

/// How "at most k of these" is written; each kind ends in one unit clause.
#[derive(Clone, Copy, Debug)]
enum Net {
    /// outputs "at least j" of two halves, merged directly
    Totalizer,
    /// "at least j of the first i", one input at a time
    Counter,
    /// sorters of three inputs written subset by subset, merged by odd-even
    /// merges of comparators (the kind the break files hold)
    Sort3,
}

const NETS: [Net; 3] = [Net::Totalizer, Net::Counter, Net::Sort3];

fn direct(enc: &mut Enc, ls: &[i64]) -> Vec<i64> {
    let out = enc.vars(ls.len());
    for mask in 1u32..(1 << ls.len()) {
        let mut cl: Vec<i64> = (0..ls.len()).filter(|&i| mask >> i & 1 == 1).map(|i| -ls[i]).collect();
        cl.push(out[mask.count_ones() as usize - 1]);
        enc.add(&cl);
    }
    out
}

fn totalizer(enc: &mut Enc, ls: &[i64], k: usize) -> Vec<i64> {
    if ls.len() == 1 {
        return ls.to_vec();
    }
    let (l, r) = ls.split_at(ls.len() / 2);
    let (a, b) = (totalizer(enc, l, k), totalizer(enc, r, k));
    let n = ls.len().min(k + 1);
    let out = enc.vars(n);
    for i in 0..=a.len() {
        for j in 0..=b.len() {
            if (1..=n).contains(&(i + j)) {
                let mut cl = vec![out[i + j - 1]];
                if i > 0 {
                    cl.push(-a[i - 1]);
                }
                if j > 0 {
                    cl.push(-b[j - 1]);
                }
                enc.add(&cl);
            }
        }
    }
    out
}

fn counter(enc: &mut Enc, xs: &[i64], k: usize) -> Vec<i64> {
    let mut prev: Vec<i64> = Vec::new();
    for (i, &x) in xs.iter().enumerate() {
        let cur = enc.vars((i + 1).min(k + 1));
        for j in 0..cur.len() {
            if j < prev.len() {
                enc.add(&[-prev[j], cur[j]]);
            }
            if j == 0 {
                enc.add(&[-x, cur[0]]);
            } else if j - 1 < prev.len() {
                enc.add(&[-x, -prev[j - 1], cur[j]]);
            }
        }
        prev = cur;
    }
    prev
}

fn comparator(enc: &mut Enc, a: i64, b: i64) -> (i64, i64) {
    let (hi, lo) = (enc.var(), enc.var());
    enc.add(&[-a, hi]);
    enc.add(&[-b, hi]);
    enc.add(&[-a, -b, lo]);
    (hi, lo)
}

fn merge_sorted(enc: &mut Enc, a: &[i64], b: &[i64]) -> Vec<i64> {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    if a.len() == 1 && b.len() == 1 {
        let (hi, lo) = comparator(enc, a[0], b[0]);
        return vec![hi, lo];
    }
    let even = |v: &[i64]| v.iter().step_by(2).copied().collect::<Vec<i64>>();
    let odd = |v: &[i64]| v.iter().skip(1).step_by(2).copied().collect::<Vec<i64>>();
    let d = merge_sorted(enc, &even(a), &even(b));
    let e = merge_sorted(enc, &odd(a), &odd(b));
    let mut out = vec![d[0]];
    let mut i = 0;
    while i + 1 < d.len() || i < e.len() {
        if i + 1 < d.len() && i < e.len() {
            let (hi, lo) = comparator(enc, d[i + 1], e[i]);
            out.push(hi);
            out.push(lo);
        } else if i + 1 < d.len() {
            out.push(d[i + 1]);
        } else {
            out.push(e[i]);
        }
        i += 1;
    }
    out
}

fn sort3(enc: &mut Enc, ls: &[i64], k: usize) -> Vec<i64> {
    if ls.len() <= 3 {
        return if ls.len() > 1 { direct(enc, ls) } else { ls.to_vec() };
    }
    let (l, r) = ls.split_at(ls.len() / 2);
    let (a, b) = (sort3(enc, l, k), sort3(enc, r, k));
    let mut out = merge_sorted(enc, &a, &b);
    out.truncate(k + 1);
    out
}

/// "At most k of `xs`": the network and the unit clause on its output "at
/// least k + 1".
fn budget(enc: &mut Enc, xs: &[i64], k: usize, net: Net) {
    let out = match net {
        Net::Totalizer => totalizer(enc, xs, k),
        Net::Counter => counter(enc, xs, k),
        Net::Sort3 => sort3(enc, xs, k),
    };
    assert!(out.len() > k);
    enc.add(&[-out[k]]);
}

/// n rows of two variables x, y that differ unless b; at most one x is true
/// and at most one y; at most k of the b. A model exists exactly when k is
/// n - 2 or more. The variables: x 1..n, y n+1..2n, b 2n+1..3n.
fn toy_rows(n: usize, k: usize, net: Net) -> Enc {
    let mut enc = Enc::default();
    let (x, y, b) = (enc.vars(n), enc.vars(n), enc.vars(n));
    for i in 0..n {
        enc.add(&[b[i], x[i], y[i]]);
        enc.add(&[b[i], -x[i], -y[i]]);
    }
    for i in 0..n {
        for j in 0..i {
            enc.add(&[-x[i], -x[j]]);
            enc.add(&[-y[i], -y[j]]);
        }
    }
    budget(&mut enc, &b, k, net);
    enc
}

/// n rows, six or more; at most one x is true, and at most one of y4 .. yn;
/// at most k of the b. The n x patterns are one set, the patterns of
/// y4 .. yn one, and those of y1, y2, y3 each a set of its own: five sets for
/// n rows, a bound of n - 5. The variables: x 1..n, y n+1..2n, b 2n+1..3n.
fn toy_lone_patterns(n: usize, k: usize, net: Net) -> Enc {
    let mut enc = Enc::default();
    let (x, y, b) = (enc.vars(n), enc.vars(n), enc.vars(n));
    for i in 0..n {
        enc.add(&[b[i], x[i], y[i]]);
        enc.add(&[b[i], -x[i], -y[i]]);
        for j in 0..i {
            enc.add(&[-x[i], -x[j]]);
            if j >= 3 {
                enc.add(&[-y[i], -y[j]]);
            }
        }
    }
    budget(&mut enc, &b, k, net);
    enc
}

/// Three rows with at most one x true and nothing said of the y: the three
/// x patterns are one set and each y pattern a set of its own, four sets for
/// three rows. Rows less sets is below zero: no bound, whatever the budget.
fn toy_few_exclusions(k: usize, net: Net) -> Enc {
    let mut enc = Enc::default();
    let (x, y, b) = (enc.vars(3), enc.vars(3), enc.vars(3));
    for i in 0..3 {
        enc.add(&[b[i], x[i], y[i]]);
        enc.add(&[b[i], -x[i], -y[i]]);
        for j in 0..i {
            enc.add(&[-x[i], -x[j]]);
        }
    }
    budget(&mut enc, &b, k, net);
    enc
}

/// `toy_lone_patterns` of six rows with a totalizer, and one more unit
/// clause, inside the network: "at least one of b1, b2, b3" is false. That is
/// a second budget, of 0, over three rows whose cover needs four sets (the
/// shape the orchestrator's perturbed copies of the small break files had).
fn toy_unit_inside(k: usize) -> Enc {
    let mut enc = toy_lone_patterns(6, k, Net::Totalizer);
    // the one variable of the network that b1 (variable 13) alone implies
    let inner: Vec<i64> = enc.c.iter().filter(|c| c.len() == 2 && c.contains(&-13)).flat_map(|c| c.iter().copied()).filter(|&l| l > 18).collect();
    assert_eq!(inner.len(), 1, "one clause (-b1 v) in the network");
    enc.add(&[-inner[0]]);
    enc
}

/// n rows, each a chain of `len` + 1 variables in which neighbours differ
/// unless the relaxation literal between them is true. The first variables of
/// two rows are never both true, and neither are the second ones; at most
/// n - 2 of the relaxation literals are true. The patterns fall into two
/// sets, so the budget equals the bound, and no two relaxation literals of a
/// row can both be true: n len (len - 1) / 2 two-literal clauses for the
/// search from a formula of about 9 n len clauses.
fn toy_long_rows(n: usize, len: usize, net: Net) -> Enc {
    let mut enc = Enc::default();
    let x: Vec<Vec<i64>> = (0..n).map(|_| enc.vars(len + 1)).collect();
    let b: Vec<Vec<i64>> = (0..n).map(|_| enc.vars(len)).collect();
    for r in 0..n {
        for i in 0..len {
            enc.add(&[b[r][i], x[r][i], x[r][i + 1]]);
            enc.add(&[b[r][i], -x[r][i], -x[r][i + 1]]);
        }
        for s in 0..r {
            enc.add(&[-x[r][0], -x[s][0]]);
            enc.add(&[-x[r][1], -x[s][1]]);
        }
    }
    let all: Vec<i64> = b.iter().flatten().copied().collect();
    budget(&mut enc, &all, n - 2, net);
    enc
}

/// A double round robin of n teams in 2 (n - 1) rounds, written the way the
/// break files are: g(i,j,r) "i plays j at home in round r", h(t,r) "t is at
/// home in round r", b(t,r) "t plays at the same kind of venue in rounds r
/// and r + 1", at most k of the b; every two teams meet once in each half.
/// `triple` adds a second constraint over the b. A model needs 2 (n - 2) of
/// the b.
fn toy_break(n: usize, k: usize, net: Net, triple: bool) -> Enc {
    let mut enc = Enc::default();
    let half = n - 1;
    let rounds = 2 * half;
    let mut g = vec![vec![vec![0i64; rounds]; n]; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                for r in 0..rounds {
                    g[i][j][r] = enc.var();
                }
            }
        }
    }
    let h: Vec<Vec<i64>> = (0..n).map(|_| enc.vars(rounds)).collect();
    let b: Vec<Vec<i64>> = (0..n).map(|_| enc.vars(rounds - 1)).collect();
    for i in 0..n {
        for j in 0..n {
            if i != j {
                for r in 0..rounds {
                    enc.add(&[-g[i][j][r], h[i][r]]);
                    enc.add(&[-g[i][j][r], -h[j][r]]);
                }
            }
        }
    }
    for t in 0..n {
        for r in 0..rounds {
            let mut games: Vec<i64> = (0..n).filter(|&j| j != t).map(|j| g[t][j][r]).collect();
            games.extend((0..n).filter(|&j| j != t).map(|j| g[j][t][r]));
            enc.add(&games);
            for a in 0..games.len() {
                for c in 0..a {
                    enc.add(&[-games[a], -games[c]]);
                }
            }
        }
    }
    for i in 0..n {
        for j in 0..n {
            if i != j {
                enc.add(&g[i][j]);
            }
            if i < j {
                for hh in 0..2 {
                    let mut meet: Vec<i64> = Vec::new();
                    for r in hh * half..(hh + 1) * half {
                        meet.push(g[i][j][r]);
                        meet.push(g[j][i][r]);
                    }
                    enc.add(&meet);
                }
            }
        }
    }
    for t in 0..n {
        for r in 0..rounds - 1 {
            enc.add(&[b[t][r], h[t][r], h[t][r + 1]]);
            enc.add(&[b[t][r], -h[t][r], -h[t][r + 1]]);
        }
    }
    if triple {
        let any = enc.vars(rounds - 1);
        for r in 0..rounds - 1 {
            let mut some = vec![-any[r]];
            for t in 0..n {
                enc.add(&[any[r], -b[t][r]]);
                some.push(b[t][r]);
            }
            enc.add(&some);
        }
        for r in 0..rounds - 3 {
            enc.add(&[-any[r], -any[r + 1], -any[r + 2]]);
        }
    }
    let all: Vec<i64> = b.iter().flatten().copied().collect();
    budget(&mut enc, &all, k, net);
    enc
}

/// The same formula in another dress: variables renamed, about a third of
/// them flipped, clauses and the literals inside them in another order.
fn shuffled(enc: &Enc, seed: u64) -> Enc {
    let vars = enc.nv as usize;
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
    let mut out: Vec<Vec<i64>> = enc
        .c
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
    Enc { nv: enc.nv, c: out }
}

/// Nothing is handed to the search at a budget equal to the bound: the pass
/// that refutes, and nothing more.
const BARE: &str = "--structrelaxtight=0";

struct Outcome {
    stdout: String,
    stderr: String,
    /// The exit code; -1 when a signal ended the process.
    code: i32,
}

impl Outcome {
    /// The fields of the pass's `c structrelax` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structrelax "))?;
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
    /// (budget, rows, sets, bound, split) of the line.
    fn found(&self) -> (u64, u64, u64, u64, u64) {
        (self.number("budget"), self.number("rows"), self.number("sets"), self.number("bound"), self.number("split"))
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
/// engines of the shipped defaults off (the pass alone in the stage);
/// otherwise the shipped defaults. The pass is off unless `options` name it:
/// these tests were written while it was off by default, and since it is on
/// by default (2026-12-24, bead SAT-playground-d96.122) this helper gives
/// its 0 unless the options name it (`the_pass_is_on_by_default` runs the
/// binary with nothing given, through `run_binary`).
fn solve(cnf: &Path, options: &[&str], stock: bool, limits: Limits) -> Outcome {
    let named = options.iter().any(|o| o.starts_with("--structrelax="));
    let mut all: Vec<&str> = if named { Vec::new() } else { vec!["--structrelax=0"] };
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
    // its heading and the three lines of its end are the stage's
    assert_eq!(pbp.lines().count() as u64, o.number("proof_lines") + 4, "{}: the lines in the file", what);
    assert_eq!(gate(cnf, proof), "ok", "{}: the gate", what);
}

#[test]
fn rows_short_of_their_budget_are_refuted_with_a_checked_proof_and_the_rest_is_left_alone() {
    let fx = Fixture::new("relax-toys");
    // (the toy; refuted: the budget, rows, sets, bound and split of the line; else the status)
    let mut cases: Vec<(String, Enc, Result<(u64, u64, u64, u64, u64), &str>)> = Vec::new();
    for net in NETS {
        // the toy of the write-up: four rows, at most two without a relaxation
        cases.push((format!("four rows, budget 1, {:?}", net), toy_rows(4, 1, net), Ok((1, 4, 1, 3, 1))));
        cases.push((format!("four rows, budget 2, {:?}", net), toy_rows(4, 2, net), Err("tight")));
        cases.push((format!("four rows, budget 3, {:?}", net), toy_rows(4, 3, net), Err("loose")));
        cases.push((format!("seven rows, budget 4, {:?}", net), toy_rows(7, 4, net), Ok((4, 7, 1, 6, 1))));
        // four teams: eight rows (a team's half) in four sets
        cases.push((format!("four teams, budget 3, {:?}", net), toy_break(4, 3, net, false), Ok((3, 8, 4, 4, 2))));
        cases.push((format!("four teams, budget 4, {:?}", net), toy_break(4, 4, net, false), Err("tight")));
    }
    cases.push(("four teams, budget 6".to_string(), toy_break(4, 6, Net::Sort3, false), Err("loose")));
    cases.push(("four teams, budget 3, a second constraint".to_string(), toy_break(4, 3, Net::Sort3, true), Ok((3, 8, 4, 4, 2))));
    cases.push(("six teams, budget 7".to_string(), toy_break(6, 7, Net::Sort3, false), Ok((7, 12, 4, 8, 2))));
    cases.push(("six teams, budget 7, a second constraint".to_string(), toy_break(6, 7, Net::Totalizer, true), Ok((7, 12, 4, 8, 2))));
    // an output of the network whose count is above the root's: "both of the
    // first pair and both of the second" of eight rows, feeding the root
    let mut high = toy_rows(8, 1, Net::Totalizer);
    let root = -high.c.iter().find(|c| c.len() == 1).unwrap()[0];
    let two: Vec<i64> = high.c.iter().filter(|c| c.len() == 3 && ((c.contains(&-17) && c.contains(&-18)) || (c.contains(&-19) && c.contains(&-20)))).map(|c| *c.iter().find(|&&l| l > 0).unwrap()).collect();
    assert_eq!(two.len(), 2);
    high.nv += 1;
    let top = high.nv;
    high.c.push(vec![-two[0], -two[1], top]);
    high.c.push(vec![-top, root]);
    cases.push(("eight rows, budget 1, an output above the root's count".to_string(), high, Ok((1, 8, 1, 7, 1))));
    // sets of one pattern: eight rows in five sets (in four when the budget
    // is 2: the budget itself then excludes more pairs of patterns)
    for net in NETS {
        cases.push((format!("eight rows, three patterns alone, budget 2, {:?}", net), toy_lone_patterns(8, 2, net), Ok((2, 8, 4, 4, 1))));
        cases.push((format!("eight rows, three patterns alone, budget 3, {:?}", net), toy_lone_patterns(8, 3, net), Err("tight bound")));
        // more sets than rows is no bound: a budget of 0 is not "equal to a bound of 0"
        cases.push((format!("three rows in four sets, budget 0, {:?}", net), toy_few_exclusions(0, net), Err("loose sets")));
    }
    cases.push(("three rows in four sets, budget 1".to_string(), toy_few_exclusions(1, Net::Totalizer), Err("loose sets")));
    // a unit clause inside the network is a second budget, of 0, without a
    // bound; the first budget is below its bound, equal to it, above it
    cases.push(("six rows, budget 0, a unit clause inside the network".to_string(), toy_unit_inside(0), Ok((0, 6, 3, 3, 1))));
    cases.push(("six rows, budget 1, a unit clause inside the network".to_string(), toy_unit_inside(1), Err("tight bound")));
    cases.push(("six rows, budget 3, a unit clause inside the network".to_string(), toy_unit_inside(3), Err("loose bound")));
    // as many sets as rows at a budget of 0: a true equality
    cases.push(("two rows, budget 0".to_string(), toy_rows(2, 0, Net::Sort3), Err("tight bound")));
    for (n, (what, enc, want)) in cases.iter().enumerate() {
        let cnf = fx.path(&format!("toy{}.cnf", n));
        write_cnf(&cnf, enc.nv as usize, &enc.c);
        let proof = fx.path(&format!("toy{}.drat", n));
        let o = solve(&cnf, &["--structrelax=1", BARE], true, with_proof(&proof));
        match want {
            Ok(found) => {
                assert_refuted(&o, &cnf, &proof, what);
                assert_eq!(o.found(), *found, "{}: {:?}", what, o.line());
                assert_eq!(o.number("work"), o.workclock()["work"], "{}: the pass's work is the run's", what);
            }
            Err(status) => {
                // (the status, or the status and the place)
                let got = if status.contains(' ') { format!("{} {}", o.field("status"), o.field("where")) } else { o.field("status") };
                assert_eq!(got, *status, "{}: {:?}", what, o.line());
                assert_model(&o, &enc.c, what);
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: the pass derived something", what);
            }
        }
        // with the shipped defaults around it: the same answer, and whatever
        // refuted it is accepted by the gate
        let proof = fx.path(&format!("toy{}.shipped.drat", n));
        let o = solve(&cnf, &["--structrelax=1", BARE], false, with_proof(&proof));
        assert!(o.line().is_some(), "{}: no line with the shipped defaults", what);
        if want.is_ok() {
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, the shipped defaults", what);
            assert_eq!(gate(&cnf, &proof), "ok", "{}, the shipped defaults: {:?}", what, o.line());
        } else {
            assert_model(&o, &enc.c, what);
        }
        // off, which is the default: no line, with the stock list and with
        // the shipped defaults
        for stock in [true, false] {
            let off = solve(&cnf, &[], stock, Limits::default());
            assert!(off.line().is_none(), "{}: a line with the option off", what);
            let off = solve(&cnf, &["--structrelax=0"], stock, Limits::default());
            assert!(off.line().is_none(), "{}: a line with --structrelax=0", what);
        }
    }
}

#[test]
fn the_pass_is_on_by_default() {
    // (on by default since 2026-12-24, the owner's call: bead
    // SAT-playground-d96.122) With no option at all the run is the run given
    // --structrelax=1: the answer, the pass's line, every field of the work
    // clock and the proof files; given --structrelax=0 there is no line of
    // the pass. The cutting-planes pass and the implied pairs come before it
    // in the stage and answer toys this small (the implied pairs refute
    // "short"), so all three runs give their 0.
    let fx = Fixture::new("relax-default");
    let told = |o: &Outcome| -> Vec<String> {
        o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structrelax ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    let mut refuted = 0;
    for (name, enc) in [("rows", toy_rows(6, 4, Net::Sort3)), ("teams", toy_break(4, 4, Net::Counter, false)), ("short", toy_rows(5, 1, Net::Totalizer))] {
        let cnf = fx.path(&format!("{}.cnf", name));
        write_cnf(&cnf, enc.nv as usize, &enc.c);
        let (plain, given, zero) = (fx.path("plain.drat"), fx.path("given.drat"), fx.path("zero.drat"));
        let a = run_binary(&cnf, &["--structplanes=0", "--structexcl=0"], false, with_proof(&plain));
        let b = run_binary(&cnf, &["--structplanes=0", "--structexcl=0", "--structrelax=1"], false, with_proof(&given));
        let c = run_binary(&cnf, &["--structplanes=0", "--structexcl=0", "--structrelax=0"], false, with_proof(&zero));
        assert!(a.line().is_some(), "{}: no line of the pass with no option:\n{}", name, a.stdout);
        assert!(c.line().is_none(), "{}: a line of the pass with --structrelax=0", name);
        assert_eq!(told(&a), told(&b), "{}: no option against --structrelax=1", name);
        for tail in ["", ".pbp", ".derived.cnf"] {
            let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
            assert_eq!(file(&plain), file(&given), "{}: proof file {:?}", name, tail);
        }
        if a.field("status") == "refuted" {
            // assert_refuted without its count of lines: under the defaults
            // the symmetry pass writes its own lines into the stage's proof
            // before this pass does (six on "short"), so the file holds more
            // than the pass's lines and the four of the stage
            assert_eq!((a.answer(), a.code), ("UNSATISFIABLE", 20), "{}", name);
            let wc = a.workclock();
            assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: the search ran", name);
            let pbp = fs::read_to_string(format!("{}.pbp", plain.display())).unwrap_or_else(|e| panic!("{}: the stage's proof: {}", name, e));
            assert!(pbp.ends_with("rup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"), "{}: the proof's end:\n{}", name, &pbp[pbp.len().saturating_sub(300)..]);
            assert!(pbp.lines().count() as u64 >= a.number("proof_lines") + 4, "{}: the lines in the file", name);
            assert_eq!(gate(&cnf, &plain), "ok", "{}: the gate", name);
            refuted += 1;
        } else {
            assert_model(&a, &enc.c, name);
        }
    }
    assert!(refuted > 0, "no toy refuted by the pass under the defaults");
}

#[test]
fn the_incremental_test_mode_turns_the_pass_off() {
    // The test mode for assumptions (--inccnf=1) runs with the structure
    // stage off (src/assume.rs, `inccnf_options`): the pass's option, given
    // by name, is turned off with a message like every other option of the
    // stage, no line of the pass is printed and no file of the stage is
    // written. The toy is one the pass refutes; here its one question is
    // answered by the search.
    let fx = Fixture::new("relax-inccnf");
    let enc = toy_rows(4, 1, Net::Totalizer);
    let icnf = fx.path("short.icnf");
    let mut text = String::from("p inccnf\n");
    for c in &enc.c {
        text.push_str(&format!("{} 0\n", c.iter().map(|l| l.to_string()).collect::<Vec<_>>().join(" ")));
    }
    text.push_str("a 1 0\n");
    fs::write(&icnf, text).unwrap();
    let proof = fx.path("short.drat");
    let o = solve(&icnf, &["--inccnf=1", "--structrelax=1"], false, with_proof(&proof));
    let told = o.stdout.lines().find(|l| l.contains("incremental mode: turned off")).unwrap_or_else(|| panic!("no message of the test mode:\n{}\n{}", o.stdout, o.stderr));
    assert!(told.split(|c: char| !c.is_ascii_alphanumeric()).any(|w| w == "structrelax"), "the pass is not turned off: {}", told);
    assert!(o.line().is_none(), "a line of the pass in the test mode");
    assert!(o.stdout.lines().any(|l| l == "q 1 UNSATISFIABLE"), "the question's answer:\n{}\n{}", o.stdout, o.stderr);
    for tail in [".pbp", ".derived.cnf"] {
        assert!(!Path::new(&format!("{}{}", proof.display(), tail)).exists(), "a file of the stage: {}", tail);
    }
}

#[test]
fn renamed_copies_come_out_the_same() {
    let fx = Fixture::new("relax-renamed");
    for (name, enc, found) in [
        ("rows", toy_rows(6, 3, Net::Sort3), (3, 6, 1, 5, 1)),
        ("rows-counter", toy_rows(8, 5, Net::Counter), (5, 8, 1, 7, 1)),
        ("teams", toy_break(4, 3, Net::Totalizer, false), (3, 8, 4, 4, 2)),
        ("teams-second", toy_break(4, 3, Net::Sort3, true), (3, 8, 4, 4, 2)),
    ] {
        for seed in 0..5u64 {
            let what = format!("{}, copy {}", name, seed);
            let dressed = shuffled(&enc, seed);
            let cnf = fx.path(&format!("{}{}.cnf", name, seed));
            write_cnf(&cnf, dressed.nv as usize, &dressed.c);
            let proof = fx.path(&format!("{}{}.drat", name, seed));
            let o = solve(&cnf, &["--structrelax=1", BARE], true, with_proof(&proof));
            assert_refuted(&o, &cnf, &proof, &what);
            assert_eq!(o.found(), found, "{}", what);
        }
    }
}

#[test]
fn a_tampered_proof_fails_the_gate() {
    // the gate is the judge of these tests: it has to turn down the pass's
    // proof for a formula that is not the one it was written for (the unit
    // clause of the budget taken out: that formula has a model)
    let fx = Fixture::new("relax-tampered");
    let enc = toy_rows(5, 2, Net::Sort3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, enc.nv as usize, &enc.c);
    let proof = fx.path("toy.drat");
    let o = solve(&cnf, &["--structrelax=1", BARE], true, with_proof(&proof));
    assert_refuted(&o, &cnf, &proof, "five rows, budget 2");
    let mut other = enc.c.clone();
    let k = other.iter().position(|c| c.len() == 1).expect("the budget's unit clause");
    other[k] = vec![1, -1];
    let cnf2 = fx.path("other.cnf");
    write_cnf(&cnf2, enc.nv as usize, &other);
    let o = solve(&cnf2, &[], true, Limits::default());
    assert_eq!(o.answer(), "SATISFIABLE", "the formula without that clause has a model");
    assert_ne!(gate(&cnf2, &proof), "ok", "the gate took a proof for another formula");
    // and one line of the proof changed: the budget claimed one lower than
    // the network gives (the row count of a `pol` line's last factor)
    let pbp = fx.path("toy.drat.pbp");
    let text = fs::read_to_string(&pbp).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let at = lines.iter().rposition(|l| l.starts_with("rup 1 ~x") && l.split_whitespace().count() == 6).expect("the unit line of the root's count");
    let mut changed: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    // "not (at least m inputs)" turned into "at least m inputs": not implied
    changed[at] = changed[at].replacen("~x", "x", 1);
    fs::write(&pbp, changed.join("\n") + "\n").unwrap();
    assert_ne!(gate(&cnf, &proof), "ok", "the gate took a proof with a false line");
}

#[test]
fn a_decline_is_the_same_search() {
    let fx = Fixture::new("relax-declined");
    // (the formula, and the status the pass ends with)
    let mut cases: Vec<(String, Enc, &str)> = vec![
        ("six rows, budget 4".to_string(), toy_rows(6, 4, Net::Sort3), "tight"),
        ("six rows, budget 5".to_string(), toy_rows(6, 5, Net::Counter), "loose"),
        ("four teams, budget 4".to_string(), toy_break(4, 4, Net::Totalizer, false), "tight"),
        ("four teams, budget 4, a second constraint".to_string(), toy_break(4, 4, Net::Sort3, true), "tight"),
        ("four teams, budget 9".to_string(), toy_break(4, 9, Net::Counter, false), "loose"),
    ];
    // the rows without their budget's unit clause: no budget is read
    let mut open = toy_rows(6, 2, Net::Totalizer);
    open.c.retain(|c| c.len() != 1);
    cases.push(("six rows, no unit clause".to_string(), open, "none"));
    for (what, enc, status) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, enc.nv as usize, &enc.c);
        for stock in [true, false] {
            for proof in [None, Some(fx.path("case.drat"))] {
                let here = format!("{} ({}, {})", what, if stock { "the pass alone" } else { "the shipped defaults" }, if proof.is_some() { "with a proof file" } else { "no proof file" });
                let limits = proof.as_deref().map_or(Limits::default(), with_proof);
                let on = solve(&cnf, &["--structrelax=1", BARE], stock, limits);
                let off = solve(&cnf, &[], stock, limits);
                assert!(off.line().is_none(), "{}", here);
                assert_eq!(on.field("status"), *status, "{}: {:?}", here, on.line());
                let work = on.number("work");
                assert_same_search(&on, &off, work, &here);
                assert_model(&on, &enc.c, &here);
                if *status == "none" {
                    continue;
                }
                assert!(work > 0, "{}: the pass's work is counted", here);
                // cut at half its work: still the same search
                let cut = solve(&cnf, &["--structrelax=1", BARE, &format!("--structrelaxticks={}", work / 2000)], stock, limits);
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
    let php = fx.path("php.cnf");
    common::php(6, &php);
    for (cnf, name) in [(&random, "random 3-SAT"), (&php, "seven pigeons in six holes")] {
        for stock in [true, false] {
            let on = solve(cnf, &["--structrelax=1", BARE], stock, Limits::default());
            let off = solve(cnf, &[], stock, Limits::default());
            let here = format!("{} (stock {})", name, stock);
            assert!(matches!(on.field("status").as_str(), "none" | "skipped"), "{}: {:?}", here, on.line());
            let work = if on.field("status") == "none" { on.number("work") } else { 0 };
            assert_same_search(&on, &off, work, &here);
        }
    }
}

#[test]
fn where_the_stage_does_not_run_the_pass_says_so_and_stays_out() {
    let fx = Fixture::new("relax-off");
    let enc = toy_rows(5, 2, Net::Sort3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, enc.nv as usize, &enc.c);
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
            let mut options: Vec<&str> = vec!["--structrelax=1", BARE];
            options.extend_from_slice(extra);
            let on = solve(&cnf, &options, stock, limits);
            let off = solve(&cnf, extra, stock, limits);
            assert!(on.stdout.lines().any(|l| l == format!("c structrelax {}", line)), "{}: wanted {}, got {:?}", here, line, on.line());
            assert_eq!(on.answer(), off.answer(), "{}", here);
            assert_same_search(&on, &off, 0, &here);
        }
    }
    // another pass that refutes first keeps its refutation (pigeons written
    // pairwise: the matching pass of the shipped defaults refutes them)
    let php = fx.path("php.cnf");
    common::php(4, &php);
    let o = solve(&php, &["--structrelax=1", BARE], false, with);
    assert!(o.stdout.lines().any(|l| l == "c structrelax status=skipped where=refuted-before"), "{:?}\n{}", o.line(), o.stdout);
    assert_eq!(gate(&php, &proof), "ok");
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("relax-sweep");
    for (name, enc, whole, stop, tight) in [
        ("six teams, budget 7", toy_break(6, 7, Net::Sort3, false), "refuted", "--conflicts=2000", BARE),
        ("four teams, budget 4", toy_break(4, 4, Net::Totalizer, false), "tight", "--conflicts=1000000", BARE),
        ("four teams, budget 4, clauses for the search", toy_break(4, 4, Net::Sort3, false), "tight", "--conflicts=1000000", "--structrelaxtight=2"),
    ] {
        let what = name.to_string();
        let cnf = fx.path("sweep.cnf");
        write_cnf(&cnf, enc.nv as usize, &enc.c);
        let proof = fx.path("sweep.drat");
        let free = solve(&cnf, &["--structrelax=1", tight, stop], true, with_proof(&proof));
        assert_eq!(free.field("status"), whole, "{}: {:?}", what, free.line());
        assert_eq!(free.field("where") == "derived", tight != BARE, "{}: {:?}", what, free.line());
        let full = free.number("work");
        assert!(full >= 3000, "{}: a toy of {} ticks is too small for this sweep", what, full);
        let fields = free.line().unwrap();
        // (the pass counts its work in units, eight to a tick, and its line
        // gives the ticks rounded down: its whole work is up to seven units
        // more than `full` ticks, so a limit of exactly `full` ticks may cut it)
        // every limit from none to past the pass's whole work, in the
        // option's unit (1,000 ticks)
        let top = full / 1000 + 2;
        let mut whole_from: Option<u64> = None;
        for limit in 0..=top {
            let o = solve(&cnf, &["--structrelax=1", tight, stop, &format!("--structrelaxticks={}", limit)], true, with_proof(&proof));
            let here = format!("{}: a limit of {}K (the pass takes {})", what, limit, full);
            assert!(o.number("work") <= limit * 1000, "{}: the pass ran to {}", here, o.number("work"));
            match o.field("status").as_str() {
                "limit" => {
                    assert!(whole_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                    assert!(limit * 1000 <= full, "{}: cut with room for all of it", here);
                    assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: something written", here);
                    if whole == "tight" {
                        assert_model(&o, &enc.c, &here);
                    } else {
                        assert!(matches!(o.code, 20 | 0), "{}: exit code {}", here, o.code);
                    }
                }
                status => {
                    assert_eq!(status, whole, "{}: {:?}", here, o.line());
                    assert_eq!(o.line().unwrap(), fields, "{}: every count of the whole run", here);
                    if whole == "tight" {
                        assert_model(&o, &enc.c, &here);
                    }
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
            let o = solve(&cnf, &["--structrelax=1", tight, stop], true, Limits { ticks: Some(ticks), proof: with_proof(&proof).proof, ..Limits::default() });
            let here = format!("{}: a tick limit of {} (the pass takes {})", what, ticks, full);
            assert!(o.number("work") <= ticks, "{}: the pass ran to {}", here, o.number("work"));
            // (at exactly `full` ticks either: the units below a tick)
            if ticks > full || (ticks == full && o.field("status") != "limit") {
                assert_eq!(o.line().unwrap(), fields, "{}", here);
            } else {
                assert_eq!(o.field("status"), "limit", "{}: {:?}", here, o.line());
                assert!(!o.stdout.contains("derived clause"), "{}: a clause handed over by a pass that was cut", here);
                assert!(o.code != 20 || whole == "refuted", "{}: a refutation of a formula with a model", here);
                if o.code == 10 {
                    assert_model(&o, &enc.c, &here);
                }
            }
            ticks += step;
        }
    }
}

#[test]
fn with_no_proof_file_the_pass_refutes_by_its_own_check() {
    let fx = Fixture::new("relax-no-proof");
    for enc in [toy_rows(7, 3, Net::Sort3), toy_break(4, 3, Net::Counter, true), toy_break(6, 7, Net::Totalizer, false)] {
        let cnf = fx.path("toy.cnf");
        write_cnf(&cnf, enc.nv as usize, &enc.c);
        let o = solve(&cnf, &["--structrelax=1", BARE], true, Limits::default());
        assert_eq!((o.field("status"), o.field("proof_lines")), ("refuted".to_string(), "0".to_string()), "{:?}", o.line());
        assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20));
        // the same counts as with a proof file, and the same work: the
        // proof's lines are counted and paid for either way
        let proof = fx.path("toy.drat");
        let p = solve(&cnf, &["--structrelax=1", BARE], true, with_proof(&proof));
        for name in ["units", "ternary", "candidates", "walked", "budgets", "inputs", "heads", "nodes", "chains", "floor", "budget", "split", "rows", "sets", "bound", "probes", "cases"] {
            assert_eq!(o.field(name), p.field(name), "{}", name);
        }
        assert!(p.number("proof_lines") > 50);
        assert_eq!(o.number("work"), p.number("work"));
    }
}

#[test]
fn a_proof_that_cannot_be_written_is_no_refutation() {
    // the run may write 2,000 bytes to a file and no more; the pass's lines
    // for six teams are far more
    let fx = Fixture::new("relax-full");
    let enc = toy_break(6, 7, Net::Sort3, false);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, enc.nv as usize, &enc.c);
    let proof = fx.path("toy.drat");
    let whole = solve(&cnf, &["--structrelax=1", BARE, "--conflicts=0", "--preprocess=0"], true, with_proof(&proof));
    assert_eq!(whole.field("status"), "refuted", "the test needs the refutation: {:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 4000);
    let limits = Limits { file_size: Some(2000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &["--structrelax=1", BARE, "--conflicts=0", "--preprocess=0"], true, limits);
    assert_eq!((o.field("status"), o.field("where")), ("proof-failed".to_string(), "proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    assert_ne!(o.answer(), "UNSATISFIABLE", "an answer without its proof:\n{}", o.stdout);
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
}

#[test]
fn the_same_run_gives_the_same_line_every_time() {
    let fx = Fixture::new("relax-again");
    let dressed = shuffled(&toy_break(4, 3, Net::Sort3, true), 3);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, dressed.nv as usize, &dressed.c);
    let first = solve(&cnf, &["--structrelax=1", BARE], true, Limits::default());
    assert_eq!(first.field("status"), "refuted", "{:?}", first.line());
    for _ in 0..3 {
        let again = solve(&cnf, &["--structrelax=1", BARE], true, Limits::default());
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
/// least the solver starts with until the pass has had all the room it wants
/// three times in a row. What must hold at every limit: the run ends with a
/// right answer, or dies on an allocation while no step of ours runs and only
/// where the run without the pass is at its own edge (the rule of
/// tests/room_steps.rs: within an eighth and a megabyte of what that run
/// needs); the pass's line says what it says with all the room it wants, or
/// `no-room`; and `refuted` comes with no search. Both outcomes must be seen.
fn sweep_limits(fx: &Fixture, name: &str, vars: usize, clauses: &[Vec<i64>], tight: &str, whole: &str, has_model: bool) {
    let cnf = fx.path(&format!("{}.cnf", name));
    write_cnf(&cnf, vars, clauses);
    let one = fx.path("one.cnf");
    fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let right = if has_model { 10 } else { 20 };
    let under = |bytes: u64| Limits { address_space: Some(bytes), ..Limits::default() };
    for stock in [true, false] {
        let what = format!("{} ({})", name, if stock { "the pass alone" } else { "the shipped defaults" });
        let free = solve(&cnf, &["--structrelax=1", tight], stock, Limits::default());
        assert_eq!((free.field("status").as_str(), free.code), (whole, right), "{}, no limit: {:?}", what, free.line());
        // (with the shipped defaults another pass may have settled it first)
        assert!(tight == BARE || !stock || free.field("where") == "derived", "{}, no limit: {:?}", what, free.line());
        let start = least_limit(&|bytes| solve(&one, &[], stock, under(bytes)), 10, "a formula of one clause");
        let floor = least_limit(&|bytes| solve(&cnf, &[], stock, under(bytes)), right, &format!("{}, the pass off", what));
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        let (mut mb, mut quiet) = (start, 0);
        while quiet < 3 {
            assert!(mb < 4096, "{}: still short of room at 4 GB: {:?}", what, seen);
            let o = solve(&cnf, &["--structrelax=1", tight], stock, under(mb << 20));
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
    let fx = Fixture::new("relax-room");
    // tables that come from the formula's size: the toy, and one more clause
    // over two variables numbered 300,000 higher (the pass's tables by
    // literal, megabytes, for a formula of a few hundred clauses)
    let enc = toy_break(4, 3, Net::Sort3, false);
    let mut clauses = enc.c.clone();
    clauses.push(vec![enc.nv + 300_000, enc.nv + 300_001]);
    sweep_limits(&fx, "high", enc.nv as usize + 300_001, &clauses, BARE, "refuted", false);
    let enc = toy_break(4, 4, Net::Totalizer, false);
    let mut clauses = enc.c.clone();
    clauses.push(vec![enc.nv + 300_000, enc.nv + 300_001]);
    sweep_limits(&fx, "high-fits", enc.nv as usize + 300_001, &clauses, BARE, "tight", true);
    // and with the clauses for the search at a budget equal to the bound
    sweep_limits(&fx, "high-even", enc.nv as usize + 300_001, &clauses, "--structrelaxtight=2", "tight", true);
    // clauses for the search that need megabytes, from a small formula: four
    // rows of 200 relaxation literals give 79,600 two-literal clauses (and
    // the pattern variables' clauses), where the formula has 7,000. The room
    // for them is the pass's to ask for, down to what the solver needs to
    // hold them: under a limit where they do not fit the pass hands nothing
    // over, and the run goes on as the run without it
    let enc = toy_long_rows(4, 200, Net::Totalizer);
    sweep_limits(&fx, "long-rows", enc.nv as usize, &enc.c, "--structrelaxtight=2", "tight", true);
}

// -- a budget equal to the bound: clauses for the search ----------------------

/// The VeriPB stage of the gate alone, for a run that did not end in a
/// refutation: every line of the stage's proof holds, and the clauses the
/// stage handed to the search are the lines the proof keeps. "ok" or why not.
fn stream(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let code = "import sys; sys.path.insert(0, sys.argv[1]); import proof_gate; print(proof_gate.check_stream(sys.argv[2], sys.argv[3]))";
    let out = Command::new("python3").arg("-c").arg(code).arg(root.join("tools")).arg(cnf).arg(proof).output().expect("run proof_gate.check_stream");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// The clauses of the file of derived clauses beside a proof.
fn handed_over(proof: &Path) -> Vec<Vec<i64>> {
    let text = fs::read_to_string(format!("{}.derived.cnf", proof.display())).expect("the derived clauses");
    text.lines().filter(|l| !l.starts_with('p') && !l.starts_with('c')).map(|l| l.split_whitespace().map(|t| t.parse::<i64>().unwrap()).filter(|&x| x != 0).collect()).collect()
}

/// n + 1 pigeons in n holes, over the variables after `from`: no model, and
/// the search sees it in a few hundred conflicts.
fn pigeons(n: usize, from: i64) -> (i64, Vec<Vec<i64>>) {
    let var = |p: usize, h: usize| from + (p * n + h + 1) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..=n).map(|p| (0..n).map(|h| var(p, h)).collect()).collect();
    for h in 0..n {
        for a in 0..=n {
            for b in a + 1..=n {
                clauses.push(vec![-var(a, h), -var(b, h)]);
            }
        }
    }
    (from + ((n + 1) * n) as i64, clauses)
}

/// (the toy, its name, the clauses over its own variables, all the clauses
/// with the patterns). Four teams: four unit clauses (the relaxation literal
/// between a team's halves) and eight pairs (a row has two); 16 patterns of
/// four clauses, eight row clauses, four sets of four patterns with six
/// exclusions each, one clause a set. Six teams: six unit clauses and twelve
/// rows of four relaxation literals (six pairs each); 24 patterns of six
/// clauses, twelve rows, four sets of six with 15 exclusions, four clauses.
fn even_toys() -> Vec<(Enc, &'static str, u64, u64)> {
    vec![
        (toy_rows(5, 3, Net::Sort3), "five rows, budget 3", 0, 30 + 5 + 20 + 2),
        (toy_break(4, 4, Net::Totalizer, false), "four teams, budget 4", 12, 12 + 64 + 8 + 24 + 4),
        (toy_break(4, 4, Net::Sort3, true), "four teams, budget 4, a second constraint", 12, 12 + 64 + 8 + 24 + 4),
        (toy_break(6, 8, Net::Counter, false), "six teams, budget 8", 6 + 72, 78 + 144 + 12 + 60 + 4),
        (toy_one_set(Net::Totalizer), "three rows of which no two go unrelaxed, budget 2: one set", 0, 18 + 3 + 15 + 1),
        // sets of one pattern (a unit clause each): 16 patterns, eight rows, a set of eight and one of five
        (toy_lone_patterns(8, 3, Net::Counter), "eight rows, three patterns alone, budget 3", 0, 48 + 8 + 38 + 5),
        // a second budget without a bound beside the one that is equal to its bound
        (toy_unit_inside(1), "six rows, budget 1, a unit clause inside the network", 0, 36 + 6 + 18 + 5),
        // as many sets as rows at a budget of 0
        (toy_rows(2, 0, Net::Totalizer), "two rows, budget 0", 0, 12 + 2 + 2 + 2),
    ]
}

/// Three rows of which no two go without their relaxation (a clause (b b')
/// for every two of them), and at most two relaxations: all six patterns
/// exclude each other.
fn toy_one_set(net: Net) -> Enc {
    let mut enc = Enc::default();
    let (x, y, b) = (enc.vars(3), enc.vars(3), enc.vars(3));
    for i in 0..3 {
        enc.add(&[b[i], x[i], y[i]]);
        enc.add(&[b[i], -x[i], -y[i]]);
        for j in 0..i {
            enc.add(&[b[i], b[j]]);
        }
    }
    budget(&mut enc, &b, 2, net);
    enc
}

#[test]
fn a_budget_equal_to_the_bound_hands_checked_clauses_to_the_search() {
    let fx = Fixture::new("relax-even");
    for (enc, name, own, all) in even_toys() {
        for (mode, want) in [("--structrelaxtight=1", own), ("--structrelaxtight=2", all)] {
            let what = format!("{}, {}", name, mode);
            let cnf = fx.path("even.cnf");
            write_cnf(&cnf, enc.nv as usize, &enc.c);
            let proof = fx.path("even.drat");
            let o = solve(&cnf, &["--structrelax=1", mode], true, with_proof(&proof));
            assert_eq!((o.field("status").as_str(), o.field("where").as_str(), o.number("derived")), ("tight", "derived", want), "{}: {:?}", what, o.line());
            // the answer is the formula's, whatever it is, and it is checked
            let has_model = o.code == 10;
            if has_model {
                assert_model(&o, &enc.c, &what);
                // the model names the file's variables and no other
                let top = o.model().iter().flat_map(|l| l[2..].split_whitespace()).map(|t| t.parse::<i64>().unwrap().abs()).max().unwrap();
                assert!(top <= enc.nv, "{}: the model names variable {} of {}", what, top, enc.nv);
            } else {
                assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}", what);
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", what);
            }
            // nothing handed over, nothing written; else every clause is a
            // kept line of a proof that VeriPB accepts
            if want == 0 {
                assert!(!Path::new(&format!("{}.pbp", proof.display())).exists(), "{}: a proof of nothing", what);
            } else {
                assert_eq!(stream(&cnf, &proof), "ok", "{}: the stage's proof", what);
                let clauses = handed_over(&proof);
                assert_eq!(clauses.len() as u64, want, "{}", what);
                let fresh = clauses.iter().flatten().filter(|l| l.abs() > enc.nv).count();
                assert_eq!(fresh > 0, mode.ends_with('2'), "{}: variables of its own", what);
            }
            // the same formula with pigeons that fit in no holes beside it:
            // the pass hands over the same clauses, the search refutes, and
            // both stages of the proof are checked
            let (top, extra) = pigeons(5, enc.nv);
            let mut both = enc.c.clone();
            both.extend(extra);
            let cnf = fx.path("even-pigeons.cnf");
            write_cnf(&cnf, top as usize, &both);
            let proof = fx.path("even-pigeons.drat");
            let o = solve(&cnf, &["--structrelax=1", mode], true, with_proof(&proof));
            assert_eq!((o.field("where").as_str(), o.number("derived")), ("derived", want), "{}, with pigeons: {:?}", what, o.line());
            assert_eq!((o.answer(), o.code), ("UNSATISFIABLE", 20), "{}, with pigeons", what);
            assert_eq!(gate(&cnf, &proof), "ok", "{}, with pigeons: the gate", what);
            // with no proof file: the same clauses by the pass's own check,
            // for the same work
            let plain = solve(&fx.path("even.cnf"), &["--structrelax=1", mode], true, Limits::default());
            let again = solve(&fx.path("even.cnf"), &["--structrelax=1", mode], true, with_proof(&fx.path("even.drat")));
            assert_eq!((plain.number("derived"), plain.field("proof_lines").as_str()), (want, "0"), "{}, no proof file: {:?}", what, plain.line());
            assert_eq!(plain.number("work"), again.number("work"), "{}: the work with a proof file and without", what);
            assert_eq!(plain.code, if has_model { 10 } else { 20 }, "{}, no proof file", what);
            if has_model {
                assert_model(&plain, &enc.c, &what);
            }
            // with the shipped defaults around the pass: the formula's answer, checked
            let proof = fx.path("even.shipped.drat");
            let o = solve(&fx.path("even.cnf"), &["--structrelax=1", mode], false, with_proof(&proof));
            assert!(o.line().is_some(), "{}: no line with the shipped defaults", what);
            if has_model {
                assert_model(&o, &enc.c, &what);
            } else {
                assert_eq!(gate(&fx.path("even.cnf"), &proof), "ok", "{}, the shipped defaults", what);
            }
        }
    }
}

#[test]
fn a_changed_clause_among_those_handed_over_fails_the_gate() {
    let fx = Fixture::new("relax-even-tamper");
    let enc = toy_break(4, 4, Net::Sort3, false);
    let (top, extra) = pigeons(5, enc.nv);
    let mut both = enc.c.clone();
    both.extend(extra);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, top as usize, &both);
    let proof = fx.path("toy.drat");
    let o = solve(&cnf, &["--structrelax=1", "--structrelaxtight=2"], true, with_proof(&proof));
    assert_eq!((o.answer(), o.field("where").as_str()), ("UNSATISFIABLE", "derived"), "{:?}", o.line());
    assert_eq!(gate(&cnf, &proof), "ok");
    let derived = format!("{}.derived.cnf", proof.display());
    let text = fs::read_to_string(&derived).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    // a unit clause (-b) turned into (b); a clause left out; a clause added
    // that the proof never derived
    let unit = lines.iter().position(|l| l.split_whitespace().count() == 2 && l.starts_with('-')).expect("a unit clause among them");
    let mut flipped = lines.clone();
    let turned = flipped[unit].trim_start_matches('-').to_string();
    flipped[unit] = &turned;
    let header = |n: usize| format!("{} {}", lines[0].rsplit_once(' ').unwrap().0, n);
    let mut fewer: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    fewer.remove(unit);
    fewer[0] = header(lines.len() - 2);
    let mut more: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    more.push(format!("{} {} 0", enc.nv, enc.nv - 1));
    more[0] = header(lines.len());
    for (what, changed) in [("a literal turned", flipped.iter().map(|l| l.to_string()).collect::<Vec<_>>()), ("a clause left out", fewer), ("a clause added", more)] {
        fs::write(&derived, changed.join("\n") + "\n").unwrap();
        assert_ne!(gate(&cnf, &proof), "ok", "{}: the gate took it", what);
    }
    fs::write(&derived, &text).unwrap();
    assert_eq!(gate(&cnf, &proof), "ok", "the files as the solver wrote them");
}

#[test]
fn a_proof_that_cannot_be_written_hands_nothing_over() {
    // the run may write 2,000 bytes to a file and no more; the lines for six
    // teams are far more
    let fx = Fixture::new("relax-even-full");
    let enc = toy_break(6, 8, Net::Sort3, false);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, enc.nv as usize, &enc.c);
    let proof = fx.path("toy.drat");
    let stop = ["--conflicts=0", "--preprocess=0"];
    let whole = solve(&cnf, &["--structrelax=1", "--structrelaxtight=2", stop[0], stop[1]], true, with_proof(&proof));
    assert_eq!(whole.field("where"), "derived", "the test needs the clauses: {:?}", whole.line());
    assert!(fs::metadata(fx.path("toy.drat.pbp")).unwrap().len() > 4000);
    let limits = Limits { file_size: Some(2000), proof: with_proof(&proof).proof, ..Limits::default() };
    let o = solve(&cnf, &["--structrelax=1", "--structrelaxtight=2", stop[0], stop[1]], true, limits);
    assert_eq!((o.field("status"), o.field("where")), ("proof-failed".to_string(), "proof".to_string()), "{:?}\n{}", o.line(), o.stderr);
    assert_eq!(o.field("derived"), "", "{:?}", o.line());
    assert!(!fx.path("toy.drat.pbp").exists() && !fx.path("toy.drat.derived.cnf").exists(), "half a proof left behind");
    // and the search that follows is the one without the pass
    let on = solve(&cnf, &["--structrelax=1", "--structrelaxtight=2"], true, limits);
    let off = solve(&cnf, &[], true, limits);
    assert_eq!(on.field("status"), "proof-failed", "{:?}", on.line());
    assert_same_search(&on, &off, on.number("work"), "a proof that cannot be written");
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // the room for the empty clause and its kept line is asked before the
    // proof's first line: under real limits a run answers, the proof
    // through the gate, or dies while no step runs (tests/common/emptyroom.rs)
    let fx = Fixture::new("relax-room-empty");
    let toy = toy_rows(4, 1, Net::Totalizer);
    let cnf = fx.path("rows.cnf");
    write_cnf(&cnf, toy.nv as usize, &toy.c);
    common::emptyroom::sweep(&fx, "relaxed rows", &cnf, &["--structrelax=1", BARE], &["c structrelax status=refuted"]);
}
