//! The weighing-puzzle pass (bead SAT-playground-d96.7, src/structweigh.rs,
//! `--structweigh=1`, off by default): the `oddball` formulas read back as
//! the puzzle, a model built from rows and signs, the bookkeeping filled by
//! unit propagation, every input clause checked.
//!
//! The toys are the ones `tools/oddball_read.py toy` writes (the generator's
//! rules in its variable order, in two encodings of the tool's own: plain,
//! and with bookkeeping variables defined in one direction as Z3 does).
//! `toy` below is that writer again; `dump_the_toys` (ignored) writes a few
//! to a folder so they can be compared with the tool's, byte for byte.
//!
//! What must hold: a model for every toy that has one, in both encodings,
//! with the search not used; a formula that is not the puzzle, or is the
//! puzzle with a fault, is declined and answered by the search as with the
//! option off, the search the same step for step (the work clock higher by
//! the pass's own work and by nothing else); the work limit cuts the pass at
//! any point without harm; short of memory the pass steps aside.

mod common;

use common::{solver_bin, Fixture};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::Write as _;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

const LIGHT: usize = 0;
const HEAVY: usize = 1;

struct Toy {
    n: usize,
    w: usize,
    half: usize,
    np: usize,
    vars: usize,
    clauses: Vec<Vec<i64>>,
}

impl Toy {
    fn pvar(&self, w: usize, l: usize, r: usize) -> i64 {
        (w * self.n * self.n + l * self.n + r + 1) as i64
    }
    fn tvar(&self, ix: usize, b: usize, e: usize) -> i64 {
        (self.np + ix * 2 * self.n + 2 * b + e + 1) as i64
    }
    /// Row `ix` in weighing `w`: -1 right pan down, 0 level, +1 left pan down.
    fn digit(&self, ix: usize, w: usize) -> i32 {
        ((ix / 3usize.pow((self.w - 1 - w) as u32)) % 3) as i32 - 1
    }
    fn write(&self, path: &Path) {
        write_cnf(path, self.vars, &self.clauses);
    }
}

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

/// `tools/oddball_read.py toy N W [--tto] [--zp] [--ttf] [--plain]`.
fn toy(n: usize, w: usize, tto: bool, zp: bool, ttf: bool, plain: bool) -> Toy {
    let half = 3usize.pow(w as u32) / 2;
    let mut t = Toy { n, w, half, np: w * n * n, vars: 0, clauses: Vec::new() };
    let mut next = t.np + half * 2 * n;
    let mut cls: Vec<Vec<i64>> = Vec::new();
    fn at_most_one(lits: &[i64], plain: bool, next: &mut usize, cls: &mut Vec<Vec<i64>>) {
        if plain || lits.len() < 4 {
            for i in 0..lits.len() {
                for j in i + 1..lits.len() {
                    cls.push(if lits[i] != lits[j] { vec![-lits[i], -lits[j]] } else { vec![-lits[i]] });
                }
            }
            return;
        }
        let mut prev: Option<i64> = None; // one of the earlier ones is true
        for (i, &x) in lits.iter().enumerate() {
            if let Some(p) = prev {
                cls.push(vec![-p, -x]);
            }
            if i == lits.len() - 1 {
                break;
            }
            *next += 1;
            let s = *next as i64;
            cls.push(vec![-x, s]);
            if let Some(p) = prev {
                cls.push(vec![-p, s]);
            }
            prev = Some(s);
        }
    }
    for wi in 0..w {
        for b in 0..n {
            cls.push(vec![-t.pvar(wi, b, b)]);
        }
    }
    for wi in 0..w {
        for b in 0..n {
            let mut lits: Vec<i64> = (0..n).map(|o| t.pvar(wi, b, o)).collect();
            lits.extend((0..n).map(|o| t.pvar(wi, o, b)));
            at_most_one(&lits, plain, &mut next, &mut cls);
        }
    }
    for ix in 0..half {
        let lits: Vec<i64> = (0..n).flat_map(|b| [t.tvar(ix, b, 0), t.tvar(ix, b, 1)]).collect();
        at_most_one(&lits, plain, &mut next, &mut cls);
    }
    for b in 0..n {
        cls.push((0..half).flat_map(|ix| [t.tvar(ix, b, 0), t.tvar(ix, b, 1)]).collect());
    }
    for ix in 0..half {
        for wi in 0..w {
            let s = t.digit(ix, wi);
            for b in 0..n {
                let lefts: Vec<i64> = (0..n).map(|o| t.pvar(wi, b, o)).collect();
                let rights: Vec<i64> = (0..n).map(|o| t.pvar(wi, o, b)).collect();
                let mut both: Vec<i64> = lefts.iter().chain(&rights).copied().collect();
                both.sort_unstable();
                both.dedup();
                if s == 0 {
                    if plain {
                        for &p in lefts.iter().chain(&rights) {
                            for e in 0..2 {
                                cls.push(vec![-p, -t.tvar(ix, b, e)]);
                            }
                        }
                    } else {
                        next += 1;
                        let named = next as i64;
                        for e in 0..2 {
                            cls.push(vec![-t.tvar(ix, b, e), named]);
                        }
                        for &p in &both {
                            cls.push(vec![-p, -named]);
                        }
                    }
                } else {
                    for e in 0..2 {
                        let mut c = both.clone();
                        c.push(-t.tvar(ix, b, e));
                        cls.push(c);
                    }
                    let (heavy, light) = if s > 0 { (&lefts, &rights) } else { (&rights, &lefts) };
                    for &p in heavy {
                        cls.push(vec![-p, -t.tvar(ix, b, LIGHT)]);
                    }
                    for &p in light {
                        cls.push(vec![-p, -t.tvar(ix, b, HEAVY)]);
                    }
                }
            }
        }
    }
    if tto {
        let slack = half as i64 - n as i64;
        for ix in 0..half {
            for b in 0..n {
                for e in 0..2 {
                    if b > ix || ix as i64 > b as i64 + slack {
                        cls.push(vec![-t.tvar(ix, b, e)]);
                    }
                }
            }
        }
        for ix in 0..half {
            for b in 0..n {
                let higher: Vec<i64> = (0..ix).flat_map(|lo| (b + 1..n).flat_map(move |hi| [(lo, hi, 0), (lo, hi, 1)])).map(|(lo, hi, e)| t.tvar(lo, hi, e)).collect();
                if higher.is_empty() {
                    continue;
                }
                if plain {
                    for e in 0..2 {
                        for &h in &higher {
                            cls.push(vec![-t.tvar(ix, b, e), -h]);
                        }
                    }
                } else {
                    next += 1;
                    let x = next as i64;
                    for &h in &higher {
                        cls.push(vec![-h, x]);
                    }
                    for e in 0..2 {
                        cls.push(vec![-t.tvar(ix, b, e), -x]);
                    }
                }
            }
        }
    }
    if zp {
        for ix in 0..half {
            cls.push(vec![-t.tvar(ix, 0, LIGHT)]);
        }
    }
    if ttf {
        for b in 0..n {
            cls.push(vec![t.tvar(b + 1, b, 0), t.tvar(b + 1, b, 1)]);
        }
    }
    let mut seen: HashSet<Vec<i64>> = HashSet::new();
    cls.retain(|c| seen.insert(c.clone()));
    t.vars = next;
    t.clauses = cls;
    t
}

struct Outcome {
    stdout: String,
    stderr: String,
    /// The exit code; -1 when a signal ended the process.
    code: i32,
}

impl Outcome {
    /// The fields of the pass's `c structweigh` line, or None without one.
    fn line(&self) -> Option<BTreeMap<String, String>> {
        let l = self.stdout.lines().find_map(|l| l.strip_prefix("c structweigh "))?;
        Some(l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
    }
    fn field(&self, name: &str) -> String {
        self.line().and_then(|m| m.get(name).cloned()).unwrap_or_default()
    }
    fn workclock(&self) -> BTreeMap<String, u64> {
        let l = self.stdout.lines().rev().find_map(|l| l.strip_prefix("c workclock ")).expect("a workclock line");
        l.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.parse().unwrap())).collect()
    }
    fn answer(&self) -> &str {
        self.stdout.lines().find_map(|l| l.strip_prefix("s ")).unwrap_or("none")
    }
}

/// Run the solver with a model printed. `stock`: the structure passes and
/// engines of the shipped defaults off (the pass alone in the stage).
fn solve(cnf: &Path, options: &[&str], stock: bool, address_space: Option<u64>) -> Outcome {
    solve_to(cnf, None, options, stock, address_space)
}

/// `solve` with a proof argument ("-": the proof goes to stdout, as text).
fn solve_to(cnf: &Path, proof: Option<&str>, options: &[&str], stock: bool, address_space: Option<u64>) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    }
    cmd.args(options).arg(cnf);
    if let Some(proof) = proof {
        cmd.arg(proof);
    }
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if let Some(bytes) = address_space {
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

/// The run answered "satisfiable" and its model satisfies every clause.
fn assert_model(o: &Outcome, clauses: &[Vec<i64>], what: &str) {
    assert_eq!(o.code, 10, "{}: exit code; stdout:\n{}\nstderr:\n{}", what, o.stdout.lines().filter(|l| l.starts_with("c struct") || l.starts_with("s ")).collect::<Vec<_>>().join("\n"), o.stderr);
    assert_eq!(o.answer(), "SATISFIABLE", "{}", what);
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

fn name(n: usize, w: usize, tto: bool, zp: bool, ttf: bool, plain: bool) -> String {
    format!("toy_{}_{}{}{}{}{}", n, w, if tto { "_tto" } else { "" }, if zp { "_zp" } else { "" }, if ttf { "_ttf" } else { "" }, if plain { "_plain" } else { "" })
}

fn options_field(tto: bool, zp: bool, ttf: bool) -> String {
    let on: Vec<&str> = [("tto", tto), ("zp", zp), ("ttf", ttf)].iter().filter(|x| x.1).map(|x| x.0).collect();
    if on.is_empty() {
        "none".to_string()
    } else {
        on.join("+")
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
}

#[test]
fn a_model_is_built_for_the_toys_in_both_encodings() {
    let fx = Fixture::new("weigh-built");
    let mut cases: Vec<(usize, usize, bool, bool, bool, bool)> = Vec::new();
    for (n, w) in [(4, 3), (9, 3), (12, 3)] {
        for (tto, zp, ttf) in [(false, false, false), (true, false, false), (true, true, false), (false, true, false)] {
            for plain in [false, true] {
                cases.push((n, w, tto, zp, ttf, plain));
            }
        }
    }
    // forced rows that balance, and a larger toy with four weighings
    for plain in [false, true] {
        cases.push((4, 3, false, false, true, plain));
        cases.push((12, 3, false, false, true, plain));
    }
    cases.push((20, 4, true, true, false, false));
    cases.push((26, 4, false, false, false, true));
    for (n, w, tto, zp, ttf, plain) in cases {
        let what = name(n, w, tto, zp, ttf, plain);
        let t = toy(n, w, tto, zp, ttf, plain);
        let cnf = fx.path(&format!("{}.cnf", what));
        t.write(&cnf);
        for stock in [true, false] {
            let here = format!("{} ({})", what, if stock { "the pass alone" } else { "the shipped defaults" });
            let o = solve(&cnf, &["--structweigh=1"], stock, None);
            assert_eq!(o.field("status"), "built", "{}: {:?}", here, o.line());
            assert_eq!(o.field("balls"), n.to_string(), "{}", here);
            assert_eq!(o.field("weighings"), w.to_string(), "{}", here);
            assert_eq!(o.field("options"), options_field(tto, zp, ttf), "{}", here);
            assert_model(&o, &t.clauses, &here);
            let wc = o.workclock();
            assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: the search ran", here);
            if !stock {
                // the walk's line does not claim the model
                assert!(o.stdout.lines().any(|l| l.starts_with("c freewalk") && l.contains("status=unread reading=skipped")), "{}: the walk's line", here);
            }
        }
        // off: no line, and the pass's slot is empty
        let off = solve(&cnf, &["--conflicts=0"], true, None);
        assert!(off.line().is_none(), "{}: a line with the option off", what);
    }
}

#[test]
fn a_formula_past_the_stage_s_clause_limit_is_read_too() {
    // the track's formulas have 19 to 47 million clauses, past structclauses:
    // the pass has a clause limit of its own
    let fx = Fixture::new("weigh-large");
    let t = toy(12, 3, true, true, false, false);
    let cnf = fx.path("toy.cnf");
    t.write(&cnf);
    for stock in [true, false] {
        let o = solve(&cnf, &["--structweigh=1", "--structclauses=10"], stock, None);
        assert_eq!(o.field("status"), "built", "stock {}: {:?}", stock, o.line());
        assert_model(&o, &t.clauses, "past structclauses");
        let o = solve(&cnf, &["--structweigh=1", "--structclauses=10", "--structweighclauses=10", "--conflicts=0"], stock, None);
        assert_eq!(o.field("status"), "overflow", "stock {}: {:?}", stock, o.line());
        assert!(o.code == 0 || o.code == 10, "stock {}: exit code {}", stock, o.code);
    }
    // with the free-choice reading's limit below the pass's, the reading
    // says "overflow" as it does without the pass, and the pass still builds
    let o = solve(&cnf, &["--structweigh=1", "--structclauses=10", "--freereadclauses=10", "--freeread=1"], false, None);
    assert_eq!(o.field("status"), "built");
    let o = solve(&cnf, &["--structweigh=1", "--structclauses=10", "--freereadclauses=10", "--freeread=1", "--structweighticks=0", "--conflicts=0"], false, None);
    assert_eq!(o.field("status"), "budget");
    assert!(o.stdout.lines().any(|l| l.starts_with("c freeread status=overflow")), "the reading's line:\n{}", o.stdout);
}

/// The control split's line at the exit without its field `pre` (the work
/// done before the split, which counts this pass's work in), and that field.
fn split_line(o: &Outcome) -> (String, u64) {
    let line = o.stdout.lines().find(|l| l.starts_with("c control ctlsplit")).unwrap_or("");
    let pre = line.split_whitespace().find_map(|t| t.strip_prefix("pre=")).map_or(0, |v| v.parse().unwrap());
    (line.split_whitespace().filter(|t| !t.starts_with("pre=")).collect::<Vec<_>>().join(" "), pre)
}

#[test]
fn past_the_stage_s_clause_limit_a_decline_leaves_the_search_alone() {
    // Past structclauses the formula is in the stage's buffer for this pass
    // alone (the pass by itself, or with the control split), or for the
    // free-choice reading too (the shipped defaults). When the pass
    // declines, the buffer goes to the solver, the control split has the
    // formula it has without the pass, and the search is the old one.
    let fx = Fixture::new("weigh-large-declined");
    let base = toy(9, 3, true, true, false, false);
    let named = base.clauses.iter().position(|c| c.len() == 26 && c.contains(&base.tvar(0, 3, 0))).unwrap();
    let mut unnamed = base.clauses.clone();
    unnamed.remove(named);
    let odd = toy(6, 3, false, false, true, false);
    let (a, b, c, d) = (fx.path("unnamed.cnf"), fx.path("odd.cnf"), fx.path("php.cnf"), fx.path("random.cnf"));
    write_cnf(&a, base.vars, &unnamed);
    odd.write(&b);
    common::php(6, &c);
    common::random_3sat(150, 4.0, 7, &d);
    for (cnf, status, clauses) in [(&a, "not-the-puzzle", Some(&unnamed)), (&b, "no-model", Some(&odd.clauses)), (&c, "not-the-puzzle", None), (&d, "not-the-puzzle", None)] {
        for (stock, extra) in [(true, "--ctlsplit=0"), (true, "--ctlsplit=1"), (false, "--ctlsplit=1")] {
            let here = format!("{} ({}, {})", cnf.display(), if stock { "the pass alone" } else { "the shipped defaults" }, extra);
            let on = solve(cnf, &["--structweigh=1", "--structclauses=10", extra], stock, None);
            let off = solve(cnf, &["--structclauses=10", extra], stock, None);
            assert_eq!(on.field("status"), status, "{}: {:?}", here, on.line());
            assert!(off.line().is_none(), "{}", here);
            let work: u64 = on.field("work").parse().unwrap();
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

#[test]
fn the_pass_runs_with_the_proof_on_stdout() {
    // The pass writes no proof: it builds a model and checks it. The files
    // the other passes of the stage write beside the proof do not exist
    // when the proof goes to stdout, and those passes are off then. This
    // pass is not (it was, at first: "status=off" and no answer).
    let fx = Fixture::new("weigh-stdout");
    let t = toy(9, 3, true, true, false, false);
    let cnf = fx.path("toy.cnf");
    t.write(&cnf);
    for stock in [true, false] {
        let here = format!("the proof on stdout ({})", if stock { "the pass alone" } else { "the shipped defaults" });
        let o = solve_to(&cnf, Some("-"), &["--structweigh=1", "--conflicts=0"], stock, None);
        assert_eq!(o.field("status"), "built", "{}: {:?}", here, o.line());
        assert_model(&o, &t.clauses, &here);
        let wc = o.workclock();
        assert_eq!((wc["conflicts"], wc["decisions"]), (0, 0), "{}: the search ran", here);
        // and past the stage's clause limit, as before
        let o = solve_to(&cnf, Some("-"), &["--structweigh=1", "--structclauses=10", "--conflicts=0"], stock, None);
        assert_eq!(o.field("status"), "built", "{}, past structclauses: {:?}", here, o.line());
        assert_model(&o, &t.clauses, &here);
        // the question about memory is still asked first
        let o = solve_to(&cnf, Some("-"), &["--structweigh=1", "--memlimit=1", "--conflicts=2000"], stock, None);
        assert_eq!(o.field("status"), "no-room", "{}, told of a limit of 1 MB: {:?}", here, o.line());
        assert!(o.code == 0 || o.code == 10, "{}: exit code {}", here, o.code);
        if o.code == 10 {
            assert_model(&o, &t.clauses, &here);
        }
    }
    // where the pass declines, the search is the one without the pass
    let named = t.clauses.iter().position(|c| c.len() == 26 && c.contains(&t.tvar(0, 3, 0))).unwrap();
    let mut unnamed = t.clauses.clone();
    unnamed.remove(named);
    let (a, b) = (fx.path("unnamed.cnf"), fx.path("php.cnf"));
    write_cnf(&a, t.vars, &unnamed);
    common::php(6, &b);
    for (cnf, at) in [(&a, "named-clauses"), (&b, "first-clauses")] {
        for stock in [true, false] {
            let here = format!("{}, the proof on stdout ({})", cnf.display(), if stock { "the pass alone" } else { "the shipped defaults" });
            let on = solve_to(cnf, Some("-"), &["--structweigh=1"], stock, None);
            let off = solve_to(cnf, Some("-"), &[], stock, None);
            assert_eq!((on.field("status"), on.field("at")), ("not-the-puzzle".to_string(), at.to_string()), "{}: {:?}", here, on.line());
            assert!(off.line().is_none(), "{}", here);
            let work: u64 = on.field("work").parse().unwrap();
            assert_eq!(work > 0, at != "first-clauses", "{}: work {}", here, work);
            assert_same_search(&on, &off, work, &here);
            if on.code == 10 {
                assert_model(&on, &unnamed, &here);
            }
        }
    }
}

/// Variables renamed by a permutation given as pairs to exchange.
fn renamed(clauses: &[Vec<i64>], swaps: &[(i64, i64)]) -> Vec<Vec<i64>> {
    let map = |l: i64| -> i64 {
        let v = l.abs();
        let to = swaps.iter().find_map(|&(a, b)| if v == a { Some(b) } else if v == b { Some(a) } else { None }).unwrap_or(v);
        if l < 0 {
            -to
        } else {
            to
        }
    };
    clauses.iter().map(|c| c.iter().map(|&l| map(l)).collect()).collect()
}

#[test]
fn what_is_not_the_puzzle_is_declined_and_the_search_is_the_old_one() {
    let fx = Fixture::new("weigh-declined");
    let base = toy(9, 3, true, true, false, false);
    let mut cases: Vec<(&str, usize, Vec<Vec<i64>>, &str, &str)> = Vec::new();
    // a fault in the puzzle: nobody may stand on the scale in weighing 0
    let mut c = base.clauses.clone();
    for l in 0..9 {
        for r in 0..9 {
            c.push(vec![-base.pvar(0, l, r)]);
        }
    }
    cases.push(("an empty first weighing", base.vars, c, "refused", "placements"));
    // "ball 3 is named in some row" is missing
    let named = base.clauses.iter().position(|c| c.len() == 26 && c.contains(&base.tvar(0, 3, 0))).unwrap();
    let mut c = base.clauses.clone();
    c.remove(named);
    cases.push(("a ball that need not be named", base.vars, c, "not-the-puzzle", "named-clauses"));
    // a pair fixed true (the generator's first-weighing option does that)
    let mut c = base.clauses.clone();
    c.push(vec![base.pvar(0, 0, 1)]);
    cases.push(("a pair fixed true", base.vars, c, "not-the-puzzle", "fixed-true"));
    // renumbered: the first two variables exchanged; two table entries of
    // different balls exchanged; the clauses in another order
    cases.push(("variables 1 and 2 exchanged", base.vars, renamed(&base.clauses, &[(1, 2)]), "not-the-puzzle", "first-clauses"));
    cases.push(("two table variables exchanged", base.vars, renamed(&base.clauses, &[(base.tvar(0, 0, 0), base.tvar(0, 1, 0))]), "not-the-puzzle", "named-clauses"));
    let mut c = base.clauses.clone();
    c.reverse();
    cases.push(("the clauses in reverse order", base.vars, c, "not-the-puzzle", "first-clauses"));
    // one bookkeeping variable fixed the wrong way: propagation meets it
    let aux = base.clauses.iter().flatten().map(|l| l.abs()).find(|&v| v > (base.np + base.half * 18) as i64).unwrap();
    let mut c = base.clauses.clone();
    c.push(vec![aux]);
    cases.push(("a counter fixed true", base.vars, c, "refused", ""));
    // forced rows that put an odd number of balls on the scale
    let odd = toy(6, 3, false, false, true, false);
    cases.push(("forced rows, an odd weighing", odd.vars, odd.clauses.clone(), "no-model", ""));
    for (what, vars, clauses, status, at) in &cases {
        let cnf = fx.path("case.cnf");
        write_cnf(&cnf, *vars, clauses);
        for stock in [true, false] {
            let here = format!("{} ({})", what, if stock { "the pass alone" } else { "the shipped defaults" });
            let on = solve(&cnf, &["--structweigh=1"], stock, None);
            let off = solve(&cnf, &[], stock, None);
            assert_eq!(on.field("status"), *status, "{}: {:?}", here, on.line());
            if !at.is_empty() {
                assert_eq!(on.field("at"), *at, "{}: {:?}", here, on.line());
            }
            assert!(off.line().is_none(), "{}", here);
            let work: u64 = on.field("work").parse().unwrap();
            if *at == "first-clauses" {
                assert_eq!(work, 0, "{}: the first test is free", here);
            } else {
                assert!(work > 0, "{}: work past the first test is counted", here);
            }
            assert_same_search(&on, &off, work, &here);
            if on.code == 10 {
                assert_model(&on, clauses, &here);
            }
        }
    }
    // the odd weighing is named
    let cnf = fx.path("odd.cnf");
    odd.write(&cnf);
    let o = solve(&cnf, &["--structweigh=1"], true, None);
    assert_eq!((o.field("reason"), o.field("weighing"), o.field("balls_on")), ("odd-weighing".to_string(), "1".to_string(), "3".to_string()), "{:?}", o.line());
    assert_eq!(o.answer(), "UNSATISFIABLE");
    // formulas of other kinds end at the first test
    let php = fx.path("php.cnf");
    common::php(6, &php);
    let sat = fx.path("random.cnf");
    common::random_3sat(150, 4.0, 7, &sat);
    for cnf in [&php, &sat] {
        for stock in [true, false] {
            let on = solve(cnf, &["--structweigh=1"], stock, None);
            let off = solve(cnf, &[], stock, None);
            assert_eq!((on.field("status"), on.field("at"), on.field("work")), ("not-the-puzzle".to_string(), "first-clauses".to_string(), "0".to_string()));
            assert_same_search(&on, &off, 0, "another formula");
        }
    }
}

#[test]
fn the_work_limit_cuts_the_pass_at_any_point() {
    let fx = Fixture::new("weigh-sweep");
    for (n, w, tto, zp, ttf, plain) in [(26, 4, true, true, false, false), (12, 3, false, false, true, true)] {
        let what = name(n, w, tto, zp, ttf, plain);
        let t = toy(n, w, tto, zp, ttf, plain);
        let cnf = fx.path(&format!("{}.cnf", what));
        t.write(&cnf);
        let free = solve(&cnf, &["--structweigh=1"], true, None);
        assert_eq!(free.field("status"), "built", "{}", what);
        let full: u64 = free.field("work").parse().unwrap();
        // every limit from none to past the pass's whole work, in the
        // option's unit (1,000 ticks); a step of its own for the small toy
        let top = full / 1000 + 2;
        let step = (top / 60).max(1);
        let mut limits: Vec<u64> = (0..top).step_by(step as usize).collect();
        limits.push(top);
        let mut built_from: Option<u64> = None;
        for limit in limits {
            let o = solve(&cnf, &["--structweigh=1", &format!("--structweighticks={}", limit), "--conflicts=0"], true, None);
            let here = format!("{}: a limit of {}K (the pass takes {})", what, limit, full);
            let status = o.field("status");
            let spent: u64 = o.field("work").parse().unwrap();
            assert!(spent <= limit * 1000, "{}: the pass ran to {}", here, spent);
            match status.as_str() {
                "built" => {
                    assert_model(&o, &t.clauses, &here);
                    assert_eq!(spent, full, "{}: the work of a whole run", here);
                    built_from.get_or_insert(limit);
                }
                "budget" => {
                    assert!(built_from.is_none(), "{}: cut after a smaller limit sufficed", here);
                    assert!(o.code == 0 || o.code == 10, "{}: exit code {}", here, o.code);
                    if o.code == 10 {
                        assert_model(&o, &t.clauses, &here);
                    }
                }
                other => panic!("{}: status {}", here, other),
            }
        }
        let first = built_from.unwrap_or_else(|| panic!("{}: never built", what));
        assert!(first * 1000 >= full && first.saturating_sub(step) * 1000 < full, "{}: built from {}K, the work is {}", what, first, full);
    }
    // cut and then solved by the search: the answer and the model are right
    let t = toy(9, 3, true, true, false, false);
    let cnf = fx.path("small.cnf");
    t.write(&cnf);
    let full: u64 = solve(&cnf, &["--structweigh=1"], true, None).field("work").parse().unwrap();
    for limit in 0..=full / 1000 {
        let o = solve(&cnf, &["--structweigh=1", &format!("--structweighticks={}", limit)], true, None);
        if (limit + 1) * 1000 <= full {
            assert_eq!(o.field("status"), "budget", "a limit of {}K of {}", limit, full);
        }
        assert_model(&o, &t.clauses, &format!("a limit of {}K, then the search", limit));
    }
}

/// True when this process has no address-space limit of its own (the sweep
/// below sets one for the solver).
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    let fx = Fixture::new("weigh-room");
    let t = toy(20, 4, true, true, false, false);
    let cnf = fx.path("toy.cnf");
    t.write(&cnf);
    // told of a limit far below what the process holds: every question is
    // answered "no", the pass does not run, the search answers
    let o = solve(&cnf, &["--structweigh=1", "--memlimit=1", "--conflicts=2000"], true, None);
    assert_eq!(o.field("status"), "no-room", "{:?}", o.line());
    assert!(o.code == 0 || o.code == 10, "exit code {}; stderr:\n{}", o.code, o.stderr);
    if o.code == 10 {
        assert_model(&o, &t.clauses, "told of a limit of 1 MB");
    }
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    sweep_limits(&cnf, &t.clauses, "built", "the toy", &[]);
}

/// The formula at `cnf` under real address-space limits a megabyte apart,
/// from the least the run without the pass lives with: the run ends with an
/// answer or at its conflict limit, never on a failed allocation while the
/// pass runs (and on one at all only just above that least limit, see
/// below), a model is always right, and the pass's line says `with_room`
/// (what it says with all the memory it wants), "no-room" or "stopped". Once in the stage
/// as it is, and once past the stage's clause limit, where the formula is in
/// the buffer for this pass alone and goes to the solver piece by piece
/// afterwards.
fn sweep_limits(cnf: &Path, clauses: &[Vec<i64>], with_room: &str, what: &str, extra: &[&str]) {
    let ended = |o: &Outcome| o.code == 10 || o.code == 0;
    fn with_extra<'a>(options: &[&'a str], extra: &[&'a str]) -> Vec<&'a str> {
        options.iter().chain(extra).copied().collect()
    }
    let off = with_extra(&["--conflicts=2000"], extra);
    let lives = |mb: u64| ended(&solve(cnf, &off, true, Some(mb << 20)));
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
        let on = with_extra(if past { &["--structweigh=1", "--conflicts=2000", "--structclauses=10"] } else { &["--structweigh=1", "--conflicts=2000"] }, extra);
        let on: &[&str] = &on;
        let place = format!("{}, {}", what, if past { "past structclauses" } else { "in the stage" });
        // the same run with the pass cut at its first charge: the formula is
        // in the stage's buffer all the same, and the pass makes no table
        let mut cut: Vec<&str> = on.to_vec();
        cut.push("--structweighticks=0");
        let lives_cut = |mb: u64| ended(&solve(cnf, &cut, true, Some(mb << 20)));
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
            let o = solve(cnf, on, true, Some(mb << 20));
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
            assert!(status == with_room || status == "no-room" || status == "stopped", "{}: status {:?}", here, o.line());
            if o.code == 10 {
                assert_model(&o, clauses, &here);
            }
            *statuses.entry(status).or_default() += 1;
        };
        for mb in least..least + 48 {
            look(mb, &format!("the run without the pass needs {}", least));
        }
        let o = solve(cnf, on, true, Some((least + 256) << 20));
        assert_eq!(o.field("status"), with_room, "{}, with 256 MB to spare: {:?}", place, o.line());
        if o.code == 10 {
            assert_model(&o, clauses, "with room");
        }
        // in the stage a quarter of the limit has to be free before any pass
        // runs, so the pass first runs to its end some way above (past
        // structclauses the pass asks for its own tables only): find where,
        // and go through that stretch a megabyte at a time too
        let whole = |mb: u64| solve(cnf, on, true, Some(mb << 20)).field("status") == with_room;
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
        // both outcomes were seen: the pass ran to its end, and the pass
        // stepped aside for lack of memory (also where the run then died of
        // the buffer, see above)
        let short: usize = statuses.iter().filter(|(status, _)| status.ends_with("no-room") || status.ends_with("stopped")).map(|(_, n)| n).sum();
        assert!(statuses.get(with_room).copied().unwrap_or(0) > 0 && short > 0, "{}: both outcomes in the sweeps: {:?}", place, statuses);
    }
}

#[test]
fn the_tables_of_the_reading_grow_within_the_memory_limit() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("weigh-room-tables");
    // The review's formula (2026-12-01): 43 variables, the unit clauses of a
    // puzzle of 3 balls and 2 weighings, then 131,073 copies each of a
    // clause the reading keeps as "a name for two entries" and of a clause
    // as long as "ball b is named in some row". The reading's lists grew
    // without a look at the memory, and one doubling of 4 MB ended the run
    // under a limit of 23 MiB. With room the reading says: not the puzzle.
    let mut review: Vec<Vec<i64>> = [-1, -5, -9, -10, -14, -18, 2].iter().map(|&l| vec![l]).collect();
    for clause in [vec![-43, 2, 3], vec![2, 3, 4, 5, 6, 7, 8, 9]] {
        for _ in 0..131_073 {
            review.push(clause.clone());
        }
    }
    let cnf = fx.path("review.cnf");
    write_cnf(&cnf, 43, &review);
    let free = solve(&cnf, &["--structweigh=1", "--structclauses=10"], true, None);
    assert_eq!((free.field("status"), free.field("at")), ("not-the-puzzle".to_string(), "named-clauses".to_string()), "{:?}", free.line());
    assert_model(&free, &review, "the review's formula, no limit");
    sweep_limits(&cnf, &review, "not-the-puzzle", "the review's formula", &[]);
    // A formula that passes the first test and the whole reading, with long
    // lists on the way, and is refused at the very end: a toy, and 100,000
    // copies each of "y1 or y2" and "y1 or y2 or not z" over three more
    // variables. The reading keeps every copy, the pass makes its plan, and
    // its propagation leaves y1 and y2 open: set false they break a clause,
    // so the pass steps aside ("refused") and the search answers. (Every
    // run here has variable addition off, `--factor=0`: on 100,000 copies of
    // one clause it takes a second and a half a run, and there are 300.)
    // This formula also holds the pass to giving its tables back small
    // (`Table` in the pass): freed whole, megabytes at a time, they made the
    // run need 27 MB where it needs 22 with the pass cut at its first charge.
    let t = toy(9, 3, true, true, false, false);
    let (y1, y2, z) = (t.vars as i64 + 1, t.vars as i64 + 2, t.vars as i64 + 3);
    let mut late = t.clauses.clone();
    for clause in [vec![y1, y2], vec![-z, y1, y2]] {
        for _ in 0..100_000 {
            late.push(clause.clone());
        }
    }
    let cnf = fx.path("late.cnf");
    write_cnf(&cnf, t.vars + 3, &late);
    let free = solve(&cnf, &["--structweigh=1", "--structclauses=10", "--conflicts=2000", "--factor=0"], true, None);
    assert_eq!((free.field("status"), free.field("at")), ("refused".to_string(), "left-open".to_string()), "{:?}", free.line());
    assert_model(&free, &late, "the toy refused at the end, no limit");
    sweep_limits(&cnf, &late, "refused", "the toy refused at the end", &["--factor=0"]);
}

/// Not a test: writes a few toys to the folder named by SAT_WEIGH_TOYS, for a
/// byte-for-byte comparison with `tools/oddball_read.py toy`.
#[test]
#[ignore]
fn dump_the_toys() {
    let Ok(dir) = std::env::var("SAT_WEIGH_TOYS") else { return };
    for (n, w, tto, zp, ttf, plain) in [(4, 3, false, false, false, false), (9, 3, true, true, false, false), (9, 3, true, true, false, true), (12, 3, false, false, true, false), (6, 3, false, false, true, true), (20, 4, true, false, false, false), (12, 3, false, true, false, true)] {
        toy(n, w, tto, zp, ttf, plain).write(&Path::new(&dir).join(format!("{}.cnf", name(n, w, tto, zp, ttf, plain))));
    }
}
