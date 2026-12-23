// The demand check's caps chosen to make the bound smallest (option
// carddemandcover, on by default since 2026-12-23; bead SAT-playground-d96.51;
// src/cardcover.rs).
//
// The count engine's demand check (option carddemand, on by default since
// 2026-12-06) adds a recovered cardinality constraint "at least need of these
// literals" up against at-most-one constraints over its literals. A cover of the
// literals by c at-most-one constraints, with u literals left out, allows at most
// c + u of them true. The check's own constraints are cliques of the input's
// "not both" clauses grown from the literal with the most partners; with the
// option they are the maximal cliques, a greedy cover of them, and where that
// cover is not short a helper solver's cover by fewer.
//
// Every formula here asks for an independent set: an edge (x_i v x_j) says "not
// both x_i and x_j false", and "at least need of the ~x" asks for need false x
// (written as "at most n - need of the x", a sequential counter). The stock
// option list of these tests gives --card=0 --carddemand=0 --carddemandcover=0,
// so each test turns the engine and the read back on by name, and the choice
// where it wants it; the last test runs the binary with no option.
mod common;

use common::{run, Fixture, Run};
use std::path::Path;
use std::process::Command;

fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

struct Cnf {
    vars: i64,
    clauses: Vec<Vec<i64>>,
}

impl Cnf {
    fn new(vars: i64) -> Cnf {
        Cnf { vars, clauses: Vec::new() }
    }
    fn write(&self, path: &Path) {
        let mut text = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                text.push_str(&format!("{} ", l));
            }
            text.push_str("0\n");
        }
        std::fs::write(path, text).unwrap();
    }
    /// At most `k` of `lits`, a Sinz counter.
    fn at_most(&mut self, lits: &[i64], k: usize) {
        let n = lits.len();
        let mut s = vec![vec![0i64; k]; n];
        for row in s.iter_mut().take(n - 1) {
            for r in row.iter_mut() {
                self.vars += 1;
                *r = self.vars;
            }
        }
        for i in 0..n - 1 {
            self.clauses.push(vec![-lits[i], s[i][0]]);
            if i > 0 {
                for j in 0..k {
                    self.clauses.push(vec![-s[i - 1][j], s[i][j]]);
                }
                for j in 1..k {
                    self.clauses.push(vec![-lits[i], -s[i - 1][j - 1], s[i][j]]);
                }
                self.clauses.push(vec![-lits[i], -s[i - 1][k - 1]]);
            }
        }
        self.clauses.push(vec![-lits[n - 1], -s[n - 2][k - 1]]);
    }
}

/// `copies` copies of a graph on `size` vertices given by its cliques (vertex
/// numbers from 1), and "at least `need` of the ~x" over all of them. The
/// counter takes vertex 1 of every copy, then vertex 2 of every copy, and so on:
/// with copy after copy the count reader reads a triangle at either end of the
/// counter's chain together with the counter's first or last register as a small
/// count of its own, and the large one is not read (2026-12-21).
fn independent_set(size: i64, cliques: &[Vec<i64>], copies: i64, need: i64) -> Cnf {
    let n = size * copies;
    let mut f = Cnf::new(n);
    let mut edges = std::collections::BTreeSet::new();
    for c in 0..copies {
        for q in cliques {
            for (i, &a) in q.iter().enumerate() {
                for &b in &q[i + 1..] {
                    let (a, b) = (a + c * size, b + c * size);
                    edges.insert((a.min(b), a.max(b)));
                }
            }
        }
    }
    for (a, b) in edges {
        f.clauses.push(vec![a, b]);
    }
    let all: Vec<i64> = (1..=size).flat_map(|v| (0..copies).map(move |c| v + c * size)).collect();
    f.at_most(&all, (n - need) as usize);
    f
}

/// The toy of the bead with cliques of four: {1,2,3,4} and {5,6,7,8} and the edge
/// {4,5}. Grown from the literal with the most partners (4, then 5) the check's
/// own cover starts with {4,5}: three a copy. The two cliques are two. (With
/// triangles, the bead's own toy, kissat's preprocessing refutes a few copies
/// before the read.)
fn toy(copies: i64, need: i64) -> Cnf {
    independent_set(8, &[vec![1, 2, 3, 4], vec![5, 6, 7, 8], vec![4, 5]], copies, need)
}

/// R1 = {1..8} and R2 = {9..16} cover the 16 vertices with two cliques; C1 =
/// {1..5, 9..13} is the largest clique, and a cover that takes it first needs
/// C2 = {6,7,14,15} and C3 = {8,16} after it: three a copy, whatever the order
/// of ties. Only a better cover than the greedy one (the helper's) finds two.
fn rows(copies: i64, need: i64) -> Cnf {
    let r1: Vec<i64> = (1..=8).collect();
    let r2: Vec<i64> = (9..=16).collect();
    let c1 = vec![1, 2, 3, 4, 5, 9, 10, 11, 12, 13];
    independent_set(16, &[r1, r2, c1, vec![6, 7, 14, 15], vec![8, 16]], copies, need)
}

/// A five-cycle a copy: no two edges cover it, so the helper is asked a question
/// that has no "yes".
fn cycles(copies: i64, need: i64) -> Cnf {
    independent_set(5, &[vec![1, 2], vec![2, 3], vec![3, 4], vec![4, 5], vec![5, 1]], copies, need)
}

/// The key=value fields of the line that starts with `start`.
fn fields(stdout: &str, start: &str) -> std::collections::BTreeMap<String, u64> {
    let line = stdout.lines().find(|l| l.starts_with(start)).unwrap_or_else(|| panic!("no line {:?}:\n{}", start, stdout));
    line.split_whitespace().filter_map(|t| t.split_once('=')).filter_map(|(k, v)| v.parse().ok().map(|v| (k.to_string(), v))).collect()
}

fn demand(r: &Run) -> std::collections::BTreeMap<String, u64> {
    fields(&r.stdout, "c card demand ")
}

fn cover(r: &Run) -> std::collections::BTreeMap<String, u64> {
    fields(&r.stdout, "c card demandcover ")
}

const ON: &[&str] = &["--card=1", "--carddemand=1", "--lucky=0"];

fn with(extra: &[&str]) -> Vec<String> {
    ON.iter().chain(extra.iter()).map(|s| s.to_string()).collect()
}

fn go(cnf: &Path, extra: &[&str]) -> Run {
    let opts = with(extra);
    let refs: Vec<&str> = opts.iter().map(|s| s.as_str()).collect();
    run(cnf, &refs, &[])
}

/// Solve with a proof file and send the refutation through the gate.
fn through_the_gate(fx: &Fixture, cnf: &Path, extra: &[&str], name: &str) -> String {
    let proof = fx.path(&format!("{}.drat", name));
    let mut cmd = Command::new(common::solver_bin());
    cmd.args(common::STOCK_PATH).args(with(extra)).arg(cnf).arg(&proof);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let stdout = String::from_utf8_lossy(&cmd.output().unwrap().stdout).to_string();
    assert!(stdout.contains("s UNSATISFIABLE"), "{}: {}", name, stdout);
    assert_eq!(gate(cnf, &proof), "ok", "{}: the gate refused the proof\n{}", name, stdout);
    stdout
}

fn conflicts(r: &Run) -> u64 {
    *r.stats.get("conflicts").unwrap_or(&0)
}

#[test]
fn the_largest_cliques_cover_the_toy_with_two_a_copy() {
    // eight copies, at least 17 of the 64: the check's own cover is not short,
    // the maximal cliques give 16 (short by one), and the read refutes the
    // formula at the root with the one conflict it hands over
    let fx = Fixture::new("cover-toy");
    let cnf = fx.path("toy-8.cnf");
    toy(8, 17).write(&cnf);
    let old = go(&cnf, &["--conflicts=1000"]);
    let line = demand(&old);
    assert_eq!((line["read"], line["short"]), (1, 0), "{}", old.stdout);
    assert!(!old.stdout.contains("c card demandcover"), "no line with the option off:\n{}", old.stdout);
    let new = go(&cnf, &["--carddemandcover=1"]);
    assert_eq!(new.status, "UNSATISFIABLE", "{}", new.stdout);
    let (line, c) = (demand(&new), cover(&new));
    assert_eq!((line["read"], line["short"]), (1, 1), "{}", new.stdout);
    assert_eq!((c["cliques"], c["complete"], c["caps"], c["questions"]), (24, 1, 16, 0), "{}", new.stdout);
    assert!(conflicts(&new) <= 1, "{}", new.stdout);
    let stdout = through_the_gate(&fx, &cnf, &["--carddemandcover=1"], "toy");
    assert_eq!(fields(&stdout, "c card demand ")["short"], 1, "{}", stdout);
}

#[test]
fn the_helper_finds_the_cover_the_greedy_one_misses() {
    // four copies of the rows gadget, at least 9 of the 64: the greedy cover takes
    // C1, C2, C3 in each copy (12 caps, no shortage); asked for a cover by 8, the
    // helper finds R1 and R2 in each, and the read refutes the formula
    let fx = Fixture::new("cover-rows");
    let cnf = fx.path("rows-4.cnf");
    rows(4, 9).write(&cnf);
    let old = go(&cnf, &["--conflicts=1000"]);
    assert_eq!((demand(&old)["read"], demand(&old)["short"]), (1, 0), "{}", old.stdout);
    let new = go(&cnf, &["--carddemandcover=1"]);
    assert_eq!(new.status, "UNSATISFIABLE", "{}", new.stdout);
    let (line, c) = (demand(&new), cover(&new));
    assert_eq!((c["caps"], c["questions"], c["found"]), (12, 1, 1), "{}", new.stdout);
    assert_eq!((line["caps"], line["short"]), (8, 1), "{}", new.stdout);
    assert!(conflicts(&new) <= 1, "{}", new.stdout);
    through_the_gate(&fx, &cnf, &["--carddemandcover=1"], "rows");
}

/// Two runs that must make the same search: every counter of the -s block, and
/// the work higher by the difference of the demand check's build and read.
fn same_search(off: &Run, on: &Run) {
    assert_eq!(off.status, on.status, "{}\n{}", off.stdout, on.stdout);
    for (key, value) in &off.stats {
        if key == "process-time" || key == "real-time" || key.contains("time") || key.contains("per second") {
            continue;
        }
        assert_eq!(Some(value), on.stats.get(key), "{} differs\n{}\n{}", key, off.stdout, on.stdout);
    }
    let (a, b) = (demand(off), demand(on));
    assert_eq!(a["short"], 0);
    assert_eq!(b["short"], 0);
    assert_eq!(on.work() + a["build"] + a["ticks"], off.work() + b["build"] + b["ticks"], "the work differs by the check's own\n{}\n{}", off.stdout, on.stdout);
    for (key, value) in &off.workclock {
        if key == "ticks" || key == "work" {
            continue;
        }
        assert_eq!(Some(value), on.workclock.get(key), "{} differs\n{}\n{}", key, off.stdout, on.stdout);
    }
}

#[test]
fn where_no_cover_is_short_the_search_is_the_one_without_it() {
    let fx = Fixture::new("cover-same");
    // a model exists: at least 8 of the 64 (two a copy). An independent set as
    // large as the rows want says no smaller cover exists, and no question is asked
    let cnf = fx.path("rows-4-8.cnf");
    rows(4, 8).write(&cnf);
    let off = go(&cnf, &[]);
    let on = go(&cnf, &["--carddemandcover=1"]);
    assert_eq!(on.status, "SATISFIABLE", "{}", on.stdout);
    let c = cover(&on);
    assert_eq!((c["ruled_out"], c["questions"]), (1, 0), "{}", on.stdout);
    same_search(&off, &on);
    // no model, and a question with no "yes": five-cycles want 3 a copy and two
    // edges cover four of the five vertices. The helper says no (or stops at its
    // limit), nothing is short, and the search refutes the formula as it would
    let cnf = fx.path("cycles-6.cnf");
    cycles(6, 13).write(&cnf);
    let off = go(&cnf, &["--conflicts=20000"]);
    let on = go(&cnf, &["--carddemandcover=1", "--conflicts=20000"]);
    let c = cover(&on);
    assert_eq!(c["questions"], 1, "{}", on.stdout);
    assert_eq!(c["found"], 0, "{}", on.stdout);
    same_search(&off, &on);
}

#[test]
fn the_choice_stays_inside_its_own_limit() {
    // the clique search and the questions have a limit of their own. With none,
    // the check's own cliques are the candidates and nothing is asked; the toy's
    // copies are then not short, as with the option off
    let fx = Fixture::new("cover-limit");
    let cnf = fx.path("rows-4.cnf");
    rows(4, 9).write(&cnf);
    let none = go(&cnf, &["--carddemandcover=1", "--carddemandcoverticks=0", "--conflicts=0"]);
    let c = cover(&none);
    assert_eq!((c["complete"], c["own"], c["questions"]), (0, 0, 0), "{}", none.stdout);
    assert_eq!(demand(&none)["short"], 0, "{}", none.stdout);
    // the whole choice's own work, then limits from nothing to past it: the work
    // stays within the limit and what it allows, and at the whole limit the
    // result is the unlimited one
    let full = go(&cnf, &["--carddemandcover=1", "--conflicts=0"]);
    let whole = cover(&full)["own"];
    assert!(whole > 0, "{}", full.stdout);
    let k = whole.div_ceil(1000);
    for limit in [1, k / 4, k / 2, k.saturating_sub(1), k, k + 1] {
        let opt = format!("--carddemandcoverticks={}", limit);
        let r = go(&cnf, &["--carddemandcover=1", opt.as_str(), "--conflicts=0"]);
        let c = cover(&r);
        // the helper looks at its limit between propagations: a little past it
        assert!(c["own"] <= limit * 1000 + 20_000, "limit {}K: own {}\n{}", limit, c["own"], r.stdout);
        if limit * 1000 >= whole + 20_000 {
            assert_eq!(c, cover(&full), "limit {}K", limit);
        }
    }
    let r = go(&cnf, &["--carddemandcover=1", &format!("--carddemandcoverticks={}", k + 20), "--conflicts=0"]);
    assert_eq!(cover(&r), cover(&full));
}

#[test]
fn off_there_is_no_line_of_the_choice() {
    // the stock list of these tests gives --carddemandcover=0: no line of the
    // choice, and the run of the list is the run with the 0 given once more
    let fx = Fixture::new("cover-off");
    let cnf = fx.path("toy-8.cnf");
    toy(8, 17).write(&cnf);
    let plain = go(&cnf, &["--conflicts=1000"]);
    let zero = go(&cnf, &["--carddemandcover=0", "--conflicts=1000"]);
    assert!(!plain.stdout.contains("c card demandcover"), "{}", plain.stdout);
    assert_eq!(plain.stats, zero.stats);
    assert_eq!(plain.workclock, zero.workclock);
    assert_eq!(demand(&plain), demand(&zero));
}

#[test]
fn both_parts_of_the_choice_are_on_by_default() {
    // (since 2026-12-23, the owner's call after the run of the five steps on
    // the three tracks; bead SAT-playground-d96.105)  The binary's defaults
    // without the two passes of the stage that refute a toy this small first
    // (cutting planes, and the bound over separate parts): the choice has its
    // line, the read is short and refutes the formula, and the run is the
    // one that is given --carddemandcover=3. With the 0 there is no line, and
    // the read is not short.
    let fx = Fixture::new("cover-default");
    let cnf = fx.path("toy-8.cnf");
    toy(8, 17).write(&cnf);
    let others = ["--structplanes=0", "--structparts=0", "--conflicts=1000"];
    let with = |extra: &[&str]| {
        let mut options: Vec<&str> = others.to_vec();
        options.extend_from_slice(extra);
        common::run_shipped(&cnf, &options, &[])
    };
    let plain = with(&[]);
    assert_eq!(plain.status, "UNSATISFIABLE", "{}", plain.stdout);
    assert_eq!(demand(&plain)["short"], 1, "{}", plain.stdout);
    assert!(conflicts(&plain) <= 1, "{}", plain.stdout);
    let given = with(&["--carddemandcover=3"]);
    common::assert_same_trajectory(&plain, &given, "no option v --carddemandcover=3");
    assert_eq!((demand(&plain), cover(&plain)), (demand(&given), cover(&given)));
    let zero = with(&["--carddemandcover=0"]);
    assert!(!zero.stdout.contains("c card demandcover"), "{}", zero.stdout);
    assert_eq!(demand(&zero)["short"], 0, "{}", zero.stdout);
}
