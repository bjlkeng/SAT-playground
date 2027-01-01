//! The parts pass (bead SAT-playground-dhs.1, src/structparts.rs,
//! `--structparts`, on by default since 2026-12-20): a recovered cardinality
//! constraint over literals whose other clauses fall into separate parts,
//! each part asked alone by a helper solver how many of its counted literals
//! can be true.
//!
//! What must hold: parts whose numbers add up to too few are refuted with a
//! proof the gate accepts, from either side of an "exactly"; where the count
//! can be met the parts' models are put together into a model of the whole
//! formula; on random formulas of the shape the answer is the answer without
//! the pass; where the pass answers nothing the search is the one without
//! it, step for step, with the work clock higher by the pass's own work;
//! its work stays inside its limit; under a tight memory limit it steps
//! aside; and where the count reader's own limit cut its reading short, the
//! pass reads again.
//!
//! The formulas are written the way the count reader reads them: a decision
//! diagram for "at least k" or "exactly k" (tools/card_toy_proof.py,
//! `dd_nodes`; tools/card_read_check.py, `dd_exact`).

mod common;

use common::{random_3sat, run, run_shipped, solver_bin, Fixture, STOCK_PATH};
use std::collections::HashMap;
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

fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// A run on the stock path with a proof file; the status and the output.
fn run_proof(cnf: &Path, proof: &Path, options: &[&str]) -> (String, String) {
    for suffix in ["", ".pbp", ".derived.cnf"] {
        let _ = fs::remove_file(format!("{}{}", proof.display(), suffix));
    }
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s").args(STOCK_PATH).args(options).arg(cnf).arg(proof);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

fn pass_line(stdout: &str) -> String {
    stdout.lines().find(|l| l.starts_with("c structparts status=")).unwrap_or("").to_string()
}

/// How the pass ended, from its line.
fn pass_status(stdout: &str) -> String {
    pass_line(stdout).strip_prefix("c structparts status=").map(|rest| rest.split_whitespace().next().unwrap_or("").to_string()).unwrap_or_default()
}

fn pass_text(stdout: &str, key: &str) -> Option<String> {
    pass_line(stdout).split_whitespace().find_map(|t| t.strip_prefix(&format!("{}=", key)).map(|v| v.to_string()))
}

fn pass_field(stdout: &str, key: &str) -> Option<u64> {
    pass_text(stdout, key).and_then(|v| v.parse().ok())
}

fn model_of(stdout: &str) -> Vec<i64> {
    let mut m = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                let l: i64 = tok.parse().unwrap();
                if l != 0 {
                    m.push(l);
                }
            }
        }
    }
    m
}

fn satisfies(clauses: &[Vec<i64>], model: &[i64]) -> bool {
    let set: std::collections::HashSet<i64> = model.iter().copied().collect();
    clauses.iter().all(|c| c.iter().any(|l| set.contains(l)))
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, per_cent: u64) -> bool {
        self.below(100) < per_cent
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kid {
    True,
    False,
    Var(i64),
}

/// A decision diagram for "at least k of ys": node (i, c) decides ys[i] with
/// c still needed (tools/card_toy_proof.py, `dd_nodes`, one way, with the
/// third clause). The root is asserted.
fn at_least(ys: &[i64], k: usize, top: &mut i64, out: &mut Vec<Vec<i64>>) {
    fn node(i: usize, c: usize, ys: &[i64], top: &mut i64, out: &mut Vec<Vec<i64>>, memo: &mut HashMap<(usize, usize), i64>) -> Kid {
        let n = ys.len();
        if c == 0 {
            return Kid::True;
        }
        if c > n - i {
            return Kid::False;
        }
        if let Some(&v) = memo.get(&(i, c)) {
            return Kid::Var(v);
        }
        *top += 1;
        let v = *top;
        memo.insert((i, c), v);
        let hi = node(i + 1, c - 1, ys, top, out, memo);
        let lo = node(i + 1, c, ys, top, out, memo);
        let y = ys[i];
        let with = |mut base: Vec<i64>, kid: Kid| {
            if let Kid::Var(q) = kid {
                base.push(q);
            }
            base
        };
        if hi != Kid::True {
            out.push(with(vec![-v, -y], hi));
        }
        if lo != Kid::True {
            out.push(with(vec![-v, y], lo));
        }
        if hi != Kid::True && lo != Kid::True && !(hi == Kid::False && lo == Kid::False) {
            out.push(with(with(vec![-v], hi), lo));
        }
        Kid::Var(v)
    }
    let mut memo = HashMap::new();
    match node(0, k, ys, top, out, &mut memo) {
        Kid::Var(root) => out.push(vec![root]),
        Kid::False => out.push(vec![]),
        Kid::True => {}
    }
}

/// A decision diagram for "exactly k of ys", as the rook formulas write it
/// (tools/card_read_check.py, `dd_exact`, with the third clause).
fn exactly(ys: &[i64], k: usize, top: &mut i64, out: &mut Vec<Vec<i64>>) {
    fn node(i: usize, c: i64, ys: &[i64], top: &mut i64, out: &mut Vec<Vec<i64>>, memo: &mut HashMap<(usize, i64), i64>) -> Kid {
        let n = ys.len();
        if c < 0 || c > (n - i) as i64 {
            return Kid::False;
        }
        if i == n {
            return Kid::True;
        }
        if let Some(&v) = memo.get(&(i, c)) {
            return Kid::Var(v);
        }
        let hi = node(i + 1, c - 1, ys, top, out, memo);
        let lo = node(i + 1, c, ys, top, out, memo);
        *top += 1;
        let v = *top;
        memo.insert((i, c), v);
        let y = ys[i];
        if hi == Kid::False || lo == Kid::False {
            let (kid, forced) = if hi == Kid::False { (lo, -y) } else { (hi, y) };
            out.push(vec![-v, forced]);
            if let Kid::Var(q) = kid {
                out.push(vec![-v, -forced, q]);
                out.push(vec![-v, q]);
            }
        } else {
            if let Kid::Var(q) = hi {
                out.push(vec![-v, -y, q]);
            }
            if let Kid::Var(q) = lo {
                out.push(vec![-v, y, q]);
            }
            if let (Kid::Var(a), Kid::Var(b)) = (hi, lo) {
                out.push(vec![-v, a, b]);
            }
        }
        Kid::Var(v)
    }
    let mut memo = HashMap::new();
    match node(0, k as i64, ys, top, out, &mut memo) {
        Kid::Var(root) => out.push(vec![root]),
        Kid::False => out.push(vec![]),
        Kid::True => {}
    }
}

/// Clauses "not both" along a path over the variables a..a+n-1: at most
/// (n + 1) / 2 of them can be true.
fn path(a: i64, n: i64) -> Vec<Vec<i64>> {
    (0..n - 1).map(|i| vec![-(a + i), -(a + i + 1)]).collect()
}

/// Clauses "one of the two" along a path: at least n / 2 of them are true.
fn cover(a: i64, n: i64) -> Vec<Vec<i64>> {
    (0..n - 1).map(|i| vec![a + i, a + i + 1]).collect()
}

fn triangle(a: i64) -> Vec<Vec<i64>> {
    vec![vec![-a, -a - 1], vec![-a, -a - 2], vec![-a - 1, -a - 2]]
}

/// The parts' clauses over the variables 1..=n and a constraint over all of
/// them: "at least k", or "exactly k".
fn formula(parts: &[Vec<Vec<i64>>], n: i64, k: usize, exact: bool) -> (usize, Vec<Vec<i64>>) {
    let mut cl: Vec<Vec<i64>> = parts.iter().flatten().cloned().collect();
    let ys: Vec<i64> = (1..=n).collect();
    let mut top = n;
    if exact {
        exactly(&ys, k, &mut top, &mut cl);
    } else {
        at_least(&ys, k, &mut top, &mut cl);
    }
    (top as usize, cl)
}

const ON: &str = "--structparts=1";

#[test]
fn three_triangles_are_refuted_with_a_proof_the_gate_accepts() {
    // each triangle allows one of its three: at most 3 of the nine, and 4 are asked for
    let fx = Fixture::new("parts-triangles");
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 9, 4, false);
    let cnf = fx.path("t.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("t.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!((pass_field(&out, "parts"), pass_field(&out, "sum"), pass_field(&out, "need")), (Some(3), Some(3), Some(4)));
    assert_eq!(gate(&cnf, &proof), "ok");
    // with 3 asked for there is a model, and the pass builds it
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 9, 3, false);
    let cnf = fx.path("t3.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("t3.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    assert!(satisfies(&cl, &model_of(&out)));
}

#[test]
fn paths_are_bounded_by_questions_to_the_helper() {
    // paths of 9 and 11 vertices allow 5 and 6: 11 of the twenty, and the
    // first model of a part is not its best, so the pass has to ask for more
    let fx = Fixture::new("parts-paths");
    let parts = [path(1, 9), path(10, 11)];
    let (n, cl) = formula(&parts, 20, 12, false);
    let cnf = fx.path("p12.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("p12.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(pass_field(&out, "sum"), Some(11));
    assert!(pass_field(&out, "questions").unwrap() >= 4, "{}", pass_line(&out));
    assert_eq!(gate(&cnf, &proof), "ok");
    let (n, cl) = formula(&parts, 20, 11, false);
    let cnf = fx.path("p11.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("p11.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    let model = model_of(&out);
    assert!(satisfies(&cl, &model));
    assert_eq!(model.iter().filter(|&&l| l > 0 && l <= 20).count(), 11);
}

#[test]
fn exactly_k_is_refuted_from_either_side_and_met_in_between() {
    let fx = Fixture::new("parts-exact");
    // "not both" paths of 5 and 7 allow at most 3 and 4: exactly 8 is too many
    let (n, cl) = formula(&[path(1, 5), path(6, 7)], 12, 8, true);
    let cnf = fx.path("many.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("many.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!((pass_field(&out, "need"), pass_field(&out, "need_negated")), (Some(8), Some(4)));
    assert_eq!(gate(&cnf, &proof), "ok");
    // "one of the two" paths of 5 and 7 need at least 2 and 3: exactly 4 is
    // too few, and that is read off the constraint over the negated literals
    let (n, cl) = formula(&[cover(1, 5), cover(6, 7)], 12, 4, true);
    let cnf = fx.path("few.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("few.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    // at most 3 + 4 of the twelve negated literals can be true, and 8 are needed
    assert_eq!((pass_field(&out, "need_negated"), pass_field(&out, "sum_negated")), (Some(8), Some(7)));
    assert_eq!(gate(&cnf, &proof), "ok");
    // every number between the two sides has a model with exactly that many true
    for k in 5..=10usize {
        let (n, cl) = formula(&[cover(1, 5), cover(6, 7)], 12, k, true);
        let cnf = fx.path(&format!("mid{}.cnf", k));
        write_cnf(&cnf, n, &cl);
        let (status, out) = run_proof(&cnf, &fx.path(&format!("mid{}.proof", k)), &[ON]);
        assert_eq!(status, "SATISFIABLE", "exactly {}", k);
        assert_eq!(pass_status(&out), "model", "exactly {}: {}", k, pass_line(&out));
        let model = model_of(&out);
        assert!(satisfies(&cl, &model), "exactly {}", k);
        assert_eq!(model.iter().filter(|&&l| l > 0 && l <= 12).count(), k);
    }
}

#[test]
fn counted_literals_in_no_other_clause_are_free() {
    // three triangles and two literals in no clause but the constraint's:
    // at most 3 + 2, and 6 are asked for
    let fx = Fixture::new("parts-free");
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 11, 6, false);
    let cnf = fx.path("f.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("f.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!((pass_field(&out, "free"), pass_field(&out, "sum")), (Some(2), Some(5)));
    assert_eq!(gate(&cnf, &proof), "ok");
    // with 5 asked for, both free literals have to be true in the model
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 11, 5, false);
    let cnf = fx.path("f5.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("f5.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    let model = model_of(&out);
    assert!(satisfies(&cl, &model) && model.contains(&10) && model.contains(&11));
}

#[test]
fn a_part_may_have_variables_of_its_own() {
    // the first part's variable 10 is true exactly when 1 or 2 is, and then
    // 3 is false; it reaches three of the nine counted variables and stays
    // in its part. The part allows one of 1, 2, 3.
    let fx = Fixture::new("parts-own");
    let own = vec![vec![-1, 10], vec![-2, 10], vec![-10, 1, 2], vec![-10, -3], vec![-1, -2]];
    let mut cl: Vec<Vec<i64>> = own;
    cl.extend(triangle(4));
    cl.extend(triangle(7));
    let ys: Vec<i64> = (1..=9).collect();
    let mut top = 10;
    at_least(&ys, 4, &mut top, &mut cl);
    let cnf = fx.path("o.cnf");
    write_cnf(&cnf, top as usize, &cl);
    let proof = fx.path("o.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!((pass_field(&out, "parts"), pass_field(&out, "sum")), (Some(3), Some(3)));
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn a_part_without_a_model_refutes_the_formula() {
    let fx = Fixture::new("parts-dead");
    let dead = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2], vec![-1, -3]];
    let (n, cl) = formula(&[dead, triangle(4), triangle(7)], 9, 2, false);
    let cnf = fx.path("d.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("d.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(pass_text(&out, "where").as_deref(), Some("part"));
    assert_eq!(gate(&cnf, &proof), "ok");
}

/// Three groups of three equal variables: a group has none or all three
/// true, so 0, 3, 6 or 9 of the nine.
fn all_or_nothing(k: usize) -> (usize, Vec<Vec<i64>>) {
    let group = |a: i64| vec![vec![-a, a + 1], vec![-a - 1, a + 2], vec![-a - 2, a]];
    formula(&[group(1), group(4), group(7)], 9, k, true)
}

#[test]
fn a_gap_is_left_to_the_search_and_the_search_is_the_one_without_the_pass() {
    // exactly 4 of nine: the parts reach 0 and 3 each, so the sums 0..=9 are
    // not ruled out by adding up, and no part has a model with one true
    let fx = Fixture::new("parts-gap");
    let (n, cl) = all_or_nothing(4);
    let cnf = fx.path("g.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("g.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "open", "{}", pass_line(&out));
    assert_eq!(pass_text(&out, "where").as_deref(), Some("gap"));
    assert_eq!(gate(&cnf, &proof), "ok");
    // the readers run in both runs; the pass derives nothing
    let plain = run(&cnf, &["--card=1"], &[]);
    let with = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    assert_eq!(plain.workclock["search_ticks"], with.workclock["search_ticks"]);
    let spent = pass_field(&with.stdout, "ticks").unwrap() + pass_field(&with.stdout, "read_again").unwrap();
    assert!(spent > 0);
    assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "the work clock");
    // exactly 6 has a model, and the pass finds it from the parts' two models
    let (n, cl) = all_or_nothing(6);
    let cnf = fx.path("g6.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("g6.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    assert!(satisfies(&cl, &model_of(&out)));
}

#[test]
fn one_part_is_not_the_shape_and_the_search_is_the_one_without_the_pass() {
    // one path under the constraint: nothing to add up
    let fx = Fixture::new("parts-one");
    let (n, cl) = formula(&[path(1, 16)], 16, 9, false);
    let cnf = fx.path("one.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1"], &[]);
    let with = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(pass_status(&with.stdout), "one-part", "{}", pass_line(&with.stdout));
    assert_eq!(pass_field(&with.stdout, "questions"), Some(0));
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    let spent = pass_field(&with.stdout, "ticks").unwrap();
    assert!(spent > 0);
    assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "the work clock");
}

#[test]
fn a_part_that_is_most_of_the_formula_is_not_the_shape() {
    // a clique of 24 vertices (276 clauses "not both") and one more edge,
    // under "at least 2 of the 26": two parts, and the first holds more than
    // half of the formula's clauses. Its question would be the formula's own.
    let fx = Fixture::new("parts-large");
    let mut clique: Vec<Vec<i64>> = Vec::new();
    for a in 1..=24i64 {
        for b in a + 1..=24 {
            clique.push(vec![-a, -b]);
        }
    }
    let (n, cl) = formula(&[clique, vec![vec![-25, -26]]], 26, 2, false);
    assert!(2 * 276 > cl.len(), "the clique is not most of the formula ({} clauses)", cl.len());
    let cnf = fx.path("big.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1"], &[]);
    let with = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(pass_status(&with.stdout), "one-large-part", "{}", pass_line(&with.stdout));
    assert_eq!((pass_field(&with.stdout, "parts"), pass_field(&with.stdout, "largest"), pass_field(&with.stdout, "questions")), (Some(2), Some(276), Some(0)));
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    let spent = pass_field(&with.stdout, "ticks").unwrap();
    assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "the work clock");
}

#[test]
fn alone_on_the_stock_path_the_count_readers_work_is_on_the_passes_line() {
    // Review round 4. With no engine and no other pass that uses the count
    // reader, the option turns the reader on for this pass alone: its work
    // is then the pass's (`readers` on the line), the grid reader does not
    // run, and the clock is higher by the line's three numbers exactly.
    let fx = Fixture::new("parts-alone");
    let (n, cl) = formula(&[path(1, 16)], 16, 9, false);
    let cnf = fx.path("one.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &[], &[]);
    let with = run(&cnf, &[ON], &[]);
    assert_eq!(pass_status(&with.stdout), "one-part", "{}", pass_line(&with.stdout));
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    let readers = pass_field(&with.stdout, "readers").unwrap();
    assert!(readers > 0);
    let spent = readers + pass_field(&with.stdout, "read_again").unwrap() + pass_field(&with.stdout, "ticks").unwrap();
    assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "the work clock");
    // beside the count engine the reader is the engine's, and the line says 0
    let with = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(pass_field(&with.stdout, "readers"), Some(0));
    // a formula with nothing to read: the reader's work and nothing else
    let cnf = fx.path("r.cnf");
    random_3sat(200, 4.26, 7, &cnf);
    let plain = run(&cnf, &[], &[]);
    let with = run(&cnf, &[ON], &[]);
    assert_eq!(pass_status(&with.stdout), "none");
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    assert_eq!(with.workclock["work"], plain.workclock["work"] + pass_field(&with.stdout, "readers").unwrap(), "the work clock");
}

#[test]
fn nothing_recovered_no_work() {
    let fx = Fixture::new("parts-none");
    let cnf = fx.path("r.cnf");
    random_3sat(200, 4.26, 7, &cnf);
    let plain = run(&cnf, &["--card=1"], &[]);
    let with = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(pass_status(&with.stdout), "none");
    common::assert_same_trajectory(&plain, &with, "random 3-SAT with the pass on");
}

#[test]
fn on_by_default() {
    // On by default since 2026-12-20, the owner's call (bead dhs.5). With
    // every default on, the pass has a line: on a formula this small the
    // cutting-planes pass, which comes before it in the stage, may refute
    // it first, and the pass then says so.
    let fx = Fixture::new("parts-default");
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 9, 4, false);
    let cnf = fx.path("t.cnf");
    write_cnf(&cnf, n, &cl);
    let shipped = run_shipped(&cnf, &[], &[]);
    assert_eq!(shipped.status, "UNSATISFIABLE");
    let status = pass_status(&shipped.stdout);
    assert!(status == "refuted" || pass_line(&shipped.stdout).contains("where=refuted-before"), "{}", pass_line(&shipped.stdout));
    // with that pass off by name the parts pass refutes the formula, and no
    // option is the option given: the same counters, work clock and line
    let alone = run_shipped(&cnf, &["--structplanes=0"], &[]);
    assert_eq!(pass_status(&alone.stdout), "refuted", "{}", pass_line(&alone.stdout));
    let named = run_shipped(&cnf, &["--structplanes=0", ON], &[]);
    common::assert_same_trajectory(&alone, &named, "no option against --structparts=1");
    assert_eq!(pass_line(&alone.stdout), pass_line(&named.stdout));
    // the 0 turns it off, and the stock path gives the 0
    let zero = run_shipped(&cnf, &["--structplanes=0", "--structparts=0"], &[]);
    assert!(!zero.stdout.contains("c structparts "), "a line of the pass with --structparts=0");
    let stock = run(&cnf, &[], &[]);
    assert!(!stock.stdout.contains("c structparts "), "a line of the pass on the stock path");
    // and on the stock path the option alone turns the stage on for it
    let with = run(&cnf, &[ON], &[]);
    assert_eq!(pass_status(&with.stdout), "refuted");
}

#[test]
fn without_a_proof_file_the_pass_answers_too() {
    let fx = Fixture::new("parts-noproof");
    let (n, cl) = formula(&[path(1, 9), path(10, 11)], 20, 12, false);
    let cnf = fx.path("p.cnf");
    write_cnf(&cnf, n, &cl);
    let with = run(&cnf, &[ON], &[]);
    assert_eq!(with.status, "UNSATISFIABLE");
    assert_eq!(pass_status(&with.stdout), "refuted");
    assert_eq!(with.stats.get("conflicts").copied().unwrap_or(0), 0, "the search did not run");
    // the same verdict and the same work with a proof file as without one
    let (_, out) = run_proof(&cnf, &fx.path("p.proof"), &[ON]);
    assert_eq!(pass_field(&out, "ticks"), pass_field(&with.stdout, "ticks"));
}

#[test]
fn the_work_stays_inside_the_limit() {
    // Whatever the limit, the pass's work stays inside it: it refutes with a
    // proof the gate accepts, or it leaves the formula to the search.
    let fx = Fixture::new("parts-limit");
    let (n, cl) = formula(&[path(1, 9), path(10, 11), triangle(21), triangle(24)], 26, 14, false);
    let cnf = fx.path("l.cnf");
    write_cnf(&cnf, n, &cl);
    let full = run(&cnf, &[ON], &[]);
    assert_eq!(pass_status(&full.stdout), "refuted", "{}", pass_line(&full.stdout));
    let need = pass_field(&full.stdout, "ticks").unwrap();
    let (mut refuted, mut left) = (0, 0);
    let mut limits: Vec<u64> = (0..=24).map(|i| need * i / 20 / 1000).collect();
    limits.extend([need / 1000 + 1, need / 1000 + 50, 0, 1]);
    limits.sort();
    limits.dedup();
    for limit in limits {
        let proof = fx.path(&format!("l-{}.proof", limit));
        let option = format!("--structpartsticks={}", limit);
        let (status, out) = run_proof(&cnf, &proof, &[ON, &option]);
        assert_eq!(status, "UNSATISFIABLE", "limit {}K", limit);
        let st = pass_status(&out);
        if let Some(ticks) = pass_field(&out, "ticks") {
            // (a tenth over: a helper looks at its limit between two propagations)
            assert!(ticks <= limit * 1000 + limit * 100, "limit {}K: the pass did {} ticks ({})", limit, ticks, st);
        }
        if st == "refuted" {
            refuted += 1;
        } else {
            assert!(st == "limit" || st == "stopped" || st == "no-budget-for-proof", "limit {}K: {}", limit, pass_line(&out));
            left += 1;
        }
        assert_eq!(gate(&cnf, &proof), "ok", "limit {}K ({})", limit, st);
    }
    assert!(refuted >= 2 && left >= 5, "{} refuted, {} left to the search", refuted, left);
}

#[test]
fn a_tautology_in_the_input_is_no_empty_clause() {
    // tautologies and a repeated literal in the parts and beside them: the
    // helper must not be handed an empty clause for them
    let fx = Fixture::new("parts-taut");
    let (n, mut cl) = formula(&[path(1, 5), path(6, 7)], 12, 7, false);
    cl.insert(0, vec![1, -1]);
    cl.insert(3, vec![2, 7, -2]);
    cl.push(vec![-6, -7, -6]);
    cl.push(vec![n as i64, -(n as i64)]);
    let cnf = fx.path("t.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("t.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE", "{}", pass_line(&out));
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    assert!(satisfies(&cl, &model_of(&out)));
    let (n, mut cl) = formula(&[path(1, 5), path(6, 7)], 12, 8, false);
    cl.insert(0, vec![1, -1]);
    cl.insert(3, vec![2, 7, -2]);
    cl.push(vec![-6, -7, -6]);
    let cnf = fx.path("t8.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("t8.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(gate(&cnf, &proof), "ok");
}

/// Random parts over the variables 1..=n: each a random graph of "not both"
/// clauses or "one of the two" clauses, some with a variable of their own, a
/// few counted literals in no clause, and a constraint over all of them.
fn random_parts(seed: u64) -> (usize, Vec<Vec<i64>>, i64) {
    let mut r = Lcg(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut cl: Vec<Vec<i64>> = Vec::new();
    let mut n = 0i64;
    let parts = 2 + r.below(3);
    let mut sizes = Vec::new();
    for _ in 0..parts {
        let size = 3 + r.below(6) as i64;
        sizes.push((n + 1, size));
        n += size;
    }
    let free = r.below(3) as i64;
    n += free;
    // the parts' own variables come after the counted ones
    let mut top = n;
    for &(a, size) in &sizes {
        let sign: i64 = if r.chance(70) { -1 } else { 1 };
        for i in 0..size {
            for j in i + 1..size {
                if j == i + 1 || r.chance(30) {
                    cl.push(vec![sign * (a + i), sign * (a + j)]);
                }
            }
        }
        if r.chance(30) {
            // a variable of the part's own: true when its first literal is, and then its last is false
            top += 1;
            cl.push(vec![-a, top]);
            cl.push(vec![-top, -(a + size - 1)]);
        }
    }
    let ys: Vec<i64> = (1..=n).collect();
    let k = 1 + r.below(n as u64) as usize;
    if r.chance(50) {
        exactly(&ys, k, &mut top, &mut cl);
    } else {
        at_least(&ys, k.max(2), &mut top, &mut cl);
    }
    (top as usize, cl, n)
}

#[test]
fn random_formulas_of_the_shape_keep_their_answer() {
    let fx = Fixture::new("parts-random");
    let (mut refuted, mut models, mut other) = (0, 0, 0);
    for seed in 1..=60u64 {
        let (n, cl, counted) = random_parts(seed);
        let cnf = fx.path(&format!("r{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &[], &[]);
        let proof = fx.path(&format!("r{}.proof", seed));
        let (status, out) = run_proof(&cnf, &proof, &[ON]);
        assert_eq!(status, plain.status, "seed {}: {}", seed, pass_line(&out));
        let st = pass_status(&out);
        if status == "UNSATISFIABLE" {
            assert_eq!(gate(&cnf, &proof), "ok", "seed {} ({})", seed, pass_line(&out));
        } else {
            assert!(satisfies(&cl, &model_of(&out)), "seed {}", seed);
        }
        match st.as_str() {
            "refuted" => refuted += 1,
            "model" => models += 1,
            // fewer than eight counted literals, one part, or a count the reader does not return
            "none" | "one-part" | "open" => other += 1,
            _ => panic!("seed {} ({} counted): {}", seed, counted, pass_line(&out)),
        }
    }
    assert!(refuted >= 8 && models >= 8, "{} refuted, {} models, {} other", refuted, models, other);
}

/// A run on the stock path under a real address-space limit (bytes): the
/// exit code (-1 when a signal ended the process) and the output.
fn limited(cnf: &Path, options: &[&str], bytes: u64) -> (i32, String) {
    limited_proof(cnf, None, options, bytes)
}

/// The same with a proof file, when one is named.
fn limited_proof(cnf: &Path, proof: Option<&Path>, options: &[&str], bytes: u64) -> (i32, String) {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-n").args(STOCK_PATH).args(options).arg(cnf);
    if let Some(proof) = proof {
        for suffix in ["", ".pbp", ".derived.cnf"] {
            let _ = fs::remove_file(format!("{}{}", proof.display(), suffix));
        }
        cmd.arg(proof);
    }
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    unsafe {
        cmd.pre_exec(move || {
            let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
            if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let out = cmd.output().expect("run sat-solver");
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn short_of_memory_the_pass_steps_aside() {
    // Under an address-space limit a megabyte apart: a run that the solver
    // with the readers alone survives must not die with the pass, and must
    // not answer wrongly.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("parts-room");
    // eight paths of 30 vertices allow 15 each: 120, and 121 are asked for
    let parts: Vec<Vec<Vec<i64>>> = (0..8).map(|p| path(1 + 30 * p, 30)).collect();
    let (n, cl) = formula(&parts, 240, 121, false);
    let cnf = fx.path("m.cnf");
    write_cnf(&cnf, n, &cl);
    let base = ["--card=1", "--conflicts=2000"];
    let (mut survived, mut refuted, mut aside, mut with_proof) = (0, 0, 0, 0);
    for mb in 8..=64u64 {
        let bytes = mb << 20;
        let (plain, plain_out) = limited(&cnf, &base, bytes);
        if !(plain == 0 || plain == 20) || !(plain_out.contains("s UNKNOWN") || plain_out.contains("s UNSATISFIABLE")) {
            continue;
        }
        survived += 1;
        let mut opts: Vec<&str> = base.to_vec();
        opts.push(ON);
        let (code, out) = limited(&cnf, &opts, bytes);
        assert!(code == 0 || code == 20, "{} MiB: the run died (exit code {}) {}", mb, code, pass_line(&out));
        assert!(!out.contains("s SATISFIABLE"), "{} MiB: a model of a formula without one", mb);
        match pass_status(&out).as_str() {
            "refuted" => refuted += 1,
            "no-room" => aside += 1,
            other => panic!("{} MiB: {} ({})", mb, other, pass_line(&out)),
        }
        // with a proof file (review round 4: the proof's own buffers were
        // not under a limit in any test): the run does not die either, and
        // a refutation's proof passes the gate
        let proof = fx.path(&format!("m-{}.proof", mb));
        let (plain_code, _) = limited_proof(&cnf, Some(&proof), &base, bytes);
        if plain_code == 0 || plain_code == 20 {
            let (code, out) = limited_proof(&cnf, Some(&proof), &opts, bytes);
            assert!(code == 0 || code == 20, "{} MiB, with a proof file: the run died (exit code {}) {}", mb, code, pass_line(&out));
            if pass_status(&out) == "refuted" {
                with_proof += 1;
                if with_proof <= 2 {
                    assert_eq!(gate(&cnf, &proof), "ok", "{} MiB", mb);
                }
            }
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(refuted >= 5 && aside >= 5, "{} survived: {} refuted, {} stepped aside", survived, refuted, aside);
    assert!(with_proof >= 3, "refuted with a proof file at {} limits only", with_proof);
}

#[test]
fn many_small_parts_are_added_up() {
    // sixty pairs "not both" allow one each: 60 of the 120, and 61 are asked for
    let fx = Fixture::new("parts-many");
    let pairs: Vec<Vec<Vec<i64>>> = (0..60).map(|p| vec![vec![-(2 * p + 1), -(2 * p + 2)]]).collect();
    let (n, cl) = formula(&pairs, 120, 61, false);
    let cnf = fx.path("m61.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("m61.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!((pass_field(&out, "parts"), pass_field(&out, "sum")), (Some(60), Some(60)));
    assert_eq!(gate(&cnf, &proof), "ok");
    // exactly 37 of them: a model with 37 pairs used and 23 left empty
    let (n, cl) = formula(&pairs, 120, 37, true);
    let cnf = fx.path("m37.cnf");
    write_cnf(&cnf, n, &cl);
    let (status, out) = run_proof(&cnf, &fx.path("m37.proof"), &[ON]);
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(pass_status(&out), "model", "{}", pass_line(&out));
    let model = model_of(&out);
    assert!(satisfies(&cl, &model));
    assert_eq!(model.iter().filter(|&&l| l > 0 && l <= 120).count(), 37);
}

#[test]
fn a_reading_that_stopped_at_a_kinds_share_is_read_again() {
    // Review round 1. The count reader gives its reading of diagrams half
    // of what is left and stops there without an error; a diagram whose
    // root comes later in the file is then not read, and the reading used
    // to call itself finished. Here a diagram over 80 literals comes first
    // and the four triangles' own diagram after it: whatever the reader's
    // limit, the pass has to find the second one (by its own reading where
    // the first was cut) and refute.
    let fx = Fixture::new("parts-share");
    let mut cl: Vec<Vec<i64>> = Vec::new();
    let first: Vec<i64> = (1..=80).collect();
    let second: Vec<i64> = (81..=92).collect();
    let mut top = 92;
    at_least(&first, 40, &mut top, &mut cl);
    for a in [81, 84, 87, 90] {
        cl.extend(triangle(a));
    }
    at_least(&second, 5, &mut top, &mut cl);
    let cnf = fx.path("s.cnf");
    write_cnf(&cnf, top as usize, &cl);
    let mut again = 0;
    for limit in [1u64, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 450, 500, 522, 550, 600, 800, 1500, 100_000] {
        let option = format!("--cardreadticks={}", limit);
        let with = run(&cnf, &[ON, &option], &[]);
        assert_eq!(with.status, "UNSATISFIABLE", "reader limit {}K", limit);
        assert_eq!(pass_status(&with.stdout), "refuted", "reader limit {}K: {}", limit, pass_line(&with.stdout));
        if pass_field(&with.stdout, "read_again").unwrap() > 0 {
            again += 1;
        }
    }
    assert!(again >= 5, "the pass read again at {} limits only", again);
}

/// "At least k of xs" by a network of adders and compare clauses on its
/// bits (tools/card_toy_proof.py: `popcount` with both ways, `full_adder`,
/// `half_adder`, `compare_at_least`): a few clauses an input, whatever k is.
fn at_least_by_adders(xs: &[i64], k: usize, top: &mut i64, out: &mut Vec<Vec<i64>>) {
    let mut cols: Vec<Vec<i64>> = vec![xs.to_vec()];
    let mut bits: Vec<i64> = Vec::new();
    let mut w = 0;
    while w < cols.len() {
        while cols[w].len() > 2 {
            let (a, b, c) = (cols[w].pop().unwrap(), cols[w].pop().unwrap(), cols[w].pop().unwrap());
            let (s, m) = (*top + 1, *top + 2);
            *top += 2;
            out.extend([vec![-a, -b, m], vec![-a, -c, m], vec![-b, -c, m], vec![-a, b, c, s], vec![a, -b, c, s], vec![a, b, -c, s], vec![-a, -b, -c, s]]);
            out.extend([vec![a, b, -m], vec![a, c, -m], vec![b, c, -m], vec![a, b, c, -s], vec![-a, -b, c, -s], vec![-a, b, -c, -s], vec![a, -b, -c, -s]]);
            cols[w].insert(0, s);
            if cols.len() == w + 1 {
                cols.push(Vec::new());
            }
            cols[w + 1].push(m);
        }
        if cols[w].len() == 2 {
            let (a, b) = (cols[w].pop().unwrap(), cols[w].pop().unwrap());
            let (s, m) = (*top + 1, *top + 2);
            *top += 2;
            out.extend([vec![-a, -b, m], vec![-a, b, s], vec![a, -b, s], vec![a, -m], vec![b, -m], vec![a, b, -s], vec![-a, -b, -s]]);
            cols[w].push(s);
            if cols.len() == w + 1 {
                cols.push(Vec::new());
            }
            cols[w + 1].push(m);
        }
        bits.push(cols[w][0]);
        w += 1;
    }
    for i in 0..bits.len() {
        if (k >> i) & 1 == 1 {
            let mut c = vec![bits[i]];
            c.extend((i + 1..bits.len()).filter(|&h| (k >> h) & 1 == 0).map(|h| bits[h]));
            out.push(c);
        }
    }
}

#[test]
fn a_large_counter_under_a_tight_memory_limit_costs_no_run_its_life() {
    // Review round 2. Two parts of 2,000 counted literals each (200 groups of
    // ten, at most one of a group), under "at least 401 of the 4,000" written
    // with adders: a small formula and a large counter (2,000 literals,
    // threshold 201). The counter's clauses were a buffer of 32 MiB behind a
    // memory question of 18 MiB, and at 47 to 54 MiB the allocator ended the
    // run. Now the buffer is reserved exactly, and a "no" ends the pass.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("parts-counter-room");
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for part in 0..2i64 {
        let a0 = 1 + 2000 * part;
        for g in 0..200i64 {
            let vs: Vec<i64> = (0..10).map(|i| a0 + 10 * g + i).collect();
            for i in 0..10 {
                for j in i + 1..10 {
                    cl.push(vec![-vs[i], -vs[j]]);
                }
            }
            if g > 0 {
                cl.push(vec![-(a0 + 10 * (g - 1)), -vs[1]]);
            }
        }
    }
    let xs: Vec<i64> = (1..=4000).collect();
    let mut top = 4000;
    at_least_by_adders(&xs, 401, &mut top, &mut cl);
    let cnf = fx.path("adders.cnf");
    write_cnf(&cnf, top as usize, &cl);
    let base = ["--card=1", "--conflicts=2000"];
    let (mut survived, mut aside) = (0, 0);
    for mb in 40..=66u64 {
        let bytes = mb << 20;
        let (plain, plain_out) = limited(&cnf, &base, bytes);
        if plain != 0 || !plain_out.contains("s UNKNOWN") {
            continue;
        }
        survived += 1;
        let mut opts: Vec<&str> = base.to_vec();
        opts.push(ON);
        let (code, out) = limited(&cnf, &opts, bytes);
        assert!(code == 0 || code == 20, "{} MiB: the run died (exit code {}) {}", mb, code, pass_line(&out));
        assert!(!out.contains("s SATISFIABLE"), "{} MiB: a model of a formula without one", mb);
        let st = pass_status(&out);
        assert!(st == "no-room" || st == "refuted" || st == "limit" || st == "no-budget-for-proof", "{} MiB: {}", mb, pass_line(&out));
        if st == "no-room" && pass_text(&out, "where").as_deref() == Some("bounds") {
            aside += 1;
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(aside >= 3, "the counter was refused at {} limits only", aside);
}

#[test]
fn where_the_readers_limit_cut_the_reading_short_the_pass_reads_again() {
    let fx = Fixture::new("parts-again");
    let (n, cl) = formula(&[path(1, 9), path(10, 11)], 20, 12, false);
    let cnf = fx.path("a.cnf");
    write_cnf(&cnf, n, &cl);
    // with a limit of 1,000 ticks the count reader returns nothing
    let proof = fx.path("a.proof");
    let (status, out) = run_proof(&cnf, &proof, &[ON, "--cardreadticks=1"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert!(pass_field(&out, "read_again").unwrap() > 0);
    assert_eq!(gate(&cnf, &proof), "ok");
    // without its own reading the pass has nothing to look at
    let (status, out) = run_proof(&cnf, &fx.path("b.proof"), &[ON, "--cardreadticks=1", "--structpartsreadticks=0"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "none", "{}", pass_line(&out));
    // and where the reader finished, nothing is read twice
    let (_, out) = run_proof(&cnf, &fx.path("c.proof"), &[ON]);
    assert_eq!(pass_field(&out, "read_again"), Some(0));
}

// ---------------------------------------------------------------------------
// The split bound (option `structpartscut`, on by default since 2026-12-23;
// bead SAT-playground-d96.48). Where the constraint's literals lie in one part, the
// part is cut along breadth-first layers, the clauses across are left out, and
// the sides are bounded as parts are. A refutation's proof is in two places:
// the counters and the sum in the stage's VeriPB file, the helper's lines in
// the DRAT proof; the gate checks both.
// ---------------------------------------------------------------------------

const CUT: &str = "--structpartscut=1";

fn cut_text(stdout: &str) -> Option<String> {
    pass_text(stdout, "cut")
}

#[test]
fn off_the_split_bound_looks_for_no_cut_and_it_is_on_by_default() {
    // the path of 16 under "at least 9": one part. The stock list of these
    // tests gives --structpartscut=0: no cut is looked for, and the run is
    // the one that is given the 0 once more, field for field
    let fx = Fixture::new("cut-off");
    let (n, cl) = formula(&[path(1, 16)], 16, 9, false);
    let cnf = fx.path("p.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1", ON], &[]);
    assert_eq!(pass_status(&plain.stdout), "one-part", "{}", pass_line(&plain.stdout));
    assert_eq!(cut_text(&plain.stdout), None, "a cut field without the option");
    let zero = run(&cnf, &["--card=1", ON, "--structpartscut=0"], &[]);
    common::assert_same_trajectory(&plain, &zero, "--structpartscut=0 against the stock list");
    assert_eq!(pass_line(&plain.stdout), pass_line(&zero.stdout));
    // on by default since 2026-12-23, the owner's call (bead d96.105): the
    // binary's defaults (without the cutting-planes pass, which comes before
    // this one and refutes a formula this small) cut the path and refute the
    // formula, and are the run that is given the option
    let shipped = run_shipped(&cnf, &["--structplanes=0"], &[]);
    assert_eq!(pass_status(&shipped.stdout), "refuted", "{}", pass_line(&shipped.stdout));
    assert_eq!(cut_text(&shipped.stdout).as_deref(), Some("taken"), "{}", pass_line(&shipped.stdout));
    let named = run_shipped(&cnf, &["--structplanes=0", CUT], &[]);
    common::assert_same_trajectory(&shipped, &named, "no option against --structpartscut=1");
    assert_eq!(pass_line(&shipped.stdout), pass_line(&named.stdout));
    // and with the 0 they look for no cut
    let off = run_shipped(&cnf, &["--structplanes=0", "--structpartscut=0"], &[]);
    assert_eq!(cut_text(&off.stdout), None, "{}", pass_line(&off.stdout));
}

#[test]
fn a_path_is_refuted_across_its_cut_with_a_proof_the_gate_accepts() {
    // the cut in the middle leaves two paths of 8, which allow 4 each: 8 < 9
    let fx = Fixture::new("cut-path");
    for (len, need) in [(16i64, 9usize), (24, 13), (40, 21)] {
        let (n, cl) = formula(&[path(1, len)], len, need, false);
        let cnf = fx.path(&format!("p{}.cnf", len));
        write_cnf(&cnf, n, &cl);
        let proof = fx.path(&format!("p{}.proof", len));
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT]);
        assert_eq!(status, "UNSATISFIABLE", "{}", pass_line(&out));
        assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
        assert_eq!(pass_text(&out, "where").as_deref(), Some("cut"));
        assert_eq!(cut_text(&out).as_deref(), Some("taken"));
        assert_eq!(pass_text(&out, "cut_sides"), Some(format!("{}/{}", len / 2, len / 2)));
        assert_eq!(pass_field(&out, "sum"), Some(need as u64 - 1), "{}", pass_line(&out));
        // the search does not run: the units and the clause of the sum are
        // the empty clause at the root
        let conflicts: u64 = out.lines().find_map(|l| l.strip_prefix("c conflicts:")).and_then(|t| t.split_whitespace().next()).and_then(|t| t.parse().ok()).unwrap_or(0);
        assert!(conflicts <= 1, "path of {}: the search ran ({} conflicts)", len, conflicts);
        assert_eq!(gate(&cnf, &proof), "ok", "path of {}", len);
    }
    // without a proof file the helper's word is the answer, with the same work
    let (n, cl) = formula(&[path(1, 16)], 16, 9, false);
    let cnf = fx.path("q.cnf");
    write_cnf(&cnf, n, &cl);
    let with = run(&cnf, &["--card=1", ON, CUT], &[]);
    assert_eq!(with.status, "UNSATISFIABLE");
    assert_eq!(pass_status(&with.stdout), "refuted");
    let (_, out) = run_proof(&cnf, &fx.path("q.proof"), &["--card=1", ON, CUT]);
    assert_eq!(pass_field(&out, "ticks"), pass_field(&with.stdout, "ticks"), "the work with a proof file and without one");
}

#[test]
fn the_negated_direction_is_refuted_after_a_cut_too() {
    // "one of the two" along a path of 16 needs at least 8 true literals,
    // and half of that on each side; "exactly 7" is refuted from the side of
    // "at most 7": at least 9 false, of which each half allows 4
    let fx = Fixture::new("cut-negated");
    let (n, cl) = formula(&[cover(1, 16)], 16, 7, true);
    let cnf = fx.path("c.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("c.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(pass_text(&out, "where").as_deref(), Some("cut"));
    assert_eq!(pass_field(&out, "sum_negated"), Some(8), "{}", pass_line(&out));
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn where_the_cut_refutes_nothing_the_search_is_the_one_without_it() {
    // a cut taken and the sides' models reaching the need (the path of 16
    // under "at least 8", which has a model), a cut too large (a path of 8),
    // and no cut at all (a clique): the search is the one without the
    // option, with the work higher by the cut's own work exactly
    let fx = Fixture::new("cut-same");
    let mut clique: Vec<Vec<i64>> = Vec::new();
    for a in 1..=10i64 {
        for b in a + 1..=10 {
            clique.push(vec![-a, -b]);
        }
    }
    let cases: Vec<(&str, (usize, Vec<Vec<i64>>), &str)> = vec![
        ("open", formula(&[path(1, 16)], 16, 8, false), "taken"),
        ("large", formula(&[path(1, 8)], 8, 5, false), "large"),
        ("uneven", formula(&[clique], 10, 2, false), "uneven"),
    ];
    for (name, (n, cl), why) in cases {
        let cnf = fx.path(&format!("{}.cnf", name));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &["--card=1", ON], &[]);
        let with = run(&cnf, &["--card=1", ON, CUT], &[]);
        assert_eq!(cut_text(&with.stdout).as_deref(), Some(why), "{}: {}", name, pass_line(&with.stdout));
        if why == "taken" {
            assert_eq!(pass_status(&with.stdout), "open", "{}: {}", name, pass_line(&with.stdout));
            assert!(pass_field(&with.stdout, "questions").unwrap() >= 2, "{}", pass_line(&with.stdout));
        }
        assert_eq!(plain.status, with.status, "{}", name);
        assert_eq!(plain.stats, with.stats, "{}: the -s counters differ", name);
        assert_eq!(plain.workclock["search_ticks"], with.workclock["search_ticks"], "{}", name);
        let spent = pass_field(&with.stdout, "ticks").unwrap() - pass_field(&plain.stdout, "ticks").unwrap();
        assert!(spent > 0, "{}: the look costs something", name);
        assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "{}: the work clock", name);
    }
    // where the pass answers without a cut, the option changes nothing
    let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 9, 4, false);
    let cnf = fx.path("t.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1", ON], &[]);
    let with = run(&cnf, &["--card=1", ON, CUT], &[]);
    common::assert_same_trajectory(&plain, &with, "three triangles with the option");
    assert_eq!(pass_line(&plain.stdout), pass_line(&with.stdout));
}

#[test]
fn a_side_without_a_model_refutes_the_formula() {
    // the path of 16 with the four clauses over 1 and 2 that leave no model:
    // after the cut the side of 1 and 2 has none, and its helper's lines are
    // the refutation
    let fx = Fixture::new("cut-dead");
    let mut p = path(1, 16);
    p.extend([vec![1, 2], vec![1, -2], vec![-1, 2]]);
    let (n, cl) = formula(&[p], 16, 4, false);
    let cnf = fx.path("d.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("d.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(pass_text(&out, "where").as_deref(), Some("part"), "{}", pass_line(&out));
    assert_eq!(cut_text(&out).as_deref(), Some("taken"));
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn the_cuts_work_stays_inside_its_limit() {
    // Whatever the cut's limit, the pass's work after the cut stays inside
    // it: it refutes with a proof the gate accepts, or it leaves the formula
    // to the search. The limit counts from where the pass stood when the cut
    // was taken, so the work before it (the reading, the split, the cut) is
    // the run's with the smallest limit.
    let fx = Fixture::new("cut-limit");
    let (n, cl) = formula(&[path(1, 40)], 40, 21, false);
    let cnf = fx.path("l.cnf");
    write_cnf(&cnf, n, &cl);
    let full = run(&cnf, &["--card=1", ON, CUT], &[]);
    assert_eq!(pass_status(&full.stdout), "refuted", "{}", pass_line(&full.stdout));
    let start = run(&cnf, &["--card=1", ON, CUT, "--structpartscutticks=0"], &[]);
    let before = pass_field(&start.stdout, "ticks").unwrap();
    let need = pass_field(&full.stdout, "ticks").unwrap() - before;
    let (mut refuted, mut left) = (0, 0);
    let mut limits: Vec<u64> = (0..=24).map(|i| need * i / 20 / 1000).collect();
    limits.extend([need / 1000 + 1, need / 1000 + 50, 0, 1]);
    limits.sort();
    limits.dedup();
    for limit in limits {
        let proof = fx.path(&format!("l-{}.proof", limit));
        let option = format!("--structpartscutticks={}", limit);
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, &option]);
        assert_eq!(status, "UNSATISFIABLE", "limit {}K", limit);
        let st = pass_status(&out);
        let ticks = pass_field(&out, "ticks").unwrap();
        // (a tenth over: a helper looks at its limit between two propagations)
        assert!(ticks <= before + limit * 1000 + limit * 100 + 8, "limit {}K: the pass did {} ticks after {} ({})", limit, ticks - before, before, st);
        if st == "refuted" {
            refuted += 1;
        } else {
            assert!(st == "limit" || st == "no-budget-for-proof", "limit {}K: {}", limit, pass_line(&out));
            left += 1;
        }
        assert_eq!(gate(&cnf, &proof), "ok", "limit {}K ({})", limit, st);
    }
    assert!(refuted >= 2 && left >= 5, "{} refuted, {} left to the search", refuted, left);
}

/// Two random graphs of "not both" clauses joined by a few edges (a small cut
/// between them), a constraint over all their vertices near what they allow.
fn random_bottleneck(seed: u64) -> (usize, Vec<Vec<i64>>, i64) {
    let mut r = Lcg(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
    let a = 10 + r.below(10) as i64;
    let b = 10 + r.below(10) as i64;
    let n = a + b;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for (lo, hi) in [(1, a), (a + 1, n)] {
        // a path through the side (so that it is one piece) and more edges
        for v in lo..hi {
            cl.push(vec![-v, -(v + 1)]);
        }
        for v in lo..=hi {
            for w in v + 2..=hi {
                if r.chance(12) {
                    cl.push(vec![-v, -w]);
                }
            }
        }
    }
    // the edges between the two sides: one or two
    cl.push(vec![-a, -(a + 1)]);
    if r.chance(50) {
        cl.push(vec![-(1 + r.below(a as u64) as i64), -(a + 1 + r.below(b as u64) as i64)]);
    }
    let ys: Vec<i64> = (1..=n).collect();
    let mut top = n;
    let k = (n as usize) / 3 + r.below(9) as usize;
    at_least(&ys, k, &mut top, &mut cl);
    (top as usize, cl, n)
}

#[test]
fn random_formulas_with_a_small_cut_keep_their_answer() {
    let fx = Fixture::new("cut-random");
    let (mut refuted, mut other) = (0, 0);
    for seed in 1..=40u64 {
        let (n, cl, _) = random_bottleneck(seed);
        let cnf = fx.path(&format!("r{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &[], &[]);
        let proof = fx.path(&format!("r{}.proof", seed));
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT]);
        assert_eq!(status, plain.status, "seed {}: {}", seed, pass_line(&out));
        if status == "UNSATISFIABLE" {
            assert_eq!(gate(&cnf, &proof), "ok", "seed {} ({})", seed, pass_line(&out));
        } else {
            assert!(satisfies(&cl, &model_of(&out)), "seed {}", seed);
        }
        if pass_status(&out) == "refuted" && pass_text(&out, "where").as_deref() == Some("cut") {
            refuted += 1;
        } else {
            other += 1;
        }
    }
    assert!(refuted >= 5, "{} refuted after a cut, {} other", refuted, other);
}

#[test]
fn short_of_memory_the_cut_steps_aside() {
    // Under an address-space limit a megabyte apart: a run that the solver
    // with the pass and no cut survives must not die with the cut, and must
    // not answer wrongly; a refutation's proof passes the gate.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("cut-room");
    // a path of 240: halves of 120 allow 60 each, and 121 are asked for
    let (n, cl) = formula(&[path(1, 240)], 240, 121, false);
    let cnf = fx.path("m.cnf");
    write_cnf(&cnf, n, &cl);
    let base = ["--card=1", "--conflicts=2000", ON];
    let (mut survived, mut refuted, mut aside, mut with_proof) = (0, 0, 0, 0);
    for mb in 8..=64u64 {
        let bytes = mb << 20;
        let (plain, plain_out) = limited(&cnf, &base, bytes);
        if !(plain == 0 || plain == 20) || !(plain_out.contains("s UNKNOWN") || plain_out.contains("s UNSATISFIABLE")) {
            continue;
        }
        survived += 1;
        let mut opts: Vec<&str> = base.to_vec();
        opts.push(CUT);
        let (code, out) = limited(&cnf, &opts, bytes);
        assert!(code == 0 || code == 20, "{} MiB: the run died (exit code {}) {}", mb, code, pass_line(&out));
        assert!(!out.contains("s SATISFIABLE"), "{} MiB: a model of a formula without one", mb);
        match pass_status(&out).as_str() {
            "refuted" => refuted += 1,
            "no-room" => aside += 1,
            other => panic!("{} MiB: {} ({})", mb, other, pass_line(&out)),
        }
        let proof = fx.path(&format!("m-{}.proof", mb));
        let (plain_code, _) = limited_proof(&cnf, Some(&proof), &base, bytes);
        if plain_code == 0 || plain_code == 20 {
            let (code, out) = limited_proof(&cnf, Some(&proof), &opts, bytes);
            assert!(code == 0 || code == 20, "{} MiB, with a proof file: the run died (exit code {}) {}", mb, code, pass_line(&out));
            if pass_status(&out) == "refuted" {
                with_proof += 1;
                if with_proof <= 2 {
                    assert_eq!(gate(&cnf, &proof), "ok", "{} MiB", mb);
                }
            }
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(refuted >= 3, "{} survived: {} refuted, {} stepped aside", survived, refuted, aside);
    assert!(with_proof >= 3, "refuted with a proof file at {} limits only", with_proof);
}

// ---------------------------------------------------------------------------
// An input literal counted in place of an equal literal of the encoding
// (option `structpartsequiv`, off by default; bead SAT-playground-d96.94).
//
// What must hold: where the count reader returns a state of the counter in
// place of the input it stands for, the pass with the option counts the
// input, and a formula the split bound missed by that one unit is refuted
// with a proof the gate accepts, from either side of the "exactly"; a
// formula with a model keeps it; the answer on random formulas is the answer
// without the pass; where no literal is exchanged the search is the one
// without the option, with the work clock higher by the look's own work
// exactly; the look stays inside its limit; without the split bound, and by
// default, nothing is looked at; and under a tight memory limit no run dies.

const EQUIV: &str = "--structpartsequiv=1";

/// "Exactly k of x1..xn" as the 1-ZC files of the 2024 track write it (the
/// clauses of 1-ZC-512-K-65 that are no edge are these, as a set, for n = 512
/// and k = 65: log/zcread-2026-12-23/zc_encoding.py). A state s(i, c) says
/// "after x1..xi exactly c of them are true", i = 1..n, c = 0..min(i, k),
/// numbered from n + 1 in the order i, then c. The first layer is the two
/// clauses (x1 v s(1,0)) and (-x1 v s(1,1)); a step from a = s(i-1, c) with
/// x = xi to lo = s(i, c) and hi = s(i, c+1) is six clauses; in each layer
/// the states from which k can still be reached are one at most and one at
/// least; the last state s(n, k) is a unit clause, and so is the negation of
/// every state from which k can no longer be reached. The count reader reads
/// it as "at least k of x2..xn and -s(1,0)" and "at least n - k" of their
/// negations: s(1,0) is "x1 is false". Returns the last variable.
fn automaton(n: i64, k: i64, out: &mut Vec<Vec<i64>>) -> i64 {
    assert!(k >= 1 && k <= n);
    let mut s: HashMap<(i64, i64), i64> = HashMap::new();
    let mut top = n;
    for i in 1..=n {
        for c in 0..=i.min(k) {
            top += 1;
            s.insert((i, c), top);
        }
    }
    out.push(vec![1, s[&(1, 0)]]);
    out.push(vec![-1, s[&(1, 1)]]);
    for i in 2..=n {
        let x = i;
        for c in 0..=(i - 1).min(k) {
            let a = s[&(i - 1, c)];
            let lo = s[&(i, c)];
            match s.get(&(i, c + 1)) {
                Some(&hi) => out.extend([vec![-a, -x, hi], vec![-a, x, lo], vec![-hi, -x, a], vec![-lo, x, a], vec![-hi, -a, x], vec![-lo, -a, -x]]),
                None => {
                    // the count is at k already: one more is not allowed
                    let below = s[&(i - 1, c - 1)];
                    out.extend([vec![-a, -x], vec![-a, lo], vec![-lo, -x, below], vec![-lo, x, a], vec![-lo, -below, x], vec![-lo, -a, -x]]);
                }
            }
        }
    }
    let dead = |i: i64, c: i64| c + (n - i) < k;
    for i in 1..=n {
        let row: Vec<i64> = (0..=i.min(k)).filter(|&c| !dead(i, c)).map(|c| s[&(i, c)]).collect();
        for a in 0..row.len() {
            for b in a + 1..row.len() {
                out.push(vec![-row[a], -row[b]]);
            }
        }
        out.push(row);
    }
    out.push(vec![s[&(n, k)]]);
    let mut gone: Vec<i64> = Vec::new();
    for i in 1..=n {
        for c in 0..=i.min(k) {
            if dead(i, c) {
                gone.push(s[&(i, c)]);
            }
        }
    }
    gone.sort();
    out.extend(gone.into_iter().map(|v| vec![-v]));
    top
}

/// Clauses over x1..xn and "exactly k of x1..xn" as that counter.
fn zc(graph: Vec<Vec<i64>>, n: i64, k: i64) -> (usize, Vec<Vec<i64>>) {
    let mut cl = graph;
    let top = automaton(n, k, &mut cl);
    (top as usize, cl)
}

fn equiv_text(stdout: &str) -> Option<String> {
    pass_text(stdout, "equiv")
}

#[test]
fn the_counter_of_the_test_formulas_means_exactly_k() {
    // with every state set to what it means (s(i, c) is true exactly when c
    // of x1..xi are true), the counter's clauses hold for the assignments of
    // x1..x5 with exactly two true, and for no other
    let mut cl: Vec<Vec<i64>> = Vec::new();
    let top = automaton(5, 2, &mut cl);
    for bits in 0u32..32 {
        let mut model: Vec<i64> = (1..=5).map(|v| if bits >> (v - 1) & 1 == 1 { v } else { -v }).collect();
        let mut var = 5;
        for i in 1..=5i64 {
            let count = (0..i).filter(|b| bits >> b & 1 == 1).count() as i64;
            for c in 0..=i.min(2) {
                var += 1;
                model.push(if c == count { var } else { -var });
            }
        }
        assert_eq!(var, top);
        assert_eq!(satisfies(&cl, &model), bits.count_ones() == 2, "x = {:05b}", bits);
    }
}

#[test]
fn an_input_behind_the_counters_first_state_is_counted_and_the_path_is_refuted() {
    let fx = Fixture::new("equiv-path");
    for (len, need) in [(16i64, 9i64), (24, 13), (40, 21)] {
        let (n, cl) = zc(path(1, len), len, need);
        let cnf = fx.path(&format!("p{}.cnf", len));
        write_cnf(&cnf, n, &cl);
        // without the option the first state of the counter is counted, in no
        // kept clause: the path x2..x_len is cut, its halves allow (len - 2) / 2
        // together, and with that literal the sum is what is needed
        let without = run(&cnf, &["--card=1", ON, CUT], &[]);
        assert_eq!(without.status, "UNSATISFIABLE", "the search refutes it");
        assert_eq!(pass_status(&without.stdout), "open", "{}", pass_line(&without.stdout));
        assert_eq!(pass_field(&without.stdout, "free"), Some(1), "{}", pass_line(&without.stdout));
        assert_eq!(pass_field(&without.stdout, "lits"), Some(len as u64));
        assert_eq!(equiv_text(&without.stdout), None, "a field of the option without it");
        // with it x1 is counted: the path of len is cut in the middle and each
        // half allows len / 4
        let proof = fx.path(&format!("p{}.proof", len));
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV]);
        assert_eq!(status, "UNSATISFIABLE", "{}", pass_line(&out));
        assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
        assert_eq!(pass_text(&out, "where").as_deref(), Some("cut"));
        assert_eq!(equiv_text(&out).as_deref(), Some("taken"), "{}", pass_line(&out));
        assert_eq!((pass_field(&out, "equiv_free"), pass_field(&out, "equiv_linked"), pass_field(&out, "equiv_swapped")), (Some(1), Some(1), Some(1)));
        assert_eq!(pass_field(&out, "free"), Some(0), "{}", pass_line(&out));
        assert_eq!(pass_text(&out, "cut_sides"), Some(format!("{}/{}", len / 2, len / 2)), "{}", pass_line(&out));
        assert_eq!(pass_field(&out, "sum"), Some(need as u64 - 1), "{}", pass_line(&out));
        let conflicts: u64 = out.lines().find_map(|l| l.strip_prefix("c conflicts:")).and_then(|t| t.split_whitespace().next()).and_then(|t| t.parse().ok()).unwrap_or(0);
        assert!(conflicts <= 1, "path of {}: the search ran ({} conflicts)", len, conflicts);
        assert_eq!(gate(&cnf, &proof), "ok", "path of {}", len);
        // the exchange is a line of the proof: the link, and the check of
        // the constraint over the exchanged literals
        let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).expect("the stage's proof");
        let first = len + 1;
        assert!(pbp.lines().any(|l| l == format!("rup 1 x{} 1 x1 >= 1 ;", first)), "no link line for x{}", first);
        assert!(pbp.lines().any(|l| l.starts_with("e ") && l.contains(" 1 x1 ") && l.contains(&format!(">= {} :", need)) && !l.contains(&format!("x{} ", first))), "no check of the exchanged constraint");
        // without a proof file the answer and the work are the same
        let with = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
        assert_eq!(with.status, "UNSATISFIABLE");
        assert_eq!(pass_status(&with.stdout), "refuted");
        assert_eq!(pass_field(&with.stdout, "ticks"), pass_field(&out, "ticks"), "the work with a proof file and without one");
    }
}

#[test]
fn a_formula_with_a_model_keeps_it_with_the_exchange() {
    // the path of 16 has an independent set of 8: "exactly 8" has a model,
    // and with x1 counted the halves' models reach it
    let fx = Fixture::new("equiv-model");
    let (n, cl) = zc(path(1, 16), 16, 8);
    let cnf = fx.path("m.cnf");
    write_cnf(&cnf, n, &cl);
    let proof = fx.path("m.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV]);
    assert_eq!(status, "SATISFIABLE", "{}", pass_line(&out));
    assert_eq!(equiv_text(&out).as_deref(), Some("taken"), "{}", pass_line(&out));
    assert_eq!(pass_status(&out), "open", "{}", pass_line(&out));
    assert!(satisfies(&cl, &model_of(&out)));
}

#[test]
fn the_negated_direction_is_refuted_with_the_exchange_too() {
    // "one of the two" along a path of 16 needs 8 true literals; "exactly 7"
    // is refuted from the side of "at most 7": 9 false, where each half
    // allows 4. Without the option the state "x1 is false" counts as one
    // more false literal, and 4 + 4 + 1 reach the 9. For this side the link
    // is "x1 implies that state's negation", a chain of two clauses.
    let fx = Fixture::new("equiv-negated");
    let (n, cl) = zc(cover(1, 16), 16, 7);
    let cnf = fx.path("c.cnf");
    write_cnf(&cnf, n, &cl);
    let without = run(&cnf, &["--card=1", ON, CUT], &[]);
    assert_eq!(without.status, "UNSATISFIABLE");
    assert_eq!(pass_status(&without.stdout), "open", "{}", pass_line(&without.stdout));
    let proof = fx.path("c.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
    assert_eq!(pass_text(&out, "where").as_deref(), Some("cut"));
    assert_eq!(equiv_text(&out).as_deref(), Some("taken"));
    assert_eq!(pass_field(&out, "sum_negated"), Some(8), "{}", pass_line(&out));
    assert_eq!(gate(&cnf, &proof), "ok");
    let pbp = fs::read_to_string(format!("{}.pbp", proof.display())).expect("the stage's proof");
    assert!(pbp.lines().any(|l| l == "rup 1 ~x17 1 ~x1 >= 1 ;"), "no link line for the negated side");
}

/// The clauses with the variables renamed, the sign of about half of them
/// exchanged, and the clauses and their literals shuffled (as
/// log/fivedecided-2026-12-24/rename.py makes its copies with `flip`).
fn renamed_and_flipped(vars: usize, clauses: &[Vec<i64>], seed: u64) -> Vec<Vec<i64>> {
    let mut rng = Lcg(seed);
    let mut perm: Vec<i64> = (1..=vars as i64).collect();
    for i in (1..perm.len()).rev() {
        let j = rng.below(i as u64 + 1) as usize;
        perm.swap(i, j);
    }
    let flip: Vec<bool> = (0..=vars).map(|_| rng.chance(50)).collect();
    let mut out: Vec<Vec<i64>> = clauses
        .iter()
        .map(|c| {
            let mut d: Vec<i64> = c.iter().map(|&l| {
                let v = l.unsigned_abs() as usize;
                let w = perm[v - 1];
                if (l > 0) != flip[v] { w } else { -w }
            }).collect();
            for i in (1..d.len()).rev() {
                let j = rng.below(i as u64 + 1) as usize;
                d.swap(i, j);
            }
            d
        })
        .collect();
    for i in (1..out.len()).rev() {
        let j = rng.below(i as u64 + 1) as usize;
        out.swap(i, j);
    }
    out
}

#[test]
fn the_counter_is_read_and_the_path_refuted_with_signs_exchanged() {
    // The counter of the 1-ZC files renamed, shuffled and with the signs of
    // about half of the variables exchanged. Until 2026-12-31 the count reader
    // read no count from such a copy (1-ZC-512-K-67: "status=none readers=0";
    // bead SAT-playground-d96.124), and the pass had nothing to split. Now it
    // reads "exactly need" and refutes the path as it does as written, and
    // with the binary's defaults the pass ends as it does on the formula as
    // written.
    let fx = Fixture::new("equiv-flipped");
    for (len, need) in [(16i64, 9i64), (24, 13)] {
        let (n, cl) = zc(path(1, len), len, need);
        let cnf = fx.path(&format!("p{}.cnf", len));
        write_cnf(&cnf, n, &cl);
        let as_written = run_shipped(&cnf, &[], &[]);
        assert_eq!(as_written.status, "UNSATISFIABLE", "path of {}, the defaults", len);
        for seed in 1..=3u64 {
            let other = renamed_and_flipped(n, &cl, seed);
            let cnf = fx.path(&format!("p{}-{}.cnf", len, seed));
            write_cnf(&cnf, n, &other);
            let proof = fx.path(&format!("p{}-{}.proof", len, seed));
            let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV]);
            assert_eq!(status, "UNSATISFIABLE", "path of {}, copy {}: {}", len, seed, pass_line(&out));
            assert_eq!(pass_status(&out), "refuted", "path of {}, copy {}: {}", len, seed, pass_line(&out));
            assert_eq!(pass_text(&out, "where").as_deref(), Some("cut"), "{}", pass_line(&out));
            assert_eq!(pass_field(&out, "lits"), Some(len as u64), "{}", pass_line(&out));
            // A copy can read the constraint over the negated literals ("at least len - need of
            // the negations"), as the flipped copy of 1-ZC-512-K-67 does (need=445
            // need_negated=67): the pass bounds both directions, so either order is the count.
            let pair = (pass_field(&out, "need"), pass_field(&out, "need_negated"));
            let want = (Some(need as u64), Some((len - need) as u64));
            assert!(pair == want || pair == (want.1, want.0), "{}", pass_line(&out));
            assert_eq!(gate(&cnf, &proof), "ok", "path of {}, copy {}", len, seed);
            let shipped = run_shipped(&cnf, &[], &[]);
            assert_eq!(shipped.status, "UNSATISFIABLE", "path of {}, copy {}, the defaults", len, seed);
            assert_eq!(pass_status(&shipped.stdout), pass_status(&as_written.stdout), "path of {}, copy {}, the defaults: {}", len, seed, pass_line(&shipped.stdout));
        }
    }
}

#[test]
fn where_no_literal_is_exchanged_the_search_is_the_one_without_the_option() {
    let fx = Fixture::new("equiv-same");
    // (1) no counted literal in no kept clause: nothing is looked at, and
    // the run is the run without the option, field for field
    let (n, cl) = formula(&[path(1, 16)], 16, 8, false);
    let cnf = fx.path("a.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1", ON, CUT], &[]);
    let with = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
    common::assert_same_trajectory(&plain, &with, "no free literal");
    assert_eq!(pass_line(&plain.stdout), pass_line(&with.stdout));
    // (2) a counted literal in no clause but the constraint's own, with no
    // input behind it: the look is made, nothing is exchanged, and the
    // search is the same with the work higher by the look's own work
    for (name, (n, cl), free) in [("open", formula(&[path(1, 15)], 16, 8, false), 1), ("refuted", formula(&[path(1, 16)], 17, 10, false), 1), ("few", formula(&[triangle(1), vec![vec![-3, -4]]], 9, 2, false), 5)] {
        let cnf = fx.path(&format!("b-{}.cnf", name));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &["--card=1", ON, CUT], &[]);
        let with = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
        assert_eq!(equiv_text(&plain.stdout), None);
        assert_eq!(equiv_text(&with.stdout).as_deref(), Some("none"), "{}: {}", name, pass_line(&with.stdout));
        assert_eq!((pass_field(&with.stdout, "equiv_free"), pass_field(&with.stdout, "equiv_swapped")), (Some(free), Some(0)), "{}", name);
        assert_eq!(pass_status(&plain.stdout), pass_status(&with.stdout), "{}", name);
        assert_eq!(plain.status, with.status, "{}", name);
        assert_eq!(plain.stats, with.stats, "{}: the -s counters differ", name);
        assert_eq!(plain.workclock["search_ticks"], with.workclock["search_ticks"], "{}", name);
        let spent = pass_field(&with.stdout, "equiv_ticks").unwrap();
        assert!(spent > 0, "{}: the look costs something", name);
        assert_eq!(pass_field(&with.stdout, "ticks").unwrap(), pass_field(&plain.stdout, "ticks").unwrap() + spent, "{}: the pass's work", name);
        assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "{}: the work clock", name);
        // every other field of the line is the same
        let cut = |line: String| line.split(" equiv=").next().unwrap().split(" ticks=").next().unwrap().to_string();
        assert_eq!(cut(pass_line(&plain.stdout)), cut(pass_line(&with.stdout)), "{}", name);
    }
    // (3) more such literals than the look takes up: no work
    let (n, cl) = formula(&[path(1, 16)], 16 + 70, 12, false);
    let cnf = fx.path("c.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1", ON, CUT], &[]);
    let with = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
    common::assert_same_trajectory(&plain, &with, "many free literals");
    assert_eq!(equiv_text(&with.stdout).as_deref(), Some("many"), "{}", pass_line(&with.stdout));
    assert_eq!((pass_field(&with.stdout, "equiv_free"), pass_field(&with.stdout, "equiv_ticks")), (Some(70), Some(0)));
    // (4) where the pass answers without a cut, the option changes nothing:
    // three triangles and two free literals (refuted), and a model
    for need in [6usize, 5] {
        let (n, cl) = formula(&[triangle(1), triangle(4), triangle(7)], 11, need, false);
        let cnf = fx.path(&format!("d{}.cnf", need));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &["--card=1", ON, CUT], &[]);
        let with = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
        common::assert_same_trajectory(&plain, &with, "three triangles with the option");
        assert_eq!(pass_line(&plain.stdout), pass_line(&with.stdout));
    }
}

#[test]
fn without_the_split_bound_nothing_is_looked_at_and_by_default_the_literal_is_exchanged() {
    let fx = Fixture::new("equiv-off");
    let (n, cl) = zc(path(1, 16), 16, 9);
    let cnf = fx.path("p.cnf");
    write_cnf(&cnf, n, &cl);
    // the option acts with the split bound only
    let plain = run(&cnf, &["--card=1", ON], &[]);
    let with = run(&cnf, &["--card=1", ON, EQUIV], &[]);
    common::assert_same_trajectory(&plain, &with, "the option without the split bound");
    assert_eq!(pass_line(&plain.stdout), pass_line(&with.stdout));
    assert_eq!(equiv_text(&with.stdout), None);
    // on by default since 2026-12-24 (the owner's call, bead
    // SAT-playground-d96.122): the binary's defaults (without the
    // cutting-planes pass, which refutes a formula this small before this
    // pass) are the run that is given the option, and refute the formula
    // with the literal exchanged
    let shipped = run_shipped(&cnf, &["--structplanes=0"], &[]);
    let on = run_shipped(&cnf, &["--structplanes=0", EQUIV], &[]);
    common::assert_same_trajectory(&shipped, &on, "no option against --structpartsequiv=1");
    assert_eq!(pass_line(&shipped.stdout), pass_line(&on.stdout));
    assert_eq!(shipped.status, "UNSATISFIABLE");
    assert_eq!(pass_status(&shipped.stdout), "refuted", "{}", pass_line(&shipped.stdout));
    assert_eq!(equiv_text(&shipped.stdout).as_deref(), Some("taken"));
    // given the 0 they exchange nothing and leave it open
    let zero = run_shipped(&cnf, &["--structplanes=0", "--structpartsequiv=0"], &[]);
    assert_eq!(equiv_text(&zero.stdout), None, "{}", pass_line(&zero.stdout));
    assert_eq!(pass_status(&zero.stdout), "open", "{}", pass_line(&zero.stdout));
}

#[test]
fn the_looks_work_stays_inside_its_limit() {
    // Whatever the option's limit, its work stays inside it: with too little
    // for the first scan nothing is looked at and the run is the run without
    // the option; with too little for the second scan the chain "x1 implies
    // the state's negation" is not found and nothing is exchanged; with too
    // little left for the look for a cut on the exchanged set the exchange
    // is undone (`equiv=cut-limit`), and the pass does what it does without
    // the option; with enough the formula is refuted, with a proof the gate
    // accepts.
    let fx = Fixture::new("equiv-limit");
    let (n, cl) = zc(path(1, 16), 16, 9);
    let cnf = fx.path("l.cnf");
    write_cnf(&cnf, n, &cl);
    let plain = run(&cnf, &["--card=1", ON, CUT], &[]);
    let full = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
    assert_eq!(equiv_text(&full.stdout).as_deref(), Some("taken"), "{}", pass_line(&full.stdout));
    let need = pass_field(&full.stdout, "equiv_ticks").unwrap();
    assert!(need > 0);
    // (the pass's whole work in that run is more than the scans and the
    // exchanged set's look for a cut together)
    let top = pass_field(&full.stdout, "ticks").unwrap() / 1000 + 2;
    assert!(top > need / 1000 + 2);
    // the line without its work and without the option's fields
    let rest = |line: String| line.split(" equiv=").next().unwrap().split(" ticks=").next().unwrap().to_string();
    let (mut limit, mut none, mut back, mut taken) = (0u64, 0u64, 0u64, 0u64);
    let mut first_taken = None;
    for k in 0..=top {
        let option = format!("--structpartsequivticks={}", k);
        let proof = fx.path(&format!("l-{}.proof", k));
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV, &option]);
        assert_eq!(status, "UNSATISFIABLE", "limit {}K", k);
        let spent = pass_field(&out, "equiv_ticks").unwrap();
        assert!(spent <= k * 1000, "limit {}K: the option did {} ticks", k, spent);
        match equiv_text(&out).as_deref() {
            Some("limit") => {
                limit += 1;
                assert_eq!(spent, 0);
                assert_eq!((none, back, taken), (0, 0, 0), "limit {}K: a look that does not fit after one that did", k);
                // the run without the option, with one more field on the line
                let same = run(&cnf, &["--card=1", ON, CUT, EQUIV, &option], &[]);
                common::assert_same_trajectory(&plain, &same, "a look that did not fit");
            }
            Some("none") => {
                none += 1;
                assert_eq!((back, taken), (0, 0), "limit {}K: one scan after two", k);
                assert!(spent > 0 && spent < need, "limit {}K: {} of {}", k, spent, need);
                assert_eq!(pass_status(&out), "open", "{}", pass_line(&out));
            }
            Some("cut-limit") => {
                back += 1;
                assert_eq!(taken, 0, "limit {}K: an exchange undone after one that was kept", k);
                // both scans were made, and the pieces of the look for a cut
                // that fitted; the pass then does what it does without the
                // option: the same line, the same search, the work higher by
                // the option's own work
                assert!(spent >= need, "limit {}K: {} of {}", k, spent, need);
                assert_eq!(pass_status(&out), "open", "{}", pass_line(&out));
                let same = run(&cnf, &["--card=1", ON, CUT, EQUIV, &option], &[]);
                assert_eq!(equiv_text(&same.stdout).as_deref(), Some("cut-limit"));
                assert_eq!(pass_field(&same.stdout, "equiv_ticks"), Some(spent));
                assert_eq!(rest(pass_line(&plain.stdout)), rest(pass_line(&same.stdout)), "limit {}K", k);
                assert_eq!(pass_field(&same.stdout, "ticks").unwrap(), pass_field(&plain.stdout, "ticks").unwrap() + spent, "limit {}K: the pass's work", k);
                assert_eq!(plain.status, same.status);
                assert_eq!(plain.stats, same.stats, "limit {}K: the -s counters differ", k);
                assert_eq!(plain.workclock["search_ticks"], same.workclock["search_ticks"], "limit {}K", k);
                assert_eq!(same.workclock["work"], plain.workclock["work"] + spent, "limit {}K: the work clock", k);
            }
            Some("taken") => {
                taken += 1;
                first_taken.get_or_insert(k);
                assert_eq!(spent, need);
                assert_eq!(pass_status(&out), "refuted", "{}", pass_line(&out));
            }
            other => panic!("limit {}K: {:?} ({})", k, other, pass_line(&out)),
        }
        if k % 8 == 0 || first_taken.map(|t| k <= t + 2).unwrap_or(false) || k == top {
            assert_eq!(gate(&cnf, &proof), "ok", "limit {}K", k);
        }
    }
    assert!(limit >= 1 && none >= 1 && back >= 1 && taken >= 2, "{} limit, {} none, {} cut-limit, {} taken", limit, none, back, taken);
}

/// Two random graphs of "not both" clauses joined by one or two edges, and
/// "exactly k" of their vertices as the 1-ZC counter, k near what they allow.
fn random_zc(seed: u64) -> (usize, Vec<Vec<i64>>) {
    let mut r = Lcg(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
    let a = 8 + r.below(6) as i64;
    let b = 8 + r.below(6) as i64;
    let n = a + b;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for (lo, hi) in [(1, a), (a + 1, n)] {
        for v in lo..hi {
            cl.push(vec![-v, -(v + 1)]);
        }
        for v in lo..=hi {
            for w in v + 2..=hi {
                if r.chance(10) {
                    cl.push(vec![-v, -w]);
                }
            }
        }
    }
    cl.push(vec![-a, -(a + 1)]);
    if r.chance(50) {
        cl.push(vec![-(1 + r.below(a as u64) as i64), -(a + 1 + r.below(b as u64) as i64)]);
    }
    let k = n / 3 + r.below(7) as i64;
    zc(cl, n, k)
}

#[test]
fn random_formulas_behind_that_counter_keep_their_answer() {
    let fx = Fixture::new("equiv-random");
    let (mut taken, mut refuted, mut gained) = (0, 0, 0);
    for seed in 1..=60u64 {
        let (n, cl) = random_zc(seed);
        let cnf = fx.path(&format!("r{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        let plain = run(&cnf, &[], &[]);
        let without = run(&cnf, &["--card=1", ON, CUT], &[]);
        let proof = fx.path(&format!("r{}.proof", seed));
        let (status, out) = run_proof(&cnf, &proof, &["--card=1", ON, CUT, EQUIV]);
        assert_eq!(status, plain.status, "seed {}: {}", seed, pass_line(&out));
        if status == "UNSATISFIABLE" {
            assert_eq!(gate(&cnf, &proof), "ok", "seed {} ({})", seed, pass_line(&out));
        } else {
            assert!(satisfies(&cl, &model_of(&out)), "seed {}", seed);
        }
        if equiv_text(&out).as_deref() == Some("taken") {
            taken += 1;
        }
        if pass_status(&out) == "refuted" {
            refuted += 1;
            if pass_status(&without.stdout) != "refuted" {
                gained += 1;
            }
        }
    }
    assert!(taken >= 20, "a literal was exchanged on {} of 60 formulas", taken);
    assert!(refuted >= 5 && gained >= 2, "{} refuted by the pass, {} of them only with the exchange", refuted, gained);
}

#[test]
fn short_of_memory_the_look_costs_no_run_its_life() {
    // Under an address-space limit a megabyte apart: a run that the solver
    // with the split bound survives must not die with the option on top, and
    // must not answer wrongly; a refutation's proof passes the gate.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("equiv-room");
    // a path of 64: halves of 32 allow 16 each, and 33 are asked for
    let (n, cl) = zc(path(1, 64), 64, 33);
    let cnf = fx.path("m.cnf");
    write_cnf(&cnf, n, &cl);
    let base = ["--card=1", "--conflicts=2000", ON, CUT];
    let (mut survived, mut refuted, mut aside, mut with_proof) = (0, 0, 0, 0);
    for mb in 8..=64u64 {
        let bytes = mb << 20;
        let (plain, plain_out) = limited(&cnf, &base, bytes);
        if !(plain == 0 || plain == 20) || !(plain_out.contains("s UNKNOWN") || plain_out.contains("s UNSATISFIABLE")) {
            continue;
        }
        survived += 1;
        let mut opts: Vec<&str> = base.to_vec();
        opts.push(EQUIV);
        let (code, out) = limited(&cnf, &opts, bytes);
        assert!(code == 0 || code == 20, "{} MiB: the run died (exit code {}) {}", mb, code, pass_line(&out));
        assert!(!out.contains("s SATISFIABLE"), "{} MiB: a model of a formula without one", mb);
        match pass_status(&out).as_str() {
            "refuted" => refuted += 1,
            "no-room" => aside += 1,
            // (the plain run's own ending, where the stage itself had no room)
            other if other == pass_status(&plain_out) => aside += 1,
            other => panic!("{} MiB: {} ({})", mb, other, pass_line(&out)),
        }
        let proof = fx.path(&format!("m-{}.proof", mb));
        let (plain_code, _) = limited_proof(&cnf, Some(&proof), &base, bytes);
        if plain_code == 0 || plain_code == 20 {
            let (code, out) = limited_proof(&cnf, Some(&proof), &opts, bytes);
            assert!(code == 0 || code == 20, "{} MiB, with a proof file: the run died (exit code {}) {}", mb, code, pass_line(&out));
            if pass_status(&out) == "refuted" {
                with_proof += 1;
                if with_proof <= 2 {
                    assert_eq!(gate(&cnf, &proof), "ok", "{} MiB", mb);
                }
            }
        }
    }
    assert!(survived >= 10, "only {} limits left the plain solver alive", survived);
    assert!(refuted >= 3, "{} survived: {} refuted, {} stepped aside", survived, refuted, aside);
    assert!(with_proof >= 3, "refuted with a proof file at {} limits only", with_proof);
}

#[test]
fn an_exchange_that_loses_the_cut_is_undone() {
    // x1 next to every vertex of the path x2 - .. - x16. An independent set
    // has at most 8 vertices, so "exactly 10" has no model. As read, x1 is
    // counted through the counter's first state and its fifteen edges are
    // left out with the counter: the path of 15 is cut in the middle, its
    // halves allow 4 and 4, and with the free literal the sum is 9 < 10.
    // With x1 counted its edges are kept, and they cross every boundary: no
    // cut is taken. The exchange is then undone and the set as read gets its
    // cut, so the pass refutes the formula as it does without the option:
    // the same line but for the work, which is higher by the option's own
    // work exactly, and the same two proof files.
    let fx = Fixture::new("equiv-back");
    let mut graph = path(2, 15);
    graph.extend((2..=16i64).map(|v| vec![-1, -v]));
    let (n, cl) = zc(graph, 16, 10);
    let cnf = fx.path("star.cnf");
    write_cnf(&cnf, n, &cl);
    let off_proof = fx.path("off.proof");
    let (status, off) = run_proof(&cnf, &off_proof, &["--card=1", ON, CUT]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&off), "refuted", "{}", pass_line(&off));
    assert_eq!(pass_text(&off, "where").as_deref(), Some("cut"));
    assert_eq!(pass_field(&off, "free"), Some(1), "{}", pass_line(&off));
    assert_eq!(equiv_text(&off), None);
    let on_proof = fx.path("on.proof");
    let (status, on) = run_proof(&cnf, &on_proof, &["--card=1", ON, CUT, EQUIV]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&on), "refuted", "{}", pass_line(&on));
    assert_eq!(equiv_text(&on).as_deref(), Some("back"), "{}", pass_line(&on));
    assert_eq!((pass_field(&on, "equiv_free"), pass_field(&on, "equiv_swapped")), (Some(1), Some(1)), "{}", pass_line(&on));
    let own = pass_field(&on, "equiv_ticks").expect("the option's own work");
    assert!(own > 0);
    // the line without the option, the work higher by the option's own
    let cut_off = |line: &str| line.split(" equiv=").next().unwrap_or("").to_string();
    let with_ticks = |line: &str, t: u64| {
        line.split_whitespace().map(|kv| if kv.starts_with("ticks=") { format!("ticks={}", t) } else { kv.to_string() }).collect::<Vec<_>>().join(" ")
    };
    let ticks_off = pass_field(&off, "ticks").expect("the pass's work");
    assert_eq!(with_ticks(&cut_off(&pass_line(&on)), ticks_off), with_ticks(&pass_line(&off), ticks_off));
    assert_eq!(pass_field(&on, "ticks"), Some(ticks_off + own), "the work is higher by the option's own work");
    assert_eq!(gate(&cnf, &on_proof), "ok");
    assert_eq!(fs::read(&on_proof).expect("DRAT"), fs::read(&off_proof).expect("DRAT"), "the DRAT file");
    for suffix in [".pbp", ".derived.cnf"] {
        let name = |p: &Path| format!("{}{}", p.display(), suffix);
        assert_eq!(fs::read(name(&on_proof)).expect("a stage file"), fs::read(name(&off_proof)).expect("a stage file"), "{}", suffix);
    }
    // with "exactly 9" the set as read is left open by its cut (4 + 4 + 1),
    // and so it is with the option
    let (n, cl) = zc({
        let mut graph = path(2, 15);
        graph.extend((2..=16i64).map(|v| vec![-1, -v]));
        graph
    }, 16, 9);
    let cnf = fx.path("star9.cnf");
    write_cnf(&cnf, n, &cl);
    let off = run(&cnf, &["--card=1", ON, CUT], &[]);
    let on = run(&cnf, &["--card=1", ON, CUT, EQUIV], &[]);
    assert_eq!((pass_status(&off.stdout).as_str(), pass_status(&on.stdout).as_str()), ("open", "open"), "{}", pass_line(&on.stdout));
    assert_eq!(equiv_text(&on.stdout).as_deref(), Some("back"));
    assert_eq!((off.status.as_str(), on.status.as_str()), ("UNSATISFIABLE", "UNSATISFIABLE"));
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // a part without a model, three triangles that allow 3 of the 4 asked
    // for, and a path refuted across its cut: the room for the empty clause
    // (and with a proof file its kept line, or the counters' clauses after
    // a cut) is asked before it is handed over; under real limits a run
    // answers, the proof through the gate, or dies while no step runs
    // (tests/common/emptyroom.rs)
    let fx = Fixture::new("parts-room-empty");
    let dead = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2], vec![-1, -3]];
    let cases: Vec<(&str, (usize, Vec<Vec<i64>>), Vec<&str>, &str)> = vec![
        ("a part without a model", formula(&[dead, triangle(4), triangle(7)], 9, 2, false), vec![ON], "c structparts status=refuted where=part"),
        ("three triangles", formula(&[triangle(1), triangle(4), triangle(7)], 9, 4, false), vec![ON], "c structparts status=refuted "),
        ("a path across its cut", formula(&[path(1, 16)], 16, 9, false), vec!["--card=1", ON, CUT], "c structparts status=refuted where=cut"),
    ];
    for (k, (name, (n, cl), options, marker)) in cases.into_iter().enumerate() {
        let cnf = fx.path(&format!("case{}.cnf", k));
        write_cnf(&cnf, n, &cl);
        common::emptyroom::sweep(&fx, name, &cnf, &options, &[marker]);
    }
}
