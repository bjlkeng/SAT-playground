//! The cutting-planes pass (bead SAT-playground-d96.31.3, src/structplanes.rs,
//! `--structplanes`, off by default): the cutting-planes engine (src/cuts.rs)
//! run for a short while in a helper solver before the search, its whole run
//! written into the structure pass's VeriPB proof.
//!
//! What must hold: pigeons in too few holes are refuted by the pass with a
//! proof the gate accepts; on random formulas the answer is the answer
//! without the pass, every refutation passes the gate and every model is a
//! model; a formula the pass cannot refute within its limits is left to the
//! search, and the search is then the one without the pass, step for step,
//! with the work clock higher by the pass's own work; with nothing recovered
//! the pass does no work at all.

mod common;

use common::{php, random_3sat, run, solver_bin, Fixture, STOCK_PATH};
use std::fs;
use std::io::Write as _;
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

/// A run on the stock path with a proof file; the output with the model.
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

/// How the pass ended, from its line.
fn pass_status(stdout: &str) -> String {
    stdout
        .lines()
        .find_map(|l| l.strip_prefix("c structplanes status="))
        .map(|rest| rest.split_whitespace().next().unwrap_or("").to_string())
        .unwrap_or_default()
}

fn pass_field(stdout: &str, key: &str) -> Option<u64> {
    let line = stdout.lines().find(|l| l.starts_with("c structplanes status="))?;
    line.split_whitespace().find_map(|t| t.strip_prefix(&format!("{}=", key)).and_then(|v| v.parse().ok()))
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

/// Items and slots (the formulas of tests/cuts.rs): each item needs one or
/// two of a subset of the slots, a slot holds at most one item or at most
/// two, and a few random short clauses on top.
fn seating(seed: u64) -> (usize, Vec<Vec<i64>>) {
    let mut r = Lcg(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let p = 4 + r.below(6) as usize;
    let h = 3 + r.below(7) as usize;
    let x = |i: usize, j: usize| (i * h + j + 1) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for i in 0..p {
        let mut slots: Vec<usize> = (0..h).filter(|_| r.chance(85)).collect();
        if slots.is_empty() {
            slots.push(r.below(h as u64) as usize);
        }
        let lits: Vec<i64> = slots.iter().map(|&j| x(i, j)).collect();
        if lits.len() >= 3 && r.chance(40) {
            for skip in 0..lits.len() {
                cl.push(lits.iter().enumerate().filter(|(k, _)| *k != skip).map(|(_, &l)| l).collect());
            }
        } else {
            cl.push(lits);
        }
    }
    for j in 0..h {
        if r.chance(80) {
            for a in 0..p {
                for b in a + 1..p {
                    cl.push(vec![-x(a, j), -x(b, j)]);
                }
            }
        } else {
            for a in 0..p {
                for b in a + 1..p {
                    for c in b + 1..p {
                        cl.push(vec![-x(a, j), -x(b, j), -x(c, j)]);
                    }
                }
            }
        }
    }
    let n = p * h;
    for _ in 0..r.below(n as u64 / 2 + 1) {
        let k = 2 + r.below(2) as usize;
        let mut c: Vec<i64> = Vec::new();
        while c.len() < k.min(n) {
            let v = 1 + r.below(n as u64) as i64;
            if !c.iter().any(|l: &i64| l.abs() == v) {
                c.push(if r.chance(50) { v } else { -v });
            }
        }
        cl.push(c);
    }
    (n, cl)
}

#[test]
fn pigeons_are_refuted_with_a_proof_the_gate_accepts() {
    let fx = Fixture::new("planes-php");
    for n in [6usize, 9, 12] {
        let cnf = fx.path(&format!("php{}.cnf", n));
        php(n, &cnf);
        let proof = fx.path(&format!("php{}.proof", n));
        let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
        assert_eq!(status, "UNSATISFIABLE", "php {}", n);
        assert_eq!(pass_status(&out), "refuted", "php {}: {}", n, out.lines().find(|l| l.contains("structplanes")).unwrap_or(""));
        assert_eq!(pass_field(&out, "constraints"), Some(n as u64), "php {}: one constraint a hole", n);
        assert!(pass_field(&out, "conflicts").unwrap() <= 4 * n as u64, "php {}", n);
        assert_eq!(gate(&cnf, &proof), "ok", "php {}", n);
    }
}

#[test]
fn random_formulas_keep_their_answer_and_every_refutation_passes_the_gate() {
    let fx = Fixture::new("planes-seating");
    let (mut refuted, mut models, mut other) = (0, 0, 0);
    for seed in 1..=60u64 {
        let (n, cl) = seating(seed);
        let cnf = fx.path(&format!("s{}.cnf", seed));
        write_cnf(&cnf, n, &cl);
        let proof = fx.path(&format!("s{}.proof", seed));
        let (s0, _) = run_proof(&cnf, &fx.path(&format!("s{}.plain", seed)), &["--structplanes=0"]);
        let (s1, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
        assert_eq!(s0, s1, "seed {}: the answers differ", seed);
        match pass_status(&out).as_str() {
            "refuted" => refuted += 1,
            "model" => models += 1,
            _ => other += 1,
        }
        if s1 == "UNSATISFIABLE" {
            assert_eq!(gate(&cnf, &proof), "ok", "seed {}: the proof", seed);
        } else {
            assert_eq!(s1, "SATISFIABLE", "seed {}", seed);
            assert!(satisfies(&cl, &model_of(&out)), "seed {}: the model", seed);
        }
    }
    // the pass did the work in most of them
    assert!(refuted >= 15 && models >= 10, "{} refuted, {} models, {} left to the search", refuted, models, other);
}

/// Pupils and slots: each of `n` pupils needs `need` of `slots` slots, one
/// pupil a slot. "At least need of these" is written with a sequential
/// counter over auxiliary variables (s[i][j]: at least j of the first i
/// literals are true), the slots with pair clauses. With n * need > slots
/// there is no model, and neither the search nor the pass finds that in a
/// few thousand conflicts for 12 pupils, 2 and 23.
fn pupils(n: usize, need: usize, slots: usize) -> (usize, Vec<Vec<i64>>) {
    let x = |i: usize, j: usize| (i * slots + j + 1) as i64;
    let mut top = (n * slots) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for i in 0..n {
        let lits: Vec<i64> = (0..slots).map(|j| x(i, j)).collect();
        let mut s = vec![vec![0i64; need + 1]; slots + 1];
        for a in 1..=slots {
            for j in 1..=a.min(need) {
                top += 1;
                s[a][j] = top;
            }
        }
        for a in 1..=slots {
            for j in 1..=a.min(need) {
                let mut first = vec![-s[a][j]];
                if a - 1 >= j {
                    first.push(s[a - 1][j]);
                }
                let mut second = first.clone();
                first.push(lits[a - 1]);
                cl.push(first);
                if j >= 2 {
                    if a - 1 >= j - 1 {
                        second.push(s[a - 1][j - 1]);
                    }
                    cl.push(second);
                }
            }
        }
        cl.push(vec![s[slots][need]]);
    }
    for j in 0..slots {
        for a in 0..n {
            for b in a + 1..n {
                cl.push(vec![-x(a, j), -x(b, j)]);
            }
        }
    }
    (top as usize, cl)
}

#[test]
fn left_open_the_search_is_the_one_without_the_pass() {
    let fx = Fixture::new("planes-open");
    let (n, cl) = pupils(12, 2, 23);
    let cnf = fx.path("pupils.cnf");
    write_cnf(&cnf, n, &cl);
    // both runs stop at 3,000 conflicts of the search; the readers run in both
    let plain = run(&cnf, &["--card=1", "--conflicts=3000"], &[]);
    let with = run(&cnf, &["--card=1", "--conflicts=3000", "--structplanes=1", "--structplanesconflicts=200"], &[]);
    assert_eq!(pass_status(&with.stdout), "open", "{}", with.stdout.lines().find(|l| l.contains("structplanes status")).unwrap_or(""));
    assert!(pass_field(&with.stdout, "learned").unwrap() > 0, "the helper learned nothing");
    assert_eq!(plain.status, with.status);
    assert_eq!(plain.stats, with.stats, "the -s counters differ");
    assert_eq!(plain.workclock["search_ticks"], with.workclock["search_ticks"]);
    assert_eq!(plain.workclock["conflicts"], with.workclock["conflicts"]);
    // the clock is higher by the pass's own work, and by nothing else
    let spent = pass_field(&with.stdout, "ticks").unwrap();
    assert!(spent > 0);
    assert_eq!(with.workclock["work"], plain.workclock["work"] + spent, "the work clock");
    // a work limit of nothing: the helper is not started
    let none = run(&cnf, &["--card=1", "--conflicts=3000", "--structplanes=1", "--structplanesticks=0"], &[]);
    assert_eq!(pass_status(&none.stdout), "stopped");
    assert_eq!(plain.stats, none.stats);
}

#[test]
fn a_tautology_in_the_input_is_no_empty_clause() {
    // The structure pass keeps a tautological input clause as an empty slot.
    // Loaded into the helper as it stands it was the empty clause, and the
    // pass "refuted" a formula with a model (found on gm24sparrc of the 2025
    // track, where VeriPB rejected the proof).
    let fx = Fixture::new("planes-taut");
    // eight pigeons in eight holes: a model exists
    let (pigeons, holes) = (8usize, 8usize);
    let x = |p: usize, h: usize| (p * holes + h + 1) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    cl.push(vec![x(0, 0), -x(0, 0), x(1, 1)]);
    for p in 0..pigeons {
        cl.push((0..holes).map(|h| x(p, h)).collect());
    }
    cl.push(vec![-x(2, 3), x(4, 4), x(2, 3)]);
    for h in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                cl.push(vec![-x(a, h), -x(b, h)]);
            }
        }
    }
    let cnf = fx.path("php88taut.cnf");
    write_cnf(&cnf, pigeons * holes, &cl);
    let proof = fx.path("php88taut.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
    assert_eq!(status, "SATISFIABLE", "{}", out.lines().find(|l| l.contains("structplanes status")).unwrap_or(""));
    assert_ne!(pass_status(&out), "refuted");
    let real: Vec<Vec<i64>> = cl.iter().filter(|c| !c.iter().any(|l| c.contains(&-l))).cloned().collect();
    assert!(satisfies(&real, &model_of(&out)));
    // and with a pigeon too many the refutation still passes the gate
    let mut cl2 = cl.clone();
    cl2.push((0..holes).map(|h| (pigeons * holes + h + 1) as i64).collect());
    for h in 0..holes {
        for a in 0..pigeons {
            cl2.push(vec![-x(a, h), -((pigeons * holes + h + 1) as i64)]);
        }
    }
    let cnf2 = fx.path("php98taut.cnf");
    write_cnf(&cnf2, (pigeons + 1) * holes, &cl2);
    let proof2 = fx.path("php98taut.proof");
    let (status2, out2) = run_proof(&cnf2, &proof2, &["--structplanes=1"]);
    assert_eq!(status2, "UNSATISFIABLE");
    assert_eq!(pass_status(&out2), "refuted");
    assert_eq!(gate(&cnf2, &proof2), "ok");
}

#[test]
fn nothing_recovered_no_work() {
    let fx = Fixture::new("planes-none");
    let cnf = fx.path("r.cnf");
    random_3sat(200, 4.26, 7, &cnf);
    // beside the count engine's readers, which the shipped defaults run anyway
    let plain = run(&cnf, &["--card=1"], &[]);
    let with = run(&cnf, &["--card=1", "--structplanes=1"], &[]);
    assert_eq!(pass_status(&with.stdout), "none");
    common::assert_same_trajectory(&plain, &with, "random 3-SAT with the pass on");
}

#[test]
fn without_a_proof_file_the_pass_answers_too() {
    let fx = Fixture::new("planes-noproof");
    let cnf = fx.path("php8.cnf");
    php(8, &cnf);
    let with = run(&cnf, &["--structplanes=1"], &[]);
    assert_eq!(with.status, "UNSATISFIABLE");
    assert_eq!(pass_status(&with.stdout), "refuted");
    assert_eq!(with.stats.get("conflicts").copied().unwrap_or(0), 0, "the search did not run");
}

#[test]
fn the_proof_is_work_of_the_pass_and_stays_inside_its_limit() {
    // Nine pigeons in eight holes: the helper needs about 4,000 ticks and
    // the proof about 900 more. Whatever the limit, the pass's work stays
    // inside it: it refutes with a proof the gate accepts, or it leaves the
    // formula to the search (review round 1: the proof was written past the
    // limit).
    let fx = Fixture::new("planes-limit");
    let cnf = fx.path("php9.cnf");
    php(8, &cnf);
    let (mut refuted, mut left) = (0, 0);
    for limit in [1u64, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 64, 256] {
        let proof = fx.path(&format!("php9-{}.proof", limit));
        let option = format!("--structplanesticks={}", limit);
        let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1", &option]);
        assert_eq!(status, "UNSATISFIABLE", "limit {}K", limit);
        let st = pass_status(&out);
        if let Some(ticks) = pass_field(&out, "ticks") {
            // (a tenth over, as for the other passes with a helper solver: the
            // helper looks at its limit between two propagations, not inside one)
            assert!(ticks <= limit * 1000 + limit * 100, "limit {}K: the pass did {} ticks ({})", limit, ticks, st);
        }
        if st == "refuted" {
            refuted += 1;
        } else {
            assert!(st == "open" || st == "stopped" || st == "no-budget-for-proof" || st == "proof-failed", "limit {}K: {}", limit, st);
            left += 1;
        }
        assert_eq!(gate(&cnf, &proof), "ok", "limit {}K ({})", limit, st);
    }
    assert!(refuted >= 3 && left >= 3, "{} refuted, {} left to the search", refuted, left);
}

#[test]
fn the_recovered_constraints_proofs_are_inside_the_limit_too() {
    // 200 pigeons in three holes, every hole's at-most-one written as pairs:
    // a column of 200 literals is one `pol` line and 40,000 units of work.
    // Review round 5: those proofs were measured in lines against a limit in
    // ticks, and with a limit of 290K the pass did 326,427. Whatever the
    // limit, the pass now stays inside it (a tenth over, as above), and the
    // run's proof passes the gate.
    let fx = Fixture::new("planes-recovered-limit");
    let cnf = fx.path("php200in3.cnf");
    let (pigeons, holes) = (200usize, 3usize);
    let var = |p: usize, h: usize| (p * holes + h + 1) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons).map(|p| (0..holes).map(|h| var(p, h)).collect()).collect();
    for h in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                clauses.push(vec![-var(a, h), -var(b, h)]);
            }
        }
    }
    write_cnf(&cnf, pigeons * holes, &clauses);
    let (mut refuted, mut left) = (0, 0);
    for limit in [100u64, 200, 290, 330, 400, 600, 1200, 30000] {
        let proof = fx.path(&format!("php200-{}.proof", limit));
        let option = format!("--structplanesticks={}", limit);
        let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1", &option]);
        assert_eq!(status, "UNSATISFIABLE", "limit {}K", limit);
        let st = pass_status(&out);
        assert!(!st.is_empty(), "limit {}K: no line of the pass", limit);
        // (a pass that stops before it loads the helper has done no work and
        // prints no `ticks`)
        let ticks = pass_field(&out, "ticks").unwrap_or(0);
        assert!(ticks <= limit * 1000 + limit * 100, "limit {}K: the pass did {} ticks ({})", limit, ticks, st);
        if st == "refuted" {
            refuted += 1;
        } else {
            assert!(st == "open" || st == "stopped" || st == "no-budget-for-proof", "limit {}K: {}", limit, st);
            left += 1;
        }
        assert_eq!(gate(&cnf, &proof), "ok", "limit {}K ({})", limit, st);
    }
    assert!(refuted >= 1 && left >= 2, "{} refuted, {} left to the search", refuted, left);
}

/// `php18-mixed-15percent-blocked` of the 2023 track (526 variables, 5,477
/// clauses): pigeons with several at-most-one encodings mixed and some
/// placements blocked. The default and every solver of that competition
/// leave it unsolved; the pass refutes it in about 1,800 conflicts.
fn php18() -> (usize, Vec<Vec<i64>>) {
    let text = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/php18_mixed_15percent_blocked.cnf")).expect("the fixture");
    let mut vars = 0usize;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for line in text.lines() {
        if line.starts_with('c') || line.trim().is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("p cnf ") {
            vars = rest.split_whitespace().next().unwrap().parse().unwrap();
            continue;
        }
        let lits: Vec<i64> = line.split_whitespace().map(|t| t.parse().unwrap()).collect();
        assert_eq!(lits.last(), Some(&0), "one clause a line");
        clauses.push(lits[..lits.len() - 1].to_vec());
    }
    (vars, clauses)
}

#[test]
fn a_target_formula_is_refuted_with_a_proof_the_gate_accepts() {
    let fx = Fixture::new("planes-php18");
    let (vars, clauses) = php18();
    let cnf = fx.path("php18.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("php18.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted");
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn after_a_renumbering_a_fixed_literal_of_a_constraint_keeps_its_name() {
    // Review round 6. The same formula with 263 unit clauses on fresh
    // variables in front. The helper then renumbers its variables at its
    // first clause-database reduction (enough of them are fixed), and every
    // variable fixed at the root becomes one internal variable. A constraint
    // with a literal fixed at the root was then logged with that one
    // variable's name, the proof weakened the wrong variable, and VeriPB
    // rejected the line that pins the learned constraint.
    let fx = Fixture::new("planes-renumber");
    let (vars, mut clauses) = php18();
    let fresh: Vec<Vec<i64>> = (1..=263).map(|i| vec![if i % 2 == 1 { (vars + i) as i64 } else { -((vars + i) as i64) }]).collect();
    let mut all = fresh;
    all.append(&mut clauses);
    let cnf = fx.path("php18-units.cnf");
    write_cnf(&cnf, vars + 263, &all);
    let proof = fx.path("php18-units.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted");
    assert_eq!(gate(&cnf, &proof), "ok");
}

#[test]
fn the_check_of_a_model_is_inside_the_limit_too() {
    // Review round 6. 500 separate groups of four variables, each with its
    // four clauses of three positive literals ("at least 2 of these 4"). The
    // helper finds a model at once; reading it out and checking it against
    // every clause is 8,000 units of work, and with a limit of 20,000 the
    // pass did 22,000. Now the check is set aside before the helper is
    // loaded: the pass answers within its limit or does not start.
    let fx = Fixture::new("planes-model-limit");
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for g in 0..500i64 {
        let v = |k: i64| 4 * g + k + 1;
        for skip in 0..4 {
            clauses.push((0..4).filter(|&k| k != skip).map(v).collect());
        }
    }
    let cnf = fx.path("groups.cnf");
    write_cnf(&cnf, 2000, &clauses);
    let (mut models, mut left) = (0, 0);
    for limit in [5u64, 10, 15, 20, 21, 22, 23, 25, 30, 60, 30000] {
        let proof = fx.path(&format!("groups-{}.proof", limit));
        let option = format!("--structplanesticks={}", limit);
        let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1", &option]);
        assert_eq!(status, "SATISFIABLE", "limit {}K", limit);
        assert!(satisfies(&clauses, &model_of(&out)), "limit {}K: the model", limit);
        let st = pass_status(&out);
        assert!(!st.is_empty(), "limit {}K: no line of the pass", limit);
        let ticks = pass_field(&out, "ticks").unwrap_or(0);
        assert!(ticks <= limit * 1000, "limit {}K: the pass did {} ticks ({})", limit, ticks, st);
        if st == "model" {
            models += 1;
        } else {
            assert!(st == "stopped" || st == "open" || st == "no-budget-for-model", "limit {}K: {}", limit, st);
            left += 1;
        }
    }
    assert!(models >= 2 && left >= 2, "{} models, {} left to the search", models, left);
}

#[test]
fn a_constraint_contradicted_at_the_root_with_levels_open_is_a_refutation() {
    // Review round 9: a formula of the fuzzer (seed 83679, case 549). In
    // the helper a constraint is contradicted by root assignments alone
    // while decision levels are still open. The engine reported the
    // conflict without going back to the root, and the solver's analysis,
    // which expects an inconsistent solver at level zero, failed its
    // assertion in a debug build (the release build answered, with a proof
    // the gate accepts). Run the tests without `--release` to have the
    // assertion compiled in.
    let fx = Fixture::new("planes-root-conflict");
    let cnf = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/planes_root_conflict.cnf");
    let proof = fx.path("root.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&out), "refuted");
    assert_eq!(gate(&cnf, &proof), "ok");
    let (status, _) = run_proof(&cnf, &proof, &["--structplanes=0"]);
    assert_eq!(status, "UNSATISFIABLE");
}

/// The relativized pigeonhole formula of the competitions (`rphp_p8_r250`
/// of the 2023 track is `rphp(8, 250)`, clause for clause): `p` pigeons
/// fly to `r` resting places, at most one a place, and the occupied places
/// map one-to-one into `p - 1` holes.
fn rphp(p: usize, r: usize) -> (usize, Vec<Vec<i64>>) {
    let h = p - 1;
    let pv = |u: usize, v: usize| (u * r + v + 1) as i64;
    let qv = |v: usize, w: usize| (p * r + v * h + w + 1) as i64;
    let rv = |v: usize| (p * r + r * h + v + 1) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for u in 0..p {
        for v in 0..r {
            cl.push(vec![-pv(u, v), rv(v)]);
        }
    }
    for v in 0..r {
        for a in 0..p {
            for b in a + 1..p {
                cl.push(vec![-pv(a, v), -pv(b, v)]);
            }
        }
    }
    for a in 0..r {
        for b in a + 1..r {
            for w in 0..h {
                cl.push(vec![-rv(a), -rv(b), -qv(a, w), -qv(b, w)]);
            }
        }
    }
    for v in 0..r {
        let mut c = vec![-rv(v)];
        c.extend((0..h).map(|w| qv(v, w)));
        cl.push(c);
    }
    for u in 0..p {
        cl.push((0..r).map(|v| pv(u, v)).collect());
    }
    (rv(r - 1) as usize, cl)
}

#[test]
fn one_analysis_of_the_engine_cannot_carry_the_pass_past_its_limit() {
    // Found in the census of the pass (2026-12-09): on 40 large formulas of
    // the three tracks the pass did more than its limit of 30M ticks, up
    // to 125M. The helper's search looks at its work limit between
    // conflicts; one analysis of the engine sums a reason and saturates
    // the whole sum at every step, which on a large formula costs
    // hundreds of thousands of units, and after conflicts in a row the
    // helper was far past its limit. On this formula the pass did 92.8M.
    // An analysis now has what is left of the limit and no more.
    let fx = Fixture::new("planes-analysis-limit");
    let (vars, clauses) = rphp(8, 250);
    assert_eq!((vars, clauses.len()), (4000, 227_133), "the competition's rphp_p8_r250");
    let cnf = fx.path("rphp.cnf");
    write_cnf(&cnf, vars, &clauses);
    let proof = fx.path("rphp.proof");
    let (status, out) = run_proof(&cnf, &proof, &["--structplanes=1", "--conflicts=0"]);
    assert_eq!(status, "UNKNOWN");
    assert_eq!(pass_status(&out), "open");
    let ticks = pass_field(&out, "ticks").expect("the pass's work");
    // (a tenth over, as above: the helper looks at its limit between two
    // propagations)
    assert!(ticks <= 33_000_000, "the pass did {} ticks under a limit of 30M", ticks);
    assert!(ticks >= 10_000_000, "the helper ran: {} ticks", ticks);
}

/// A run of the binary with its own defaults and the options given (no
/// stock list), with a proof file; the answer and the output.
fn shipped(cnf: &Path, proof: &Path, options: &[&str]) -> (String, String) {
    for suffix in ["", ".pbp", ".derived.cnf"] {
        let _ = fs::remove_file(format!("{}{}", proof.display(), suffix));
    }
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s").args(options).arg(cnf).arg(proof);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

#[test]
fn the_pass_is_on_by_default() {
    // (since 2026-12-11, the owner's call after the run of the three tracks
    // on the clock; bead SAT-playground-d96.31.15)  With the binary's
    // defaults the pass runs: the target formula of 2023, which the search
    // does not refute, is refuted by it, with the answer, the pass's line,
    // the work and the proof files of a run that is given --structplanes=1,
    // and the gate accepts the proof. With --structplanes=0 there is no line
    // of the pass. Every run is given --structexcl=0: that step is on by
    // default since 2026-12-23, comes before this pass and refutes the
    // formula first.
    let fx = Fixture::new("planes-default");
    let told = |out: &str| -> Vec<String> {
        out.lines().filter(|l| l.starts_with("s ") || l.starts_with("c structplanes ") || l.starts_with("c workclock ")).map(str::to_string).collect()
    };
    let (vars, clauses) = php18();
    let cnf = fx.path("php18.cnf");
    write_cnf(&cnf, vars, &clauses);
    let (plain, given) = (fx.path("php18.plain.proof"), fx.path("php18.given.proof"));
    let (status, a) = shipped(&cnf, &plain, &["--structexcl=0"]);
    let (_, b) = shipped(&cnf, &given, &["--structexcl=0", "--structplanes=1"]);
    assert_eq!(status, "UNSATISFIABLE");
    assert_eq!(pass_status(&a), "refuted", "the option not given: {:?}", told(&a));
    assert_eq!(told(&a), told(&b), "the option not given against the option given");
    for tail in ["", ".pbp", ".derived.cnf"] {
        let file = |p: &Path| fs::read(format!("{}{}", p.display(), tail)).ok();
        assert!(!tail.is_empty() || file(&plain).is_some(), "no proof file");
        assert_eq!(file(&plain), file(&given), "proof file {:?}", tail);
    }
    assert_eq!(gate(&cnf, &plain), "ok");
    // (the formula is not refuted without the pass, so the run with the
    // pass off ends at a conflict limit of zero, right after the stage)
    let off = fx.path("php18.off.proof");
    let (status, c) = shipped(&cnf, &off, &["--structexcl=0", "--structplanes=0", "--conflicts=0"]);
    assert_eq!(status, "UNKNOWN");
    assert!(!c.contains("c structplanes "), "a line of the pass with --structplanes=0");
}

// ---------------------------------------------------------------------------
// the room for the empty clause of a refutation (bead SAT-playground-8e2)
// ---------------------------------------------------------------------------

#[test]
fn the_empty_clause_of_a_refutation_costs_no_run_its_life() {
    // the room for the empty clause and its kept line is asked before the
    // proof's first line: under real limits a run answers, the proof
    // through the gate, or dies while no step runs (tests/common/emptyroom.rs)
    let fx = Fixture::new("structplanes_room");
    let cnf = fx.path("php7.cnf");
    php(7, &cnf);
    common::emptyroom::sweep(&fx, "cutting planes", &cnf, &["--structplanes=1"], &["c structplanes status=refuted"]);
}
