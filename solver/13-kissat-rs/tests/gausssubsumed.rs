//! Parity constraints with a subsumed clause (bead SAT-playground-d96.31.9,
//! src/structparity.rs `subsumed`, option `--gausssubsumed`, on by
//! default since 2026-12-14).
//!
//! `x xor y xor z = 0` is four clauses. When one of them, `(x y -z)`, is not
//! in the formula and `(x y)` is, the formula still implies the constraint:
//! every model of `(x y)` satisfies `(x y -z)`. The parity engine's reading
//! wants all four clauses and reads nothing; with the option it takes the
//! constraint when a shorter clause of the formula stands for every missing
//! one.
//!
//! What must hold: the constraints are read and the engine uses them; a
//! model satisfies every clause of the input; a refutation that rests on a
//! constraint read this way goes through the proof gate (VeriPB, then
//! drat-trim), at the build of the matrix and in the search; with the
//! option off nothing of it runs; where it reads nothing new the search is
//! the one without it, the work clock higher by its own work exactly; it
//! never takes a constraint away, whatever the work limit; and under an
//! address-space limit the run never dies of it.

mod common;

use common::{run, Fixture};
use std::os::unix::process::CommandExt;
use std::path::Path;

/// A private LCG so a formula depends on its seed alone.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// The clauses of x1 xor ... xor xk = parity (every pattern of the wrong
/// parity forbidden).
fn xor_clauses(vars: &[i64], parity: u32) -> Vec<Vec<i64>> {
    let k = vars.len();
    let mut out = Vec::new();
    for pattern in 0..(1u32 << k) {
        if pattern.count_ones() % 2 != parity {
            out.push((0..k).map(|i| if pattern >> i & 1 == 1 { -vars[i] } else { vars[i] }).collect());
        }
    }
    out
}

/// The same constraint with clause number `which` taken out and a clause
/// with one literal fewer in its place: a literal that is false under
/// `planted` is dropped when there is one, so that a planted model stays a
/// model. The shorter clause subsumes the one taken out.
fn weakened(vars: &[i64], parity: u32, which: usize, planted: Option<&[bool]>) -> Vec<Vec<i64>> {
    let mut cl = xor_clauses(vars, parity);
    let c = cl.remove(which % cl.len());
    let truth = |l: i64| planted.map_or(false, |p| p[l.unsigned_abs() as usize - 1] == (l > 0));
    let drop = c.iter().position(|&l| !truth(l)).unwrap_or(0);
    let d: Vec<i64> = c.iter().enumerate().filter(|&(i, _)| i != drop).map(|(_, &l)| l).collect();
    cl.push(d);
    cl
}

fn write(path: &Path, vars: usize, clauses: &[Vec<i64>]) {
    let mut text = format!("p cnf {} {}\n", vars, clauses.len());
    for c in clauses {
        for l in c {
            text.push_str(&format!("{} ", l));
        }
        text.push_str("0\n");
    }
    std::fs::write(path, text).unwrap();
}

fn satisfied(clauses: &[Vec<i64>], stdout: &str) -> bool {
    let mut set = std::collections::HashSet::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                set.insert(tok.parse::<i64>().unwrap());
            }
        }
    }
    clauses.iter().all(|c| c.iter().any(|l| set.contains(l)))
}

/// A run on the stock path with the options given, witness printed.
fn solve(cnf: &Path, options: &[&str]) -> (String, String) {
    let mut cmd = std::process::Command::new(common::solver_bin());
    cmd.arg("-s").args(common::STOCK_PATH).args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

/// The fields of the line "c gausssubsumed status=...": the status, and a
/// number by its key.
fn line(stdout: &str) -> Option<(String, std::collections::HashMap<String, u64>)> {
    let l = stdout.lines().find_map(|l| l.strip_prefix("c gausssubsumed status="))?;
    let mut it = l.split_whitespace();
    let status = it.next()?.to_string();
    Some((status, it.filter_map(|t| t.split_once('=')).filter_map(|(k, v)| Some((k.to_string(), v.parse().ok()?))).collect()))
}

/// The number of constraints the engine was given ("parity engine: N XOR
/// constraints in the input"), 0 when it did not start.
fn engine_xors(stdout: &str) -> u64 {
    stdout
        .lines()
        .find_map(|l| l.strip_prefix("c parity engine: "))
        .and_then(|l| l.split_whitespace().next())
        .and_then(|n| n.parse().ok())
        .unwrap_or(0)
}

fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = std::process::Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn run_with_proof_options(cnf: &Path, proof: &Path, options: &[&str]) -> String {
    let mut cmd = std::process::Command::new(common::solver_bin());
    cmd.arg("-n").args(common::STOCK_PATH).args(options).arg(cnf).arg(proof);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const ON: [&str; 3] = ["--gauss=1", "--gausseffort=0", "--gausssubsumed=1"];
const OFF: [&str; 2] = ["--gauss=1", "--gausseffort=0"];

#[test]
fn the_toy_of_the_survey() {
    // x1 xor x2 xor x3 = 0 with (x1 x2 -x3) taken out and (x1 x2) there,
    // and x2 xor x3 xor x4 = 1 whole (the engine starts with two
    // constraints or more)
    let fx = Fixture::new("sub-toy");
    let mut cl: Vec<Vec<i64>> = vec![vec![-1, -2, -3], vec![-1, 2, 3], vec![1, -2, 3], vec![1, 2]];
    cl.extend(xor_clauses(&[2, 3, 4], 1));
    let cnf = fx.path("toy.cnf");
    write(&cnf, 4, &cl);
    // without the option: one constraint, the engine does not start, and
    // there is no line of the option
    let (status, out) = solve(&cnf, &OFF);
    assert_eq!(status, "SATISFIABLE");
    assert!(line(&out).is_none());
    assert_eq!(engine_xors(&out), 0);
    // with it: the group {x1, x2, x3} has three of four clauses, the fourth
    // is subsumed by (x1 x2), and the engine has two constraints
    let (status, out) = solve(&cnf, &ON);
    assert_eq!(status, "SATISFIABLE");
    let (st, f) = line(&out).expect("the option's line");
    assert_eq!((st.as_str(), f["candidates"], f["constraints"], f["clauses"]), ("read", 1, 1, 1));
    assert_eq!(engine_xors(&out), 2);
    assert!(satisfied(&cl, &out));
}

/// `m` constraints over `n` variables with a planted model, of three, four
/// and five variables, no two over the same variable set; every third one
/// weakened. Returns the clauses and how many are weakened.
fn planted_system(n: usize, m: usize, rng: &mut Rng) -> (Vec<Vec<i64>>, u64) {
    let planted: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
    let mut seen: std::collections::HashSet<Vec<i64>> = std::collections::HashSet::new();
    let mut clauses = Vec::new();
    let mut weak = 0;
    let mut i = 0;
    while i < m {
        let k = 3 + i % 3;
        let mut vars: Vec<i64> = Vec::new();
        while vars.len() < k {
            let v = rng.below(n as u64) as i64 + 1;
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
        let mut key = vars.clone();
        key.sort_unstable();
        if !seen.insert(key) {
            continue;
        }
        let parity = vars.iter().filter(|&&v| planted[v as usize - 1]).count() as u32 % 2;
        if i % 3 == 0 {
            clauses.extend(weakened(&vars, parity, rng.below(16) as usize, Some(&planted)));
            weak += 1;
        } else {
            clauses.extend(xor_clauses(&vars, parity));
        }
        i += 1;
    }
    (clauses, weak)
}

#[test]
fn a_planted_system_is_read_whole_and_its_model_holds() {
    let fx = Fixture::new("sub-planted");
    for seed in [20261212u64, 7, 99] {
        let mut rng = Rng(seed);
        let (clauses, weak) = planted_system(60, 54, &mut rng);
        let cnf = fx.path(&format!("planted{}.cnf", seed));
        write(&cnf, 60, &clauses);
        let (status, out) = solve(&cnf, &OFF);
        assert_eq!(status, "SATISFIABLE", "seed {}", seed);
        assert_eq!(engine_xors(&out), 54 - weak, "seed {}: without the option", seed);
        assert!(satisfied(&clauses, &out));
        let (status, out) = solve(&cnf, &ON);
        assert_eq!(status, "SATISFIABLE", "seed {}", seed);
        let (st, f) = line(&out).expect("the option's line");
        assert_eq!((st.as_str(), f["constraints"], f["clauses"]), ("read", weak, weak), "seed {}", seed);
        assert_eq!(engine_xors(&out), 54, "seed {}: with the option", seed);
        assert!(satisfied(&clauses, &out), "seed {}: the model", seed);
    }
}

/// A Tseitin formula on a random cubic graph of `n` vertices with an odd
/// charge (unsatisfiable), plus clauses on the edge variables so the system
/// is not closed; every `step`th vertex's constraint is weakened (0: none).
fn tseitin_mixed(n: usize, step: usize, rng: &mut Rng) -> (usize, Vec<Vec<i64>>, u64) {
    let mut stubs: Vec<usize> = (0..n).flat_map(|v| [v, v, v]).collect();
    for i in (1..stubs.len()).rev() {
        let j = rng.below(i as u64 + 1) as usize;
        stubs.swap(i, j);
    }
    let mut edges_of: Vec<Vec<i64>> = vec![Vec::new(); n];
    for (k, pair) in stubs.chunks(2).enumerate() {
        edges_of[pair[0]].push(k as i64 + 1);
        edges_of[pair[1]].push(k as i64 + 1);
    }
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    let mut weak = 0;
    let mut sets: std::collections::HashSet<Vec<i64>> = std::collections::HashSet::new();
    for v in 0..n {
        let mut vars: Vec<i64> = edges_of[v].iter().copied().filter(|e| edges_of[v].iter().filter(|f| f == &e).count() % 2 == 1).collect();
        vars.sort_unstable();
        vars.dedup();
        if vars.is_empty() {
            assert_ne!(v, 0, "the charged vertex has only loops");
            continue;
        }
        let parity = if v == 0 { 1 } else { 0 };
        // (two vertices over one variable set would be one group of clauses)
        if step > 0 && v % step == 1 && vars.len() == 3 && sets.insert(vars.clone()) {
            clauses.extend(weakened(&vars, parity, v, None));
            weak += 1;
        } else {
            sets.insert(vars.clone());
            clauses.extend(xor_clauses(&vars, parity));
        }
    }
    let m = 3 * n / 2;
    for _ in 0..40 {
        let a = rng.below(m as u64) as i64 + 1;
        let b = rng.below(m as u64) as i64 + 1;
        let c = rng.below(m as u64) as i64 + 1;
        clauses.push(vec![a, -b, c]);
    }
    (m, clauses, weak)
}

#[test]
fn a_refutation_at_the_build_that_needs_the_new_constraints_passes_the_gate() {
    // The vertices' constraints of a Tseitin formula add up to 1 = 0. With
    // every fourth one weakened the reading without the option has a
    // consistent system (any vertex taken out leaves one) and the engine
    // cannot refute at the build; with the option the system is whole
    // again, and the proof of its sum goes through VeriPB and drat-trim.
    let fx = Fixture::new("sub-gate-build");
    for seed in [20261016u64 + 1, 5, 31] {
        let mut rng = Rng(seed);
        let (m, clauses, weak) = tseitin_mixed(40, 4, &mut rng);
        assert!(weak >= 5, "seed {}: {} weakened", seed, weak);
        let cnf = fx.path(&format!("tseitin{}.cnf", seed));
        let proof = fx.path(&format!("proof{}.out", seed));
        write(&cnf, m, &clauses);
        let out = run_with_proof_options(&cnf, &proof, &ON);
        assert!(out.lines().any(|l| l == "s UNSATISFIABLE"), "seed {}:\n{}", seed, out);
        let (st, f) = line(&out).expect("the option's line");
        assert_eq!((st.as_str(), f["constraints"]), ("read", weak), "seed {}", seed);
        assert!(out.contains("XOR system is inconsistent") || out.contains("refutes the formula at level zero"), "seed {}:\n{}", seed, out);
        assert_eq!(gate(&cnf, &proof), "ok", "seed {}", seed);
        // without the option the build refutes nothing
        let (_, off) = solve(&cnf, &["--gauss=1", "--gausseffort=0", "--conflicts=0"]);
        assert!(!off.contains("XOR system is inconsistent") && !off.contains("refutes the formula at level zero"), "seed {}:\n{}", seed, off);
    }
}

/// A parity-learning formula (tests/gauss.rs): n unknown bits, m samples
/// each the parity of a random subset through a chain of helper variables
/// with an error bit, at most one error, `wrong` samples wrong; every
/// `step`th constraint of three variables is weakened (0: none).
fn parity_learning(n: usize, m: usize, wrong: usize, step: usize, rng: &mut Rng) -> (usize, Vec<Vec<i64>>, u64, Vec<bool>) {
    let x: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
    let mut bad: Vec<usize> = Vec::new();
    while bad.len() < wrong {
        let j = rng.below(m as u64) as usize;
        if !bad.contains(&j) {
            bad.push(j);
        }
    }
    let mut next = n as i64;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    let mut errors: Vec<i64> = Vec::new();
    let (mut count, mut weak) = (0usize, 0u64);
    // the planted model: the bits, each chain's partial parities, the errors
    let mut planted: Vec<bool> = x.clone();
    for j in 0..m {
        let mut sub: Vec<i64> = (1..=n as i64).filter(|_| rng.below(2) == 1).collect();
        if sub.len() < 2 {
            sub = vec![1, 2];
        }
        next += 1;
        let e = next;
        errors.push(e);
        planted.push(bad.contains(&j));
        let mut b = sub.iter().filter(|&&v| x[v as usize - 1]).count() as u32 % 2;
        if bad.contains(&j) {
            b ^= 1;
        }
        let mut add = |vars: [i64; 3], clauses: &mut Vec<Vec<i64>>, planted: &[bool]| {
            count += 1;
            if step > 0 && count % step == 0 {
                weak += 1;
                // (the shorter clause holds under the generator's own
                // assignment, which breaks nothing but "at most one error":
                // the formula stays as hard as it was)
                clauses.extend(weakened(&vars, 0, count, Some(planted)));
            } else {
                clauses.extend(xor_clauses(&vars, 0));
            }
        };
        next += 1;
        let mut t = next;
        let mut acc = x[sub[0] as usize - 1] ^ x[sub[1] as usize - 1];
        planted.push(acc);
        add([sub[0], sub[1], t], &mut clauses, &planted);
        for &v in &sub[2..] {
            next += 1;
            acc ^= x[v as usize - 1];
            planted.push(acc);
            add([t, v, next], &mut clauses, &planted);
            t = next;
        }
        clauses.extend(xor_clauses(&[t, e], b));
    }
    for i in 0..m {
        for j in i + 1..m {
            clauses.push(vec![-errors[i], -errors[j]]);
        }
    }
    (next as usize, clauses, weak, planted)
}

#[test]
fn a_refutation_in_the_search_with_the_new_constraints_passes_the_gate() {
    // Two samples wrong with at most one error allowed: unsatisfiable. With
    // every fifth chain constraint weakened the shorter clauses let
    // preprocessing refute the formula; with fewer of them weakened the
    // refutation is found in the search, with the engine's reasons and
    // conflicts in it, and the engine holds constraints the option read.
    // Every proof goes through the gate.
    let fx = Fixture::new("sub-gate-search");
    let mut in_search = 0;
    for step in [5usize, 25, 60, 120] {
        let cnf = fx.path(&format!("par-unsat-{}.cnf", step));
        let proof = fx.path(&format!("proof-{}.out", step));
        let mut rng = Rng(20261016);
        let (vars, clauses, weak, _) = parity_learning(24, 40, 2, step, &mut rng);
        assert!(weak >= 2, "step {}: {} weakened", step, weak);
        write(&cnf, vars, &clauses);
        let out = run_with_proof_options(&cnf, &proof, &ON);
        assert!(out.lines().any(|l| l == "s UNSATISFIABLE"), "step {}:\n{}", step, out);
        let (st, f) = line(&out).expect("the option's line");
        assert_eq!((st.as_str(), f["constraints"]), ("read", weak), "step {}", step);
        assert!(out.contains("continued by the parity engine"), "step {}:\n{}", step, out);
        assert_eq!(gate(&cnf, &proof), "ok", "step {}", step);
        let conflicts: u64 = out.lines().find(|l| l.starts_with("c conflicts:")).map(|l| l.split_whitespace().nth(2).unwrap().parse().unwrap()).unwrap();
        if conflicts > 0 && out.contains("parity engine on") {
            in_search += 1;
            // the same with lazy reasons and the yield guard as shipped
            let proof2 = fx.path(&format!("proof2-{}.out", step));
            let out = run_with_proof_options(&cnf, &proof2, &["--gauss=1", "--gausssubsumed=1"]);
            assert!(out.lines().any(|l| l == "s UNSATISFIABLE"), "step {}:\n{}", step, out);
            assert_eq!(gate(&cnf, &proof2), "ok", "step {}", step);
        }
    }
    assert!(in_search >= 1, "no formula was refuted in the search");
}

#[test]
fn a_satisfiable_formula_of_that_kind_keeps_its_model() {
    let fx = Fixture::new("sub-par-sat");
    let cnf = fx.path("par.cnf");
    let mut rng = Rng(20261016 + 2);
    let (vars, clauses, weak, planted) = parity_learning(24, 40, 1, 4, &mut rng);
    // (the generator's own model is a model of the weakened formula)
    assert!(clauses.iter().all(|c| c.iter().any(|&l| planted[l.unsigned_abs() as usize - 1] == (l > 0))));
    write(&cnf, vars, &clauses);
    let (status, out) = solve(&cnf, &ON);
    assert_eq!(status, "SATISFIABLE", "{}", out);
    let (st, f) = line(&out).expect("the option's line");
    assert_eq!((st.as_str(), f["constraints"]), ("read", weak));
    assert!(satisfied(&clauses, &out));
}

#[test]
fn a_unit_clause_stands_for_the_clauses_it_subsumes() {
    // x1 xor x2 xor x3 = 1 with the unit clause (x3): the two clauses that
    // hold x3 are subsumed by it and left out; (-x1 x2 -x3) and (x1 -x2 -x3)
    // stay. Half the clauses, and both missing ones covered.
    let fx = Fixture::new("sub-unit");
    let mut cl: Vec<Vec<i64>> = vec![vec![-1, 2, -3], vec![1, -2, -3], vec![3]];
    cl.extend(xor_clauses(&[1, 2, 4], 0));
    let cnf = fx.path("unit.cnf");
    write(&cnf, 4, &cl);
    let (status, out) = solve(&cnf, &ON);
    assert_eq!(status, "SATISFIABLE");
    let (st, f) = line(&out).expect("the option's line");
    assert_eq!((st.as_str(), f["candidates"], f["constraints"], f["clauses"]), ("read", 1, 1, 2));
    assert_eq!(engine_xors(&out), 2);
    assert!(satisfied(&cl, &out));
}

#[test]
fn a_group_that_lacks_a_clause_for_good_is_no_constraint() {
    // three of four clauses and no shorter clause over two of the three
    // variables; and three of four with a two-literal clause that does not
    // subsume the missing one
    let fx = Fixture::new("sub-none");
    let mut cl: Vec<Vec<i64>> = vec![vec![-1, -2, -3], vec![-1, 2, 3], vec![1, -2, 3]];
    cl.extend(vec![vec![-4, -5, -6], vec![-4, 5, 6], vec![4, -5, 6], vec![4, -5]]);
    cl.extend(xor_clauses(&[2, 3, 7], 1));
    cl.extend(xor_clauses(&[5, 6, 8], 1));
    let cnf = fx.path("none.cnf");
    write(&cnf, 8, &cl);
    let (status, out) = solve(&cnf, &ON);
    assert_eq!(status, "SATISFIABLE");
    let (st, f) = line(&out).expect("the option's line");
    assert_eq!((st.as_str(), f["candidates"], f["constraints"]), ("none", 2, 0));
    assert_eq!(engine_xors(&out), 2);
    assert!(satisfied(&cl, &out));
}

#[test]
fn the_option_off_is_the_run_before() {
    let fx = Fixture::new("sub-off");
    let mut rng = Rng(3);
    let (clauses, _) = planted_system(60, 54, &mut rng);
    let cnf = fx.path("planted.cnf");
    write(&cnf, 60, &clauses);
    let plain = run(&cnf, &OFF, &[]);
    let zero = run(&cnf, &["--gauss=1", "--gausseffort=0", "--gausssubsumed=0"], &[]);
    common::assert_same_trajectory(&plain, &zero, "the option at 0");
    assert!(line(&plain.stdout).is_none());
    // the option without the engine does nothing
    let none = run(&cnf, &[], &[]);
    let alone = run(&cnf, &["--gausssubsumed=1"], &[]);
    common::assert_same_trajectory(&none, &alone, "the option without the engine");
    assert!(line(&alone.stdout).is_none());
    // The shipped search must agree with explicitly enabling the extension.
    let shipped = common::run_shipped(&cnf, &[], &[]);
    let shipped_zero = common::run_shipped(&cnf, &["--gausssubsumed=0"], &[]);
    let shipped_one = common::run_shipped(&cnf, &["--gausssubsumed=1"], &[]);
    common::assert_same_trajectory(&shipped, &shipped_one, "the defaults against the 1");
    assert!(line(&shipped_zero.stdout).is_none());
    assert!(line(&shipped.stdout).is_some());
}

#[test]
fn where_nothing_new_is_read_the_search_is_the_one_without_the_option() {
    // The option's work goes on the clock; everything else is the same.
    // Three formulas: whole constraints with other clauses beside them (no
    // candidate), random 3-SAT (no constraint at all), and multiplexers,
    // whose groups of three variables hold two clauses of one parity each
    // (candidates, none of them a constraint).
    let fx = Fixture::new("sub-same");
    let whole = fx.path("whole.cnf");
    {
        let mut rng = Rng(20261015);
        let n = 80;
        let planted: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
        let mut clauses = Vec::new();
        for _ in 0..70 {
            let mut vars: Vec<i64> = Vec::new();
            while vars.len() < 3 {
                let v = rng.below(n as u64) as i64 + 1;
                if !vars.contains(&v) {
                    vars.push(v);
                }
            }
            let parity = vars.iter().filter(|&&v| planted[v as usize - 1]).count() as u32 % 2;
            clauses.extend(xor_clauses(&vars, parity));
        }
        for _ in 0..40 {
            let a = rng.below(n as u64) as i64 + 1;
            let b = rng.below(n as u64) as i64 + 1;
            let la = if planted[a as usize - 1] { a } else { -a };
            clauses.push(vec![la, if rng.below(2) == 1 { b } else { -b }]);
        }
        write(&whole, n, &clauses);
    }
    let plain3 = fx.path("plain.cnf");
    common::random_3sat(150, 4.2, 7, &plain3);
    let mux = fx.path("mux.cnf");
    {
        // o_i = if s_i then a_i else o_(i-1), 60 of them, and two whole
        // constraints so that the engine starts
        let mut clauses: Vec<Vec<i64>> = Vec::new();
        let mut prev = 1i64;
        let mut next = 1i64;
        for _ in 0..60 {
            let (s, a, o) = (next + 1, next + 2, next + 3);
            next += 3;
            clauses.extend(vec![vec![-s, -a, o], vec![-s, a, -o], vec![s, -prev, o], vec![s, prev, -o]]);
            prev = o;
        }
        clauses.extend(xor_clauses(&[2, 5, 8], 1));
        clauses.extend(xor_clauses(&[3, 6, 9], 0));
        write(&mux, next as usize, &clauses);
    }
    for (name, cnf, candidates) in [("whole", &whole, false), ("3sat", &plain3, false), ("mux", &mux, true)] {
        let off = run(cnf, &OFF, &[]);
        let on = run(cnf, &ON, &[]);
        let (st, f) = line(&on.stdout).expect("the option's line");
        assert_eq!((st.as_str(), f["constraints"]), ("none", 0), "{}", name);
        // (random clauses of three literals can give a candidate by chance)
        assert!(f["candidates"] > 0 || !candidates, "{}: {} candidates", name, f["candidates"]);
        assert!(f["work"] > 0, "{}", name);
        assert_eq!(off.status, on.status, "{}: the answer", name);
        assert_eq!(off.stats, on.stats, "{}: the -s counters differ", name);
        assert_eq!(engine_xors(&off.stdout), engine_xors(&on.stdout), "{}", name);
        for (key, value) in &off.workclock {
            let own = if key == "ticks" || key == "work" { f["work"] } else { 0 };
            assert_eq!(on.workclock[key], *value + own, "{}: {} on the work clock", name, key);
        }
    }
}

#[test]
fn it_never_takes_a_constraint_away_whatever_the_work_limit() {
    // The stage's work limit (structticks, in thousands) covers the reading
    // of the constraints, the option's part, and the scan that follows. The
    // option's part works only with what the limit leaves after that scan,
    // so at no limit does the engine get fewer constraints with it than
    // without it.
    let fx = Fixture::new("sub-limit");
    let mut rng = Rng(11);
    let (clauses, weak) = planted_system(400, 380, &mut rng);
    let cnf = fx.path("planted.cnf");
    write(&cnf, 400, &clauses);
    let (mut cut, mut read) = (0, 0);
    for k in (1..=130).step_by(3) {
        let limit = format!("--structticks={}", k);
        // (a conflict limit: what is compared is what the engine is given)
        let (_, off) = solve(&cnf, &["--gauss=1", "--gausseffort=0", "--conflicts=50", &limit]);
        let (status, on) = solve(&cnf, &["--gauss=1", "--gausseffort=0", "--gausssubsumed=1", "--conflicts=50", &limit]);
        assert!(status == "SATISFIABLE" || status == "UNKNOWN", "limit {}K: {}", k, status);
        assert!(status != "SATISFIABLE" || satisfied(&clauses, &on), "limit {}K: the model", k);
        let (st, f) = line(&on).expect("the option's line");
        assert!(engine_xors(&on) >= engine_xors(&off), "limit {}K: {} constraints with the option, {} without ({})", k, engine_xors(&on), engine_xors(&off), st);
        match st.as_str() {
            "limit" => {
                cut += 1;
                assert_eq!(engine_xors(&on), engine_xors(&off) + f["constraints"], "limit {}K", k);
            }
            "read" => {
                read += 1;
                assert_eq!((f["constraints"], engine_xors(&on)), (weak, 380), "limit {}K", k);
            }
            // (the limit does not cover the reading itself: no constraint
            // either way)
            _ => assert_eq!((st.as_str(), engine_xors(&on), engine_xors(&off)), ("none", 0, 0), "limit {}K", k),
        }
    }
    assert!(cut >= 1 && read >= 1, "{} limits cut the option's part, {} covered it", cut, read);
}

#[test]
fn short_of_memory_the_run_goes_on() {
    // Under address-space limits a megabyte apart the run with the option
    // lives wherever the run without it does, with the same answer.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        return;
    }
    let fx = Fixture::new("sub-room");
    let mut rng = Rng(13);
    let (clauses, _) = planted_system(2_000, 1_900, &mut rng);
    let cnf = fx.path("planted.cnf");
    write(&cnf, 2_000, &clauses);
    let limited = |options: &[&str], bytes: u64| -> (i32, String) {
        let mut cmd = std::process::Command::new(common::solver_bin());
        cmd.args(common::STOCK_PATH).args(options).arg(&cnf);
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
    };
    let (mut survived, mut read) = (0, 0);
    for mb in 8..=96u64 {
        let bytes = mb << 20;
        let (plain, _) = limited(&["--gauss=1", "--conflicts=100"], bytes);
        if plain != 10 && plain != 0 {
            continue;
        }
        survived += 1;
        let (code, out) = limited(&["--gauss=1", "--gausssubsumed=1", "--conflicts=100"], bytes);
        assert!(code == 10 || code == 0, "{} MiB: the run with the option ended with {} (without: {})", mb, code, plain);
        if code == 10 {
            assert!(satisfied(&clauses, &out), "{} MiB: the model", mb);
        }
        if let Some((st, _)) = line(&out) {
            assert!(["read", "none", "no-room", "limit", "stopped"].contains(&st.as_str()), "{} MiB: {}", mb, st);
            read += (st == "read") as u32;
        }
    }
    assert!(survived >= 40, "only {} limits left the run without the option alive", survived);
    assert!(read >= 1, "the option read nothing at any limit");
}

#[test]
fn a_signal_inside_the_reading_reports_its_work() {
    // Review round 1: the option's part kept its work in a counter of its
    // own and put it on the solver's clock when it ended, so a run that a
    // signal ended inside the part reported none of it. Now every payment
    // goes onto the clock at once.
    //
    // 300 groups of eight variables that all hold x1 and x2, each with the
    // 64 clauses of one parity in which x1 is positive (half of the 128: a
    // candidate), and a million copies of (x1 x2), which subsumes none of
    // the missing clauses: every candidate walks the million. The part
    // would take minutes; the run gets SIGTERM after a few seconds.
    let fx = Fixture::new("sub-signal");
    let cnf = fx.path("long.cnf");
    {
        use std::io::Write as _;
        let mut out = std::io::BufWriter::new(std::fs::File::create(&cnf).unwrap());
        let groups = 300;
        writeln!(out, "p cnf {} {}", 2 + 6 * groups, 1_000_000 + 64 * groups).unwrap();
        for _ in 0..1_000_000 {
            writeln!(out, "1 2 0").unwrap();
        }
        for g in 0..groups as i64 {
            let vars: Vec<i64> = [1, 2].into_iter().chain((0..6).map(|j| 3 + 6 * g + j)).collect();
            for pattern in 0..256u32 {
                if pattern.count_ones() % 2 == 1 && pattern & 1 == 0 {
                    let c: Vec<String> = (0..8).map(|i| (if pattern >> i & 1 == 1 { -vars[i] } else { vars[i] }).to_string()).collect();
                    writeln!(out, "{} 0", c.join(" ")).unwrap();
                }
            }
        }
    }
    let ticks = |stdout: &str| -> u64 {
        stdout.lines().find_map(|l| l.strip_prefix("c workclock ")).and_then(|l| l.split_whitespace().find_map(|t| t.strip_prefix("ticks="))).and_then(|v| v.parse().ok()).expect("a work-clock line")
    };
    // without the option the run ends by itself: its whole work
    let plain = run(&cnf, &["--gauss=1", "--structticks=2000000000"], &[]);
    assert_eq!(plain.status, "SATISFIABLE");
    let whole = plain.workclock["ticks"];
    // with it, a signal after a few seconds
    let mut cmd = std::process::Command::new(common::solver_bin());
    cmd.arg("-n").args(common::STOCK_PATH).args(["--gauss=1", "--gausssubsumed=1", "--structticks=2000000000"]).arg(&cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let child = cmd.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::null()).spawn().unwrap();
    std::thread::sleep(std::time::Duration::from_secs(if cfg!(debug_assertions) { 25 } else { 4 }));
    unsafe {
        libc::kill(child.id() as libc::pid_t, libc::SIGTERM);
    }
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(line(&stdout).is_none(), "the part ended before the signal:\n{}", stdout);
    let cut = ticks(&stdout);
    // the part pays eleven ticks a clause of the million a candidate: after
    // seconds inside it the clock is far past the run without it
    assert!(cut > whole + 20_000_000, "{} ticks on the clock of the interrupted run, {} for the whole run without the option", cut, whole);
}
