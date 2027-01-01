//! Not in kissat: the walk over equivalence relations (`freewalkrel`, off by
//! default; src/freewalkrel.rs; bead SAT-playground-d96.102; solver README
//! "A walk over equivalence relations"). On a social golfer formula written
//! as a relation a week between the players, the step reads the relations,
//! walks, and the model it builds is answered and satisfies every input
//! clause. Off, the run is the run without the option. On, where no
//! relation is read or the walk finds nothing, the free-choice walk and the
//! search are the ones without it, step for step, with the work clock higher
//! by the step's work exactly. Short of memory the step steps aside.

mod common;

use common::{run, Fixture, Run};
use std::collections::BTreeMap;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

/// The social golfer "context" encoding (tools/golfer_context.py; the unit
/// tests in src/freewalkrel.rs have the same generator): `g` groups of `s`
/// players for `w` weeks. A pair variable m(week, a, b), "a and b share a
/// group", with the transitivity clauses of every three players and "at
/// least one partner"; a pair not in two weeks; and a counter per week and
/// player, cells c(week, a, j, k) "a has k partners among players 0..j"
/// (capped at s - 1, exactly one k a cell), ended by the unit "s - 1".
/// `fixed`: the unit "players t and the last are together in week t".
fn context(g: usize, s: usize, w: usize, fixed: bool) -> (usize, Vec<Vec<i64>>) {
    let n = g * s;
    let np = n * (n - 1) / 2;
    let tri = |a: usize, b: usize| {
        let (a, b) = (a.min(b), a.max(b));
        a * (2 * n - a - 1) / 2 + (b - a - 1)
    };
    let m = |t: usize, a: usize, b: usize| (1 + t * np + tri(a, b)) as i64;
    let c = |t: usize, a: usize, j: usize, k: usize| (1 + w * np + ((t * n + a) * n + j) * s + k) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for t in 0..w {
        for a in 0..n {
            cl.push((0..n).filter(|&b| b != a).map(|b| m(t, a, b)).collect());
        }
        if fixed {
            cl.push(vec![m(t, t, n - 1)]);
        }
        for a in 0..n {
            for b in a + 1..n {
                for d in b + 1..n {
                    let (x, y, z) = (m(t, a, b), m(t, a, d), m(t, b, d));
                    cl.push(vec![-x, -y, z]);
                    cl.push(vec![-x, -z, y]);
                    cl.push(vec![-y, -z, x]);
                }
            }
        }
        for t2 in t + 1..w {
            for a in 0..n {
                for b in a + 1..n {
                    cl.push(vec![-m(t, a, b), -m(t2, a, b)]);
                }
            }
        }
        for a in 0..n {
            if a == 0 {
                cl.push(vec![c(t, 0, 0, 0)]);
            } else {
                cl.push(vec![-m(t, 0, a), c(t, a, 0, 1)]);
                cl.push(vec![m(t, 0, a), c(t, a, 0, 0)]);
            }
            for j in 1..n {
                if j == a {
                    for k in 0..s {
                        cl.push(vec![-c(t, a, j - 1, k), c(t, a, j, k)]);
                    }
                } else {
                    for k in 0..s - 1 {
                        cl.push(vec![-m(t, a, j), -c(t, a, j - 1, k), c(t, a, j, k + 1)]);
                    }
                    for k in 0..s {
                        cl.push(vec![m(t, a, j), -c(t, a, j - 1, k), c(t, a, j, k)]);
                    }
                }
            }
            for j in 0..n {
                cl.push((0..s).map(|k| c(t, a, j, k)).collect());
                for k in 0..s {
                    for k2 in k + 1..s {
                        cl.push(vec![-c(t, a, j, k), -c(t, a, j, k2)]);
                    }
                }
            }
            cl.push(vec![c(t, a, n - 1, s - 1)]);
        }
    }
    (w * np + w * n * n * s, cl)
}

/// Pigeonhole with n + 1 pigeons and n holes, each pigeon in exactly one hole
/// and at most one pigeon a hole (as in tests/freewalk.rs): exactly-one
/// constraints for the free-choice walk, no relation.
fn php_groups(n: usize) -> (usize, Vec<Vec<i64>>) {
    let var = |p: usize, h: usize| (p * n + h + 1) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for p in 0..=n {
        cl.push((0..n).map(|h| var(p, h)).collect());
        for a in 0..n {
            for b in a + 1..n {
                cl.push(vec![-var(p, a), -var(p, b)]);
            }
        }
    }
    for h in 0..n {
        for p in 0..=n {
            for q in p + 1..=n {
                cl.push(vec![-var(p, h), -var(q, h)]);
            }
        }
    }
    ((n + 1) * n, cl)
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

/// The fields of the one line that starts with `prefix`; None without one.
fn line_of(stdout: &str, prefix: &str) -> Option<BTreeMap<String, String>> {
    let mut lines = stdout.lines().filter(|l| l.starts_with(prefix));
    let line = lines.next()?;
    assert!(lines.next().is_none(), "two lines {:?} in:\n{}", prefix, stdout);
    Some(line.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect())
}

/// The `c freewalkrel` line's fields.
fn rel_line(stdout: &str) -> BTreeMap<String, String> {
    line_of(stdout, "c freewalkrel ").unwrap_or_else(|| panic!("no freewalkrel line in:\n{}", stdout))
}

/// The free-choice walk's line without its wall times.
fn walk_fields(stdout: &str) -> BTreeMap<String, String> {
    line_of(stdout, "c freewalk ").unwrap_or_else(|| panic!("no freewalk line in:\n{}", stdout)).into_iter().filter(|(k, _)| !k.ends_with("_ms") && !k.ends_with("_us")).collect()
}

fn num(m: &BTreeMap<String, String>, k: &str) -> u64 {
    m.get(k).unwrap_or_else(|| panic!("no {} in {:?}", k, m)).parse().unwrap()
}

/// The model of a run that printed one, checked against the clauses.
fn check_model(stdout: &str, clauses: &[Vec<i64>], vars: usize, what: &str) {
    assert!(stdout.contains("s SATISFIABLE"), "{}: {}", what, stdout);
    let lits: Vec<i64> = stdout.lines().filter_map(|l| l.strip_prefix("v ")).flat_map(|l| l.split_whitespace().map(|t| t.parse::<i64>().unwrap())).collect();
    assert_eq!(lits.last(), Some(&0), "{}: the model ends with 0", what);
    let mut val = vec![None; vars + 1];
    for &l in &lits[..lits.len() - 1] {
        let v = l.unsigned_abs() as usize;
        assert!(v >= 1 && v <= vars, "{}: a variable out of range: {}", what, l);
        assert!(val[v].is_none(), "{}: variable {} printed twice", what, v);
        val[v] = Some(l > 0);
    }
    assert!(val[1..].iter().all(|x| x.is_some()), "{}: every declared variable has a value", what);
    for c in clauses {
        assert!(c.iter().any(|&l| val[l.unsigned_abs() as usize] == Some(l > 0)), "{}: clause {:?} is false", what, c);
    }
}

struct Outcome {
    stdout: String,
    stderr: String,
    code: i32,
}

/// The solver with a model printed: `stock` puts the stock path first (the
/// passes and engines off), then `options`; an address-space limit in bytes.
/// The step is off unless `options` name it: these tests were written while
/// it was off by default, and since it is on by default (2026-12-24, bead
/// SAT-playground-d96.122) this helper gives its 0 unless the options name
/// it (`the_step_is_on_by_default` runs the binary with nothing given,
/// through `solve_binary`).
fn solve(cnf: &Path, options: &[&str], stock: bool, address_space: Option<u64>) -> Outcome {
    let named = options.iter().any(|o| o.starts_with("--freewalkrel="));
    let mut all: Vec<&str> = if named { Vec::new() } else { vec!["--freewalkrel=0"] };
    all.extend_from_slice(options);
    solve_binary(cnf, &all, stock, address_space)
}

/// The binary with the stock list first when `stock`, then `options`, and
/// nothing else: with no option, the binary's own defaults.
fn solve_binary(cnf: &Path, options: &[&str], stock: bool, address_space: Option<u64>) -> Outcome {
    let mut cmd = Command::new(common::solver_bin());
    if stock {
        cmd.args(common::STOCK_PATH);
    }
    cmd.args(options).arg(cnf);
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

/// The same search and the same free-choice walk: the status, every `-s`
/// counter, the work clock line apart from the total ticks and W, and the
/// walk's line; the ticks higher by `work`.
fn assert_same_but_for(off: &Run, on: &Run, work: u64, what: &str) {
    assert_eq!(off.status, on.status, "{}: status differs", what);
    assert_eq!(off.stats, on.stats, "{}: -s counters differ", what);
    let strip = |w: &BTreeMap<String, u64>| -> BTreeMap<String, u64> { w.iter().filter(|(k, _)| k.as_str() != "ticks" && k.as_str() != "work").map(|(k, v)| (k.clone(), *v)).collect() };
    assert_eq!(strip(&off.workclock), strip(&on.workclock), "{}: work clock line differs", what);
    assert_eq!(walk_fields(&off.stdout), walk_fields(&on.stdout), "{}: the free-choice walk differs", what);
    assert_eq!(on.workclock["ticks"] - off.workclock["ticks"], work, "{}: the ticks differ by the step's work", what);
}

#[test]
fn the_walk_answers_a_formula_written_as_relations() {
    let fx = Fixture::new("rel-found");
    // nine players in threes for four weeks, with a pair fixed a week: every
    // pair of players meets exactly once
    let (vars, clauses) = context(3, 3, 4, true);
    let cnf = fx.path("context.cnf");
    write(&cnf, vars, &clauses);
    for seed in ["--seed=0", "--seed=1", "--seed=2"] {
        let out = solve(&cnf, &["--freewalk=1", "--freewalkrel=1", seed], true, None);
        assert_eq!(out.code, 10, "{}: {}", seed, out.stdout);
        check_model(&out.stdout, &clauses, vars, seed);
        let line = rel_line(&out.stdout);
        assert_eq!(line["status"], "found", "{:?}", line);
        assert_eq!((num(&line, "relations"), num(&line, "elements"), num(&line, "class"), num(&line, "fixed")), (4, 9, 3, 4), "{:?}", line);
        assert_eq!((num(&line, "pairs"), num(&line, "cross"), num(&line, "false")), (4 * 36, 6 * 36, 0), "{:?}", line);
        // the free-choice reading and walk are not run, and the model in the
        // walk's slot is not called the free-choice walk's
        let walk = walk_fields(&out.stdout);
        assert_eq!((walk["status"].as_str(), walk["reading"].as_str()), ("unread", "skipped"), "{:?}", walk);
        // no conflict: the search did not run
        assert!(out.stdout.lines().any(|l| l.starts_with("c workclock ")), "{}", out.stdout);
    }
    // with the binary's defaults (without the cutting-planes pass, which
    // comes first and finds a model of a toy this small)
    let out = solve(&cnf, &["--structplanes=0", "--freewalkrel=1"], false, None);
    check_model(&out.stdout, &clauses, vars, "the defaults");
    assert_eq!(rel_line(&out.stdout)["status"], "found");
    // other sizes: pairs (a 1-factorization of the complete graph on eight
    // players) and fours
    for (g, s, w, fixed) in [(4, 2, 7, true), (2, 4, 1, true), (4, 3, 3, false)] {
        let (vars, clauses) = context(g, s, w, fixed);
        let cnf = fx.path(&format!("context-{g}-{s}-{w}.cnf"));
        write(&cnf, vars, &clauses);
        let out = solve(&cnf, &["--freewalk=1", "--freewalkrel=1"], true, None);
        check_model(&out.stdout, &clauses, vars, &format!("{g}-{s}-{w}"));
        let line = rel_line(&out.stdout);
        assert_eq!((line["status"].as_str(), num(&line, "relations"), num(&line, "elements"), num(&line, "class")), ("found", w as u64, (g * s) as u64, s as u64), "{:?}", line);
    }
}

/// The clauses with the variables renamed, the sign of about half of them
/// exchanged, and the clauses and their literals shuffled (as
/// log/fivedecided-2026-12-24/rename.py makes its copies with `flip`).
fn renamed_and_flipped(vars: usize, clauses: &[Vec<i64>], seed: u64) -> Vec<Vec<i64>> {
    let mut state = seed;
    let mut below = |n: usize| -> usize {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) % n as u64) as usize
    };
    let mut perm: Vec<i64> = (1..=vars as i64).collect();
    for i in (1..perm.len()).rev() {
        let j = below(i + 1);
        perm.swap(i, j);
    }
    let flip: Vec<bool> = (0..=vars).map(|_| below(2) == 1).collect();
    let mut out: Vec<Vec<i64>> = Vec::with_capacity(clauses.len());
    for c in clauses {
        let mut d: Vec<i64> = c
            .iter()
            .map(|&l| {
                let v = l.unsigned_abs() as usize;
                let w = perm[v - 1];
                if (l > 0) != flip[v] {
                    w
                } else {
                    -w
                }
            })
            .collect();
        for i in (1..d.len()).rev() {
            let j = below(i + 1);
            d.swap(i, j);
        }
        out.push(d);
    }
    for i in (1..out.len()).rev() {
        let j = below(i + 1);
        out.swap(i, j);
    }
    out
}

#[test]
fn the_walk_answers_the_formula_with_signs_exchanged() {
    // The social golfer formulas renamed, shuffled and with the signs of about
    // half of the variables exchanged: a pair variable is then written as
    // "these two are apart", and its transitivity clauses hold two positive
    // literals. Until 2026-12-31 the reading took only clauses of three
    // literals with one positive, and such a copy had no relation
    // (ContextModel_output_6_4_6 and 8_4_8: "status=none at=relations"; bead
    // SAT-playground-d96.124). Now the walk reads the same relations and finds
    // a model of the copy.
    let fx = Fixture::new("rel-flipped");
    for (g, s, w, fixed) in [(3, 3, 4, true), (4, 2, 7, true), (4, 3, 3, false)] {
        let (vars, clauses) = context(g, s, w, fixed);
        for seed in 1..=3u64 {
            let other = renamed_and_flipped(vars, &clauses, seed);
            let what = format!("{g}-{s}-{w}, copy {seed}");
            let cnf = fx.path(&format!("flip-{g}-{s}-{w}-{seed}.cnf"));
            write(&cnf, vars, &other);
            let out = solve(&cnf, &["--freewalk=1", "--freewalkrel=1"], true, None);
            check_model(&out.stdout, &other, vars, &what);
            let line = rel_line(&out.stdout);
            assert_eq!((line["status"].as_str(), num(&line, "relations"), num(&line, "elements"), num(&line, "class")), ("found", w as u64, (g * s) as u64, s as u64), "{}: {:?}", what, line);
            assert_eq!(num(&line, "fixed"), if fixed { w as u64 } else { 0 }, "{}: {:?}", what, line);
        }
    }
}

#[test]
fn a_pair_turned_by_repeated_clauses_is_read_on_the_second_try() {
    // (Codex review round 3) nine players in threes for four weeks with six
    // more copies of the transitivity clause (-1 -2 9): pair variable 9 is
    // then positive in 19 clauses of three literals and negative in 18, the
    // reading's first try gives it the literal "-9" and week 0 lacks a pair.
    // The second try turns the candidates in no triangle the other way (9
    // alone), reads the four relations and the walk finds a model; the line
    // says so (`turned=1`). The same with the copy renamed and signs exchanged
    let fx = Fixture::new("rel-turned");
    let (vars, mut clauses) = context(3, 3, 4, true);
    let base = clauses.clone();
    for _ in 0..6 {
        clauses.push(vec![-1, -2, 9]);
    }
    for (k, cl) in [base.clone(), clauses.clone(), renamed_and_flipped(vars, &clauses, 1)].iter().enumerate() {
        let cnf = fx.path(&format!("turned-{k}.cnf"));
        write(&cnf, vars, cl);
        let out = solve(&cnf, &["--freewalk=1", "--freewalkrel=1"], true, None);
        check_model(&out.stdout, cl, vars, &format!("copy {k}"));
        let line = rel_line(&out.stdout);
        assert_eq!((line["status"].as_str(), num(&line, "relations"), num(&line, "elements"), num(&line, "class")), ("found", 4, 9, 3), "copy {k}: {:?}", line);
        assert_eq!(line.get("turned").map(String::as_str), if k == 0 { None } else { Some("1") }, "copy {k}: {:?}", line);
    }
}

#[test]
fn the_step_is_on_by_default() {
    // (on by default since 2026-12-24, the owner's call: bead
    // SAT-playground-d96.122) With no option at all the run is the run given
    // --freewalkrel=1: the model, the step's line but for its times, and the
    // work clock; given --freewalkrel=0 there is no line of the step. The
    // cutting-planes pass comes first in the stage and finds a model of a toy
    // this small, so all three runs give its 0.
    let fx = Fixture::new("rel-default");
    let (vars, clauses) = context(3, 3, 4, true);
    let cnf = fx.path("context.cnf");
    write(&cnf, vars, &clauses);
    let untimed = |o: &Outcome| -> BTreeMap<String, String> {
        let mut m = rel_line(&o.stdout);
        m.retain(|k, _| !k.ends_with("ms"));
        m
    };
    let kept = |o: &Outcome| -> Vec<String> { o.stdout.lines().filter(|l| l.starts_with("s ") || l.starts_with("v ") || l.starts_with("c workclock ")).map(str::to_string).collect() };
    let a = solve_binary(&cnf, &["--structplanes=0"], false, None);
    let b = solve_binary(&cnf, &["--structplanes=0", "--freewalkrel=1"], false, None);
    let c = solve_binary(&cnf, &["--structplanes=0", "--freewalkrel=0"], false, None);
    check_model(&a.stdout, &clauses, vars, "no option");
    assert_eq!(rel_line(&a.stdout)["status"], "found", "{:?}", rel_line(&a.stdout));
    assert_eq!(untimed(&a), untimed(&b), "no option against --freewalkrel=1");
    assert_eq!(kept(&a), kept(&b), "no option against --freewalkrel=1");
    assert!(line_of(&c.stdout, "c freewalkrel ").is_none(), "a line of the step with --freewalkrel=0");
    check_model(&c.stdout, &clauses, vars, "--freewalkrel=0");
}

#[test]
fn off_the_run_has_no_line_of_the_step() {
    // (that the build with the option off is the build before it is shown by
    // tools/as_baseline.py, old binary against new; a test of one binary
    // cannot. The stock list gives --freewalkrel=0 since the step went on by
    // default, so the first run here is the stock path with the walk turned
    // back on and the step off, and the second gives the 0 once more.)
    let fx = Fixture::new("rel-off");
    let (vars, clauses) = context(3, 3, 4, true);
    let cnf = fx.path("context.cnf");
    write(&cnf, vars, &clauses);
    let none = run(&cnf, &["--freewalk=1"], &[]);
    let off = run(&cnf, &["--freewalk=1", "--freewalkrel=0"], &[]);
    common::assert_same_trajectory(&none, &off, "freewalkrel=0 v no option");
    assert!(line_of(&none.stdout, "c freewalkrel ").is_none() && line_of(&off.stdout, "c freewalkrel ").is_none());
    assert_eq!(walk_fields(&none.stdout), walk_fields(&off.stdout));
    // the step runs where the free-choice walk runs first: in turns and in
    // rephase slots it is skipped, and the run is the run without the option
    for placement in ["--freewalk=2", "--freewalk=3", "--freewalk=0"] {
        let off = run(&cnf, &[placement], &[]);
        let on = run(&cnf, &[placement, "--freewalkrel=1"], &[]);
        common::assert_same_trajectory(&off, &on, placement);
        let line = rel_line(&on.stdout);
        assert_eq!((line["status"].as_str(), line["why"].as_str()), ("skipped", "freewalk-not-first"), "{}: {:?}", placement, line);
    }
}

#[test]
fn without_a_relation_the_walk_and_the_search_are_the_ones_without_it() {
    let fx = Fixture::new("rel-none");
    // pigeons in exactly-one constraints: the free-choice walk runs (the
    // broad test); no clause of three literals, so the step ends at its
    // first test
    let (vars, clauses) = php_groups(8);
    let cnf = fx.path("php.cnf");
    write(&cnf, vars, &clauses);
    let base = ["--freewalk=1", "--freewalktest=3", "--freewalkticks=2000"];
    let off = run(&cnf, &base, &[]);
    let mut with: Vec<&str> = base.to_vec();
    with.push("--freewalkrel=1");
    let on = run(&cnf, &with, &[]);
    assert_eq!(off.status, "UNSATISFIABLE");
    let line = rel_line(&on.stdout);
    assert_eq!((line["status"].as_str(), line["at"].as_str()), ("none", "ternary"), "{:?}", line);
    assert_same_but_for(&off, &on, num(&line, "work"), "pigeons");
    // (a unit a clause, 32 units a tick)
    assert!(num(&line, "work") <= clauses.len() as u64 / 32 + 1, "the first test reads the clause lengths only: {:?}", line);
    // random 3-SAT: clauses of three literals and no triangle
    let cnf = fx.path("random.cnf");
    common::random_3sat(200, 4.26, 7, &cnf);
    let off = run(&cnf, &["--freewalk=1"], &[]);
    let on = run(&cnf, &["--freewalk=1", "--freewalkrel=1"], &[]);
    let line = rel_line(&on.stdout);
    assert_eq!(line["status"], "none", "{:?}", line);
    assert_same_but_for(&off, &on, num(&line, "work"), "random 3-SAT");
    // a relation with one transitivity clause missing is no relation: the
    // search answers
    let (vars, mut clauses) = context(3, 2, 3, true);
    let at = clauses.iter().position(|c| c.len() == 3 && c[0] < 0 && c[1] < 0 && c[2] > 0).unwrap();
    clauses.remove(at);
    let cnf = fx.path("broken.cnf");
    write(&cnf, vars, &clauses);
    let off = run(&cnf, &["--freewalk=1"], &[]);
    let on = run(&cnf, &["--freewalk=1", "--freewalkrel=1"], &[]);
    let line = rel_line(&on.stdout);
    assert_eq!(line["status"], "none", "{:?}", line);
    assert!(num(&line, "work") > 0, "{:?}", line);
    assert_same_but_for(&off, &on, num(&line, "work"), "a missing clause");
    // a formula a pass refutes: the step is skipped with the reading
    let (vars, clauses) = php_groups(6);
    let cnf = fx.path("php6.cnf");
    write(&cnf, vars, &clauses);
    let off = run(&cnf, &["--freewalk=1", "--structmatch=1"], &[]);
    let on = run(&cnf, &["--freewalk=1", "--structmatch=1", "--freewalkrel=1"], &[]);
    assert_eq!(on.status, "UNSATISFIABLE");
    common::assert_same_trajectory(&off, &on, "refuted by a pass");
    let line = rel_line(&on.stdout);
    assert_eq!((line["status"].as_str(), line["why"].as_str()), ("skipped", "skipped"), "{:?}", line);
}

#[test]
fn a_walk_that_finds_nothing_ends_at_its_budget_and_the_search_answers() {
    let fx = Fixture::new("rel-budget");
    // six players in two groups of three for three weeks: a player would
    // meet six others, and there are five, so no model; the relations are
    // read and the walk runs (four players in pairs, the case until
    // 2026-12-31, are no longer read: their pair variables are as often
    // positive as negative)
    let (vars, clauses) = context(2, 3, 3, false);
    let cnf = fx.path("context.cnf");
    write(&cnf, vars, &clauses);
    let off = run(&cnf, &["--freewalk=1"], &[]);
    assert_eq!(off.status, "UNSATISFIABLE");
    let mut last = 0;
    // the budget is the walk's own (freewalkrelticks, in thousands),
    // whatever a free-choice walk that read a table has; with 0 it is that
    // walk's (freewalkswapticks), or freewalkticks when that is 0 too
    for (options, budget) in [
        (vec!["--freewalkrelticks=20"], 20_000u64),
        (vec!["--freewalkrelticks=300", "--freewalkswapticks=20"], 300_000),
        (vec!["--freewalkrelticks=40", "--freewalkswapticks=0", "--freewalkticks=900"], 40_000),
        (vec!["--freewalkrelticks=0", "--freewalkswapticks=150"], 150_000),
        (vec!["--freewalkrelticks=0", "--freewalkswapticks=0", "--freewalkticks=70"], 70_000),
    ] {
        let mut all = vec!["--freewalk=1", "--freewalkrel=1"];
        all.extend(options.iter().copied());
        let on = run(&cnf, &all, &[]);
        let line = rel_line(&on.stdout);
        let here = format!("{:?}: {:?}", options, line);
        assert_eq!((line["status"].as_str(), num(&line, "relations"), num(&line, "elements"), num(&line, "class")), ("walked", 3, 6, 3), "{}", here);
        assert!(num(&line, "steps") > 0 && num(&line, "false") > 0, "{}", here);
        // the walk used its budget and no more; it leaves a part of it
        // (`kept`) for the propagation and the check that follow a find
        let (walked, kept) = (num(&line, "work") - num(&line, "read_work"), num(&line, "kept"));
        assert!(kept > 0 && kept < budget / 10 && walked + kept <= budget && walked + kept + 100 > budget, "{}", here);
        assert_eq!((line.get("end").map(String::as_str), line.contains_key("at")), (Some("budget"), false), "{}", here);
        // the free-choice walk's budget is its own in every case: the run
        // without the step, given the same options, differs by the step's
        // work and nothing else
        let mut same = vec!["--freewalk=1"];
        same.extend(options.iter().copied());
        let off = run(&cnf, &same, &[]);
        assert_same_but_for(&off, &on, num(&line, "work"), &here);
        assert_ne!(walked, last, "{}", here);
        last = walked;
    }
}

#[test]
fn the_reading_stops_at_its_own_limit() {
    let fx = Fixture::new("rel-limit");
    // twelve players in threes for three weeks: the reading takes some
    // thousands of ticks, and the limit is in thousands
    let (vars, clauses) = context(4, 3, 3, false);
    let cnf = fx.path("context.cnf");
    write(&cnf, vars, &clauses);
    let off = run(&cnf, &["--freewalk=1"], &[]);
    let full = run(&cnf, &["--freewalk=1", "--freewalkrel=1"], &[]);
    let need = num(&rel_line(&full.stdout), "read_work");
    assert!(need > 2000, "the reading's work is {} ticks: too few for a sweep in thousands", need);
    let (mut cuts, mut reads) = (0, 0);
    for k in 0..=need / 1000 + 2 {
        let limit = format!("--freewalkrelreadticks={}", k);
        let on = run(&cnf, &["--freewalk=1", "--freewalkrel=1", &limit], &[]);
        let line = rel_line(&on.stdout);
        let here = format!("limit {}K: {:?}", k, line);
        if line["status"] == "budget" {
            // cut: nothing past the limit, and the run is the run without
            // the option with the step's work on the clock
            assert!(k * 1000 < need, "{}", here);
            assert!(num(&line, "work") <= k * 1000, "{}", here);
            assert_same_but_for(&off, &on, num(&line, "work"), &here);
            cuts += 1;
        } else {
            assert!(k * 1000 >= need, "{}", here);
            assert_eq!((line["status"].as_str(), num(&line, "read_work")), ("found", need), "{}", here);
            reads += 1;
        }
    }
    assert!(cuts >= 2 && reads >= 2, "{} cuts, {} readings", cuts, reads);
}

#[test]
fn what_follows_a_find_is_paid_out_of_the_walks_budget() {
    // (Codex review round 1) a relation over four elements and 300 auxiliary
    // variables that are true in every model; unit propagation gets them in
    // one pass over the formula when elements 0 and 1 share a class (the
    // first of the chain, then up the chain in the order of the file) and in
    // 300 passes when they do not (the last one, then down the chain against
    // that order). There is no cross clause, so the walk's first state has
    // none false, and what is left is the propagation and the check. The
    // step never charges past the walk's budget, or past what a tick limit
    // of the run leaves
    let fx = Fixture::new("rel-end");
    let k = 300i64;
    let pair = |a: i64, b: i64| a * (7 - a) / 2 + (b - a - 1) + 1;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for x in 0..4 {
        for y in x + 1..4 {
            for z in y + 1..4 {
                let (p, q, r) = (pair(x, y), pair(x, z), pair(y, z));
                clauses.extend([vec![-p, -q, r], vec![-p, -r, q], vec![-q, -r, p]]);
            }
        }
    }
    clauses.extend([vec![-pair(0, 1), 7], vec![pair(0, 1), 6 + k]]);
    clauses.extend((1..k).map(|i| vec![-(6 + i), 6 + i + 1]));
    clauses.extend((1..k).map(|i| vec![-(6 + i + 1), 6 + i]));
    let vars = (6 + k) as usize;
    let cnf = fx.path("chain.cnf");
    write(&cnf, vars, &clauses);
    // found; cut after the find (`at=values`); the budget smaller than what
    // the walk keeps back, so that it does not start
    let (mut found, mut cut_after, mut not_started) = (0, 0, 0);
    for seed in 0..8 {
        let seed = format!("--seed={}", seed);
        let out = solve(&cnf, &["--freewalk=1", "--freewalkrel=1", &seed], true, None);
        check_model(&out.stdout, &clauses, vars, &seed);
        let line = rel_line(&out.stdout);
        assert_eq!((line["status"].as_str(), num(&line, "elements"), num(&line, "class")), ("found", 4, 2), "{:?}", line);
        for budget in [1u64, 5, 20, 100] {
            let option = format!("--freewalkrelticks={}", budget);
            let on = run(&cnf, &["--freewalk=1", "--freewalkrel=1", &option, &seed], &[]);
            assert_eq!(on.status, "SATISFIABLE");
            let line = rel_line(&on.stdout);
            let here = format!("{} {}: {:?}", seed, option, line);
            let after = num(&line, "work") - num(&line, "read_work");
            assert!(after <= budget * 1000, "{}", here);
            match (line["status"].as_str(), line.get("end").map(String::as_str), line.get("at").map(String::as_str)) {
                ("found", None, None) => found += 1,
                ("walked", Some("budget"), Some("values")) => {
                    assert_eq!(num(&line, "false"), 0, "{}", here);
                    cut_after += 1;
                }
                ("walked", Some("budget"), None) => {
                    assert!(num(&line, "steps") == 0 && num(&line, "kept") + after + 100 > budget * 1000, "{}", here);
                    not_started += 1;
                }
                _ => panic!("{}", here),
            }
        }
        for limit in ["300", "3000", "30000"] {
            let on = run(&cnf, &["--freewalk=1", "--freewalkrel=1", &seed], &[("SAT_LIMIT_TICKS", limit)]);
            let line = rel_line(&on.stdout);
            let work: u64 = line.get("work").map_or(0, |w| w.parse().unwrap());
            assert!(work <= limit.parse::<u64>().unwrap(), "{} limit {}: {:?}", seed, limit, line);
        }
    }
    assert!(found > 0 && cut_after > 0 && not_started > 0, "{} found, {} cut after the find, {} not started", found, cut_after, not_started);
}

#[test]
fn a_signal_inside_the_walk_reports_the_walk() {
    // (Codex review round 3) six players in two groups of three for three
    // weeks: a player would meet six others, and there are five, so no
    // schedule exists, and the walk goes on to its budget (7.2G ticks, about
    // five minutes). SIGTERM after a moment: the exit path prints the walk's
    // own counters, not "skipped" (four players in pairs until 2026-12-31)
    let fx = Fixture::new("rel-signal");
    let (vars, clauses) = context(2, 3, 3, false);
    let cnf = fx.path("unsat.cnf");
    write(&cnf, vars, &clauses);
    let mut cmd = Command::new(common::solver_bin());
    cmd.arg("-n").args(common::STOCK_PATH).args(["--freewalk=1", "--freewalkrel=1"]).arg(&cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let child = cmd.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::null()).spawn().unwrap();
    std::thread::sleep(std::time::Duration::from_secs(if cfg!(debug_assertions) { 6 } else { 2 }));
    unsafe {
        libc::kill(child.id() as libc::pid_t, libc::SIGTERM);
    }
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let lines: Vec<&str> = stdout.lines().filter(|l| l.starts_with("c freewalkrel ")).collect();
    assert_eq!(lines.len(), 1, "one line of the step:\n{}", stdout);
    let line = rel_line(&stdout);
    assert_eq!((line["status"].as_str(), line["during"].as_str()), ("interrupted", "walk"), "{:?}", line);
    assert_eq!((num(&line, "relations"), num(&line, "elements"), num(&line, "class")), (3, 6, 3), "{:?}", line);
    assert!(num(&line, "steps") > 1000 && num(&line, "false") > 0 && num(&line, "work") > num(&line, "read_work") + 1000, "{:?}", line);
    // the work clock of the interrupted run holds the walk's ticks
    let ticks: u64 = stdout.lines().find_map(|l| l.strip_prefix("c workclock ")).and_then(|l| l.split_whitespace().find_map(|t| t.strip_prefix("ticks="))).and_then(|v| v.parse().ok()).expect("a work-clock line");
    assert!(ticks >= num(&line, "work"), "{} ticks on the clock, {:?}", ticks, line);
    assert!(!stdout.contains("s SATISFIABLE") && !stdout.contains("s UNSATISFIABLE"), "{}", stdout);
}

/// Whether this process runs without an address-space limit of its own.
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

/// The least limit in MB at which `run` exits with `code` (a search by
/// halving between 1 MB and 4 GB).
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

#[test]
fn under_memory_limits_no_run_is_lost_to_the_option() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("rel-room");
    // the formula and two unit clauses over variables numbered 300,000
    // higher: the step's tables per variable are megabytes
    let (vars, mut clauses) = context(3, 3, 4, true);
    clauses.push(vec![vars as i64 + 300_000]);
    clauses.push(vec![-(vars as i64 + 300_001)]);
    let vars = vars + 300_001;
    let cnf = fx.path("context-high.cnf");
    write(&cnf, vars, &clauses);
    let off: &[&str] = &["--freewalk=1"];
    let on: &[&str] = &["--freewalk=1", "--freewalkrel=1"];
    let free = solve(&cnf, on, true, None);
    check_model(&free.stdout, &clauses, vars, "no limit");
    assert_eq!(rel_line(&free.stdout)["status"], "found", "no limit: the step builds the model");
    let start = least_limit(&|bytes| solve(&cnf, off, true, Some(bytes)), 10, "the run without the option");
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let (mut mb, mut quiet) = (start.saturating_sub(4).max(1), 0);
    while quiet < 3 {
        assert!(mb < 4096, "still short of room at 4 GB: {:?}", seen);
        let (a, b) = (solve(&cnf, off, true, Some(mb << 20)), solve(&cnf, on, true, Some(mb << 20)));
        let here = format!("a real limit of {} MB", mb);
        mb += 1;
        if a.code != 10 {
            *seen.entry(format!("without the option no answer (exit {})", a.code)).or_default() += 1;
            quiet = 0;
            continue;
        }
        assert_eq!(b.code, 10, "{}: the run without the option answers, the run with it: exit {}; stderr:\n{}", here, b.code, b.stderr);
        check_model(&b.stdout, &clauses, vars, &here);
        let key = match line_of(&b.stdout, "c freewalkrel ").and_then(|l| l.get("status").cloned()) {
            Some(s) => format!("status {}", s),
            None => "no line".to_string(),
        };
        quiet = if key == "status found" { quiet + 1 } else { 0 };
        *seen.entry(key).or_default() += 1;
    }
    eprintln!("limits from {} to {} MB; outcomes {:?}", start.saturating_sub(4).max(1), mb - 1, seen);
    assert!(seen.keys().any(|k| k.starts_with("without the option no answer")), "the sweep began below the least limit: {:?}", seen);
    assert!(seen.len() >= 2, "the sweep met more than one outcome: {:?}", seen);
}
