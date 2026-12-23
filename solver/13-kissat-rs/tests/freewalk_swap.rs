//! Not in kissat: swap moves on two-way tables in the free-choice walk
//! (`freewalkswap`, on by default since 2026-12-23; src/freewalk.rs `read_tables` and
//! `apply_swap`; bead SAT-playground-d96.87; solver README "Swap moves in the
//! free-choice walk"). Off, the run is the run without the option. On, where
//! no table is read, the walk and the search are the ones without it, step
//! for step, with the work clock higher by the table reading's work exactly.
//! On a social golfer formula the walk reads a table a week, moves by swaps,
//! and the model it finds is answered and satisfies every input clause.
//! Short of memory the reading steps aside and the walk goes on without it.

mod common;

use common::{run, Fixture, Run};
use std::collections::BTreeMap;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

/// A social golfer formula as the 2023 table models write it (the unit
/// tests in src/freewalk.rs have the same generator): `g` groups of `p`
/// players for `w` weeks. Meetings q(week, pair), memberships y(week,
/// group, player), slots x(week, group, position, player); per week a slot
/// row "exactly one player" (a clause and its pairwise exclusions) and a
/// player column "at least one slot"; y is the OR of the player's slots in
/// the group, a player is in one group a week, two players in one group
/// meet, and a pair meets in one week at most.
fn golfer(g: usize, p: usize, w: usize) -> (usize, Vec<Vec<i64>>) {
    let n = g * p;
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).collect();
    let nq = w * pairs.len();
    let q = |wk: usize, a: usize, b: usize| (1 + wk * pairs.len() + pairs.iter().position(|&x| x == (a.min(b), a.max(b))).unwrap()) as i64;
    let y = |wk: usize, gr: usize, pl: usize| (nq + 1 + (gr * w + wk) * n + pl) as i64;
    let x = |wk: usize, gr: usize, pos: usize, pl: usize| (nq + w * g * n + 1 + ((pos * g + gr) * w + wk) * n + pl) as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for wk in 0..w {
        for gr in 0..g {
            for pos in 0..p {
                let lits: Vec<i64> = (0..n).map(|pl| x(wk, gr, pos, pl)).collect();
                cl.push(lits.clone());
                for i in 0..n {
                    for j in i + 1..n {
                        cl.push(vec![-lits[i], -lits[j]]);
                    }
                }
            }
            for pl in 0..n {
                let mut c = vec![-y(wk, gr, pl)];
                for pos in 0..p {
                    c.push(x(wk, gr, pos, pl));
                    cl.push(vec![-x(wk, gr, pos, pl), y(wk, gr, pl)]);
                }
                cl.push(c);
            }
            for &(a, b) in &pairs {
                cl.push(vec![-y(wk, gr, a), -y(wk, gr, b), q(wk, a, b)]);
            }
        }
        for pl in 0..n {
            cl.push((0..g).flat_map(|gr| (0..p).map(move |pos| (gr, pos))).map(|(gr, pos)| x(wk, gr, pos, pl)).collect());
            for g1 in 0..g {
                for g2 in g1 + 1..g {
                    cl.push(vec![-y(wk, g1, pl), -y(wk, g2, pl)]);
                }
            }
        }
    }
    for &(a, b) in &pairs {
        for w1 in 0..w {
            for w2 in w1 + 1..w {
                cl.push(vec![-q(w1, a, b), -q(w2, a, b)]);
            }
        }
    }
    (nq + w * g * n + w * g * p * n, cl)
}

/// Pigeonhole with n + 1 pigeons and n holes, each pigeon in exactly one hole
/// and at most one pigeon a hole (as in tests/freewalk.rs): groups and no
/// table (the holes have no "at least one" clause).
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

/// The `c freewalk` line's fields.
fn walk_line(stdout: &str) -> BTreeMap<String, String> {
    let line = stdout.lines().find(|l| l.starts_with("c freewalk ")).unwrap_or_else(|| panic!("no freewalk line in:\n{}", stdout));
    line.split_whitespace().filter_map(|kv| kv.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect()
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
fn solve(cnf: &Path, options: &[&str], stock: bool, address_space: Option<u64>) -> Outcome {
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

/// The same search: the status and every `-s` counter, and the work clock
/// line apart from the total ticks and W.
fn assert_same_search(a: &Run, b: &Run, what: &str) {
    assert_eq!(a.status, b.status, "{}: status differs", what);
    assert_eq!(a.stats, b.stats, "{}: -s counters differ", what);
    let strip = |w: &BTreeMap<String, u64>| -> BTreeMap<String, u64> { w.iter().filter(|(k, _)| k.as_str() != "ticks" && k.as_str() != "work").map(|(k, v)| (k.clone(), *v)).collect() };
    assert_eq!(strip(&a.workclock), strip(&b.workclock), "{}: work clock line differs", what);
}

/// The walk's own counters: equal when the walk took the same steps.
const WALK_FIELDS: &[&str] = &["status", "steps", "trials", "flips", "updates", "pushes", "best", "best_step", "start_false", "false", "units", "work", "groups", "free", "nodes", "constraints", "hash"];

/// The walk's line without its wall times.
fn walk_fields(stdout: &str) -> BTreeMap<String, String> {
    walk_line(stdout).into_iter().filter(|(k, _)| !k.ends_with("_ms") && !k.ends_with("_us")).collect()
}

/// With the option off (the stock list these tests run on gives the 0), the
/// walk's line carries none of the option's fields. (That the build with the option off is the build before
/// it is shown by `tools/as_baseline.py`, old binary against new, every exact
/// field: `log/swapwalk-2026-12-21/asb/`; a test of one binary cannot.)
#[test]
fn off_the_walk_line_has_no_field_of_the_option() {
    let fx = Fixture::new("swap-off");
    let (vars, clauses) = golfer(3, 3, 4);
    let cnf = fx.path("golfer.cnf");
    write(&cnf, vars, &clauses);
    let none = run(&cnf, &["--freewalk=1"], &[]);
    let off = run(&cnf, &["--freewalk=1", "--freewalkswap=0"], &[]);
    common::assert_same_trajectory(&none, &off, "freewalkswap=0 v the stock list");
    assert_eq!(walk_fields(&none.stdout), walk_fields(&off.stdout));
    // and the walk's line has no field of the option
    let line = walk_line(&off.stdout);
    assert!(!line.contains_key("tables") && !line.contains_key("swaps"), "{:?}", line);
}

#[test]
fn the_swap_moves_are_on_by_default() {
    // (since 2026-12-23, the owner's call after the run of the five steps on
    // the three tracks; bead SAT-playground-d96.105)  The binary's defaults
    // without the cutting-planes pass, which comes before the walk and finds
    // a model of a toy this small: the walk reads a table a week, moves by
    // swaps and answers the golfer formula, step for step the run that is
    // given --freewalkswap=1; with the 0 the walk's line has no field of the
    // option.
    let fx = Fixture::new("swap-default");
    let (vars, clauses) = golfer(3, 3, 4);
    let cnf = fx.path("golfer.cnf");
    write(&cnf, vars, &clauses);
    let plain = solve(&cnf, &["--structplanes=0"], false, None);
    check_model(&plain.stdout, &clauses, vars, "no option");
    let line = walk_line(&plain.stdout);
    assert_eq!((line["status"].as_str(), num(&line, "tables")), ("found", 4), "{:?}", line);
    assert!(num(&line, "swaps") > 0, "{:?}", line);
    let given = solve(&cnf, &["--structplanes=0", "--freewalkswap=1"], false, None);
    assert_eq!(walk_fields(&plain.stdout), walk_fields(&given.stdout), "no option v --freewalkswap=1");
    let work = |o: &Outcome| o.stdout.lines().rev().find(|l| l.starts_with("c workclock ")).map(str::to_string);
    assert!(work(&plain).is_some());
    assert_eq!(work(&plain), work(&given), "the work clock");
    let zero = solve(&cnf, &["--structplanes=0", "--freewalkswap=0"], false, None);
    check_model(&zero.stdout, &clauses, vars, "--freewalkswap=0");
    let line = walk_line(&zero.stdout);
    assert!(!line.contains_key("tables") && !line.contains_key("swaps"), "{:?}", line);
}

#[test]
fn without_a_table_the_walk_and_the_search_are_the_ones_without_it() {
    let fx = Fixture::new("swap-no-table");
    // pigeons in groups: the walk runs (the broad test), and no table is read
    let (vars, clauses) = php_groups(8);
    let cnf = fx.path("php.cnf");
    write(&cnf, vars, &clauses);
    let base = ["--freewalk=1", "--freewalktest=3", "--freewalkticks=2000"];
    let off = run(&cnf, &base, &[]);
    let mut with: Vec<&str> = base.to_vec();
    with.push("--freewalkswap=1");
    let on = run(&cnf, &with, &[]);
    assert_eq!(off.status, "UNSATISFIABLE");
    assert_same_search(&off, &on, "pigeons in groups");
    let (a, b) = (walk_line(&off.stdout), walk_line(&on.stdout));
    for k in WALK_FIELDS {
        assert_eq!(a[*k], b[*k], "{} differs", k);
    }
    assert_eq!((num(&b, "tables"), num(&b, "table_read"), num(&b, "swap_trials"), num(&b, "swaps")), (0, 1, 0, 0));
    // the work clock is higher by the table reading's work exactly
    let reading = num(&b, "build_work") - num(&a, "build_work");
    assert!(reading > 0, "the reading has a cost");
    assert_eq!(on.workclock["ticks"] - off.workclock["ticks"], reading, "the ticks differ by the reading's work");
    // random 3-SAT: every test turns it down before the walk is built, so the
    // reading must not run at all: every field equal, the work clock too
    let cnf = fx.path("random.cnf");
    common::random_3sat(200, 4.26, 7, &cnf);
    let off = run(&cnf, &["--freewalk=1"], &[]);
    let on = run(&cnf, &["--freewalk=1", "--freewalkswap=1"], &[]);
    common::assert_same_trajectory(&off, &on, "declined");
    assert_eq!(walk_fields(&off.stdout), walk_fields(&on.stdout), "declined: nothing is read");
}

#[test]
fn in_turns_and_rephase_slots_the_search_is_the_same_and_the_walk_takes_the_same_steps() {
    // pigeons in groups, no table. In turns (placement 2) and rephase slots
    // (3) the walk is owed a share of the work clock; the share is counted
    // on the work clock less the table reading's work (`share_clock`; Codex
    // review round 2: counted on the whole clock, the turns came due at other
    // points and the walk took 397 steps in place of 402). So the search is
    // the search without the option, the walk takes the same steps, and the
    // ticks differ by the reading's work exactly, with a step limit or not
    let fx = Fixture::new("swap-turns");
    let (vars, clauses) = php_groups(8);
    let cnf = fx.path("php.cnf");
    write(&cnf, vars, &clauses);
    let early: &[&str] = &["--rephaseinit=10", "--rephaseint=10", "--stable=2"];
    for (what, placement) in [("turns", vec!["--freewalk=2", "--freewalkturn=100"]), ("turns of 1,000 ticks", vec!["--freewalk=2", "--freewalkturn=1"]), ("rephase slots", vec!["--freewalk=3"])] {
        for steps in [None, Some("--freewalksteps=150")] {
            let mut base: Vec<&str> = early.to_vec();
            base.extend(placement.iter().copied());
            base.extend(["--freewalktest=3", "--freewalkshare=250"]);
            base.extend(steps);
            let off = run(&cnf, &base, &[]);
            let mut with = base.clone();
            with.push("--freewalkswap=1");
            let on = run(&cnf, &with, &[]);
            let here = format!("{} {:?}", what, steps);
            assert_eq!(off.status, "UNSATISFIABLE", "{}", here);
            assert_same_search(&off, &on, &here);
            let (a, b) = (walk_line(&off.stdout), walk_line(&on.stdout));
            assert_eq!(num(&b, "tables"), 0, "{}", here);
            assert!(num(&a, "steps") > 0, "{}: the walk ran", here);
            if steps.is_some() {
                assert_eq!(num(&a, "steps"), 150, "{}: the step limit", here);
            }
            for k in WALK_FIELDS.iter().chain(["runs"].iter()) {
                assert_eq!(a[*k], b[*k], "{}: {} differs", here, k);
            }
            let reading = num(&b, "build_work") - num(&a, "build_work");
            assert_eq!(reading, num(&b, "table_work"), "{}: the build is ahead by the reading's work", here);
            assert_eq!(on.workclock["ticks"] - off.workclock["ticks"], reading, "{}: the ticks differ by the reading's work", here);
        }
    }
}

#[test]
fn the_walk_with_swaps_answers_a_golfer_formula() {
    let fx = Fixture::new("swap-golfer");
    for (g, p, w) in [(3, 3, 4), (4, 2, 7)] {
        let (vars, clauses) = golfer(g, p, w);
        let cnf = fx.path(&format!("golfer-{g}-{p}-{w}.cnf"));
        write(&cnf, vars, &clauses);
        let what = format!("{g}-{p}-{w}");
        // the walk alone in the stage (the stock path, the walk on with its defaults)
        let o = solve(&cnf, &["--freewalk=1", "--freewalkswap=1"], true, None);
        check_model(&o.stdout, &clauses, vars, &what);
        let line = walk_line(&o.stdout);
        assert_eq!((line["test"].as_str(), line["status"].as_str()), ("strict", "found"), "{}: {:?}", what, line);
        assert_eq!((num(&line, "tables"), num(&line, "table_rows")), (w as u64, (w * g * p) as u64), "{}", what);
        assert!(num(&line, "swaps") > 0, "{}", what);
        // with every shipped default on as well
        let o = solve(&cnf, &["--freewalkswap=1"], false, None);
        check_model(&o.stdout, &clauses, vars, &format!("{} (shipped)", what));
    }
}

#[test]
fn a_walk_that_read_a_table_takes_the_budget_of_its_own() {
    // two groups of three for two weeks: no schedule exists (a week-2 group
    // would need three players from three different week-1 groups), so the
    // walk always runs to its budget, and the search refutes the formula
    let fx = Fixture::new("swap-budget");
    let (vars, clauses) = golfer(2, 3, 2);
    let cnf = fx.path("golfer-2-3-2.cnf");
    write(&cnf, vars, &clauses);
    let work = |opts: &[&str]| -> (u64, BTreeMap<String, String>, String) {
        let mut all = vec!["--freewalk=1"];
        all.extend_from_slice(opts);
        let r = run(&cnf, &all, &[]);
        let line = walk_line(&r.stdout);
        (num(&line, "work"), line, r.status)
    };
    // tables read: the budget of its own (1,000 ticks), not freewalkticks (3,000)
    let (w, line, status) = work(&["--freewalkswap=1", "--freewalkswapticks=1", "--freewalkticks=3"]);
    assert_eq!((num(&line, "tables"), line["status"].as_str(), status.as_str()), (2, "walked", "UNSATISFIABLE"));
    assert!(w >= 1_000 && w < 2_000, "the walk stops at its own budget ({w})");
    // 0: freewalkticks, as any walk
    let (w, _, _) = work(&["--freewalkswap=1", "--freewalkswapticks=0", "--freewalkticks=3"]);
    assert!(w >= 3_000 && w < 4_000, "freewalkticks ({w})");
    // without swap moves no table is read, and the setting is not used
    let (w, line, _) = work(&["--freewalkswapticks=1", "--freewalkticks=3"]);
    assert!(!line.contains_key("tables"));
    assert!(w >= 3_000 && w < 4_000, "freewalkticks without the option ({w})");
}

/// True when this process has no address-space limit of its own (the sweep
/// below sets one for the solver).
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

/// The least real limit, in megabytes, under which `run` gives the exit
/// code `code`, by bisection up to 4 GB.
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

/// The formula under real address-space limits a megabyte apart, from below
/// the least under which the solver answers until the walk has read its
/// tables three limits in a row: wherever the run without the option
/// answers, the run with it answers too (the model checked), and the walk
/// does what the walk without the option does (`status` equal: no walk where
/// the stage had no room for the reading, found where it had). The table
/// reading's own question cannot be refused here: the stage asks for a
/// quarter of the limit on top of the reading's tables, and the walk's
/// tables of the swap moves are a few bytes a variable and a member (the
/// unit test `without_room_for_its_tables_the_walk_is_the_walk_without_them`
/// takes the refused path). So the sweep meets two outcomes (no walk in
/// either run; tables read and a model found), the first at most limits: it
/// shows that no run is lost to the option, not the refused path.
#[test]
fn under_memory_limits_no_run_is_lost_to_the_option() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("swap-room");
    // the golfer formula and one more clause over two variables numbered
    // 300,000 higher: the tables per variable are megabytes
    let (vars, mut clauses) = golfer(3, 3, 4);
    clauses.push(vec![vars as i64 + 300_000, vars as i64 + 300_001]);
    let vars = vars + 300_001;
    let cnf = fx.path("golfer-high.cnf");
    write(&cnf, vars, &clauses);
    // the two free variables need the broad test
    let off: &[&str] = &["--freewalk=1", "--freewalktest=3"];
    let on: &[&str] = &["--freewalk=1", "--freewalktest=3", "--freewalkswap=1"];
    let free = solve(&cnf, on, true, None);
    check_model(&free.stdout, &clauses, vars, "no limit");
    assert_eq!(num(&walk_line(&free.stdout), "tables"), 4, "no limit: the tables are read");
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
        let (la, lb) = (walk_line(&a.stdout), walk_line(&b.stdout));
        assert_eq!(la.get("status"), lb.get("status"), "{}: the walk does what it does without the option", here);
        let key = match (lb.get("status").map(|s| s.as_str()), lb.get("tables").map(|s| s.as_str())) {
            (Some("found"), Some("4")) => "found, the tables read".to_string(),
            (s, t) => format!("status {:?}, tables {:?}", s, t),
        };
        quiet = if key == "found, the tables read" { quiet + 1 } else { 0 };
        *seen.entry(key).or_default() += 1;
    }
    eprintln!("limits from {} to {} MB; outcomes {:?}", start.saturating_sub(4).max(1), mb - 1, seen);
    assert!(seen.keys().any(|k| k.starts_with("without the option no answer")), "the sweep began below the least limit: {:?}", seen);
    assert!(seen.len() >= 2, "the sweep met more than one outcome: {:?}", seen);
}
