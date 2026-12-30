// Memory room for every simplification step (src/room.rs; bead qu3.4).
//
// The owner's rule: a run never dies on memory in variable elimination or in
// any other simplification step.  A step notices that memory is short, drops
// out, and the search goes on; or it does something that comes to the same.
//
// How the solver does it (src/room.rs has the long version):
//   - a store that is full and cannot double takes a sixteenth more, or only
//     what is needed now, out of a reserve (a sixteenth of the limit);
//   - a step that can be dropped is told to stop as soon as a store took from
//     the reserve, winds down the way it does at a time limit, and stays off;
//   - a step asks for the room of its own tables before it starts and is
//     skipped when there is none;
//   - elimination first sweeps out the clauses it has removed already, and
//     stops only when that frees little.
//
// The formulas here keep the steps busy:
//   - `split`: variables that elimination removes at a cost.  Each sits in
//     two clauses with it and two with its negation, the rest of each clause
//     20 literals over 400 other variables.  Removing one replaces its four
//     clauses by four of twice the length, and the four stay in the clause
//     store as garbage until the round is over.  This is the 30 GB death of
//     `pj2002_k500` in small: there 92% of an 8 GiB clause store was garbage
//     when it asked for 16;
//   - `mixed`: AND gates with twins (congruence, sweeping, substitution),
//     chains of implications with shortcuts (backbone, transitive
//     reduction), groups of which at most one may be true, written pair by
//     pair (factoring, which adds variables), the split part and a random
//     3-SAT part of its own, so that the search has conflicts and learned
//     clauses (vivification, the clean-up of learned clauses, the walk).
// All are satisfiable; every answer's model is checked against the clauses.
//
// What is checked:
//   - far from any limit the run is the old one, step for step, and prints
//     no line about room;
//   - under real address-space limits a megabyte apart, from far too little
//     to all the room the run wants, a run either answers (the model holds)
//     or it dies while no step is running: the line the allocator prints
//     when it has nothing to give names the step, and it is never one;
//   - from an eighth above the least the run needs with the steps off, the
//     run with the steps on answers at every limit: no step costs a run its
//     life;
//   - elimination under a limit that is too small for kissat's doubling
//     sweeps its garbage out and removes every variable all the same; under
//     a smaller one it is cut short, the run answers, and the exit line says
//     so.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

use common::{assert_same_trajectory, run, solver_bin, Fixture};

/// A deterministic stream of numbers below a bound.
struct Draw(u64);

impl Draw {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % bound
    }
    fn sign(&mut self) -> i64 {
        if self.below(2) == 0 {
            1
        } else {
            -1
        }
    }
}

struct Formula {
    vars: usize,
    clauses: Vec<Vec<i64>>,
    /// The formula has no model (the run without a limit says so, and the
    /// runs under limits must agree).
    unsatisfiable: bool,
}

impl Formula {
    fn new() -> Formula {
        Formula {
            vars: 0,
            clauses: Vec::new(),
            unsatisfiable: false,
        }
    }

    fn fresh(&mut self) -> i64 {
        self.vars += 1;
        self.vars as i64
    }

    fn write(&self, path: &Path) {
        let mut text = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                text.push_str(&l.to_string());
                text.push(' ');
            }
            text.push_str("0\n");
        }
        std::fs::write(path, text).unwrap();
    }

    /// `count` variables that elimination removes at a cost (see the top).
    fn split(&mut self, count: usize, length: usize, anchors: usize, draw: &mut Draw) {
        let first = self.vars as i64 + 1;
        self.vars += anchors;
        let mut pool: Vec<i64> = (first..first + anchors as i64).collect();
        for _ in 0..count {
            let x = self.fresh();
            // 4 * length different anchor variables, in random order
            for k in 0..4 * length {
                let j = k + draw.below(anchors - k);
                pool.swap(k, j);
            }
            for k in 0..4 {
                let mut clause = vec![if k < 2 { x } else { -x }];
                for &a in &pool[k * length..(k + 1) * length] {
                    clause.push(a * draw.sign());
                }
                self.clauses.push(clause);
            }
        }
    }

    /// A random 3-SAT part over `count` variables of its own.
    fn core(&mut self, count: usize, clauses: usize, draw: &mut Draw) {
        let first = self.vars as i64 + 1;
        self.vars += count;
        for _ in 0..clauses {
            let mut c: Vec<i64> = Vec::new();
            while c.len() < 3 {
                let v = first + draw.below(count) as i64;
                if !c.iter().any(|&l: &i64| l.abs() == v) {
                    c.push(v * draw.sign());
                }
            }
            self.clauses.push(c);
        }
    }

    /// `gates` AND gates over two earlier variables each, every tenth twice.
    fn gates(&mut self, inputs: usize, gates: usize, draw: &mut Draw) {
        let first = self.vars + 1;
        self.vars += inputs;
        for k in 0..gates {
            let span = self.vars - first + 1;
            let a = (first + draw.below(span)) as i64;
            let mut b = (first + draw.below(span)) as i64;
            while b == a {
                b = (first + draw.below(span)) as i64;
            }
            for _ in 0..if k % 10 == 0 { 2 } else { 1 } {
                let g = self.fresh();
                self.clauses.push(vec![-g, a]);
                self.clauses.push(vec![-g, b]);
                self.clauses.push(vec![g, -a, -b]);
            }
        }
    }

    /// `chains` chains of `length` implications, with a shortcut over every
    /// third link.
    fn chains(&mut self, chains: usize, length: usize) {
        for _ in 0..chains {
            let first = self.vars as i64 + 1;
            self.vars += length;
            for i in 0..length as i64 - 1 {
                self.clauses.push(vec![-(first + i), first + i + 1]);
                if i % 3 == 0 && i + 2 < length as i64 {
                    self.clauses.push(vec![-(first + i), first + i + 2]);
                }
            }
        }
    }

    /// `groups` groups of `size` variables of which at most one is true,
    /// pair by pair, and at least one.
    fn at_most_ones(&mut self, groups: usize, size: usize) {
        for _ in 0..groups {
            let first = self.vars as i64 + 1;
            self.vars += size;
            let members: Vec<i64> = (first..first + size as i64).collect();
            for i in 0..size {
                for j in i + 1..size {
                    self.clauses.push(vec![-members[i], -members[j]]);
                }
            }
            self.clauses.push(members);
        }
    }
}

/// The formula that is all elimination.
fn split_formula() -> Formula {
    let mut draw = Draw(0x1234_5678_9ABC_DEF1);
    let mut f = Formula::new();
    f.split(20_000, 20, 400, &mut draw);
    f.core(120, 456, &mut draw);
    f
}

/// The formula with something for every step.
fn mixed_formula() -> Formula {
    let mut draw = Draw(0x0F1E_2D3C_4B5A_6978);
    let mut f = Formula::new();
    f.gates(500, 30_000, &mut draw);
    f.chains(200, 60);
    f.at_most_ones(300, 24);
    f.split(6_000, 20, 400, &mut draw);
    f.core(150, 600, &mut draw);
    f
}

/// The options that bring every step in at the first conflict.
const EAGER: &[&str] = &["--lucky=0", "--eliminateinit=0", "--probeinit=0"];
/// The same run with the steps that can be dropped off.
const STEPS_OFF: &[&str] = &["--lucky=0", "--eliminate=0", "--probe=0", "--preprocess=0", "--rephase=0", "--reorder=0"];

struct Outcome {
    stdout: String,
    stderr: String,
    /// The exit code; -1 when a signal ended the process (an abort).
    code: i32,
}

/// Run on the stock path with a model printed and counters, and an optional
/// real address-space limit (in bytes).  With "--shipped" as the first
/// option the run has the binary's own defaults: the passes of our own
/// before the search, the engines and the control split are on.
fn solve(cnf: &Path, options: &[&str], address_space: Option<u64>) -> Outcome {
    let mut cmd = Command::new(solver_bin());
    let options = if options.first() == Some(&"--shipped") {
        &options[1..]
    } else {
        cmd.args(common::STOCK_PATH);
        options
    };
    cmd.arg("-s").args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if let Some(bytes) = address_space {
        unsafe {
            cmd.pre_exec(move || {
                let r = libc::rlimit {
                    rlim_cur: bytes as libc::rlim_t,
                    rlim_max: bytes as libc::rlim_t,
                };
                if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                    return Err(std::io::Error::last_os_error());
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

/// The run answered "satisfiable" and its model satisfies every clause.
fn assert_model(o: &Outcome, f: &Formula, what: &str) {
    assert_eq!(o.code, 10, "{}: exit code; stderr:\n{}", what, o.stderr);
    assert!(o.stdout.lines().any(|l| l == "s SATISFIABLE"), "{}: no SATISFIABLE line", what);
    let mut truth = vec![0i8; f.vars + 1];
    for l in o.stdout.lines().filter_map(|l| l.strip_prefix("v ")) {
        for t in l.split_whitespace() {
            let x: i64 = t.parse().unwrap();
            if x != 0 && x.unsigned_abs() as usize <= f.vars {
                truth[x.unsigned_abs() as usize] = if x > 0 { 1 } else { -1 };
            }
        }
    }
    for c in &f.clauses {
        assert!(
            c.iter().any(|&y| truth[y.unsigned_abs() as usize] == if y > 0 { 1 } else { -1 }),
            "{}: the model leaves the clause {:?} false",
            what,
            c
        );
    }
}

/// The exit line about the steps: which were cut short, which were not
/// started, how often elimination swept, how often a store grew by less
/// than a doubling.
#[derive(Default, Debug)]
struct Steps {
    stopped: BTreeMap<String, u32>,
    skipped: BTreeMap<String, u32>,
    swept: u32,
    gentle: u64,
}

fn steps_line(stdout: &str) -> Option<Steps> {
    let line = stdout.lines().find_map(|l| l.strip_prefix("c room-steps "))?;
    let mut steps = Steps::default();
    let list = |text: &str| -> BTreeMap<String, u32> {
        let mut map = BTreeMap::new();
        if text != "-" {
            for item in text.split(',') {
                let (name, count) = item.split_once(':').expect("name:count");
                map.insert(name.to_string(), count.parse().unwrap());
            }
        }
        map
    };
    for token in line.split_whitespace() {
        let (key, value) = token.split_once('=').expect("key=value");
        match key {
            "stopped" => steps.stopped = list(value),
            "skipped" => steps.skipped = list(value),
            "swept" => steps.swept = value.parse().unwrap(),
            "gentle" => steps.gentle = value.parse().unwrap(),
            _ => panic!("unknown field in: c room-steps {}", line),
        }
    }
    Some(steps)
}

/// The `-s` counter of that name.
fn counter(stdout: &str, name: &str) -> u64 {
    let head = format!("c {}:", name);
    stdout
        .lines()
        .find(|l| l.starts_with(&head))
        .and_then(|l| l.split_whitespace().nth(2))
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| panic!("no counter {}", name))
}

/// How a run under a limit ended.
enum End {
    /// With an answer.
    Answered,
    /// On an allocation that failed while this step ran ("none": while the
    /// formula was read, or in the search).
    Died(String),
}

/// An answer's model is checked.  A death must be the allocator's: its line
/// names the step that ran.
fn how_it_ended(o: &Outcome, f: &Formula, what: &str) -> End {
    if o.code == 10 {
        assert!(!f.unsatisfiable, "{}: a model for a formula that has none", what);
        assert_model(o, f, what);
        return End::Answered;
    }
    if o.code == 20 && f.unsatisfiable {
        assert!(o.stdout.lines().any(|l| l == "s UNSATISFIABLE"), "{}: no UNSATISFIABLE line", what);
        return End::Answered;
    }
    assert_eq!(o.code, -1, "{}: neither an answer nor an abort; stdout tail:\n{}\nstderr:\n{}", what, tail(&o.stdout), o.stderr);
    assert!(o.stderr.contains("memory allocation of"), "{}: an abort that is no failed allocation:\n{}", what, o.stderr);
    let step = o
        .stdout
        .lines()
        .rev()
        .find_map(|l| l.strip_prefix("c room-failed step="))
        .unwrap_or_else(|| panic!("{}: died without the allocator's line; stderr:\n{}", what, o.stderr));
    End::Died(step.split_whitespace().next().unwrap().to_string())
}

fn tail(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(12)..].join("\n")
}

/// The process has no address-space limit of its own.
fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

const MB: u64 = 1 << 20;

/// The least real limit (megabytes) under which the run with `options`
/// answers, by bisection.
fn least_limit(cnf: &Path, f: &Formula, options: &[&str], what: &str) -> u64 {
    least_limit_by(cnf, f, options, MB, what) / MB
}

/// `least_limit` in bytes, to within `step` bytes.
fn least_limit_by(cnf: &Path, f: &Formula, options: &[&str], step: u64, what: &str) -> u64 {
    let right = if f.unsatisfiable { 20 } else { 10 };
    let answers = |units: u64| solve(cnf, options, Some(units * step)).code == right;
    let (mut low, mut high) = (MB / step, 4096 * MB / step);
    assert!(!answers(low), "{}: answers under 1 MB", what);
    let o = solve(cnf, options, Some(high * step));
    assert!(matches!(how_it_ended(&o, f, what), End::Answered), "{}: no answer under 4 GB", what);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if answers(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    high * step
}

/// The least real limit (megabytes) under which the solver starts at all
/// and answers a formula of one clause.  Below it the process ends before
/// it runs a line of ours (the loader has no room for the program).
fn least_limit_to_start(fx: &Fixture) -> u64 {
    let cnf = fx.path("one.cnf");
    std::fs::write(&cnf, "p cnf 1 1\n1 0\n").unwrap();
    let starts = |mb: u64| solve(&cnf, &[], Some(mb * MB)).code == 10;
    let (mut low, mut high) = (1u64, 256u64);
    assert!(starts(high), "the solver starts under 256 MB");
    while high - low > 1 {
        let mid = (low + high) / 2;
        if starts(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    high
}

/// Every real limit from `from` megabytes up, a megabyte apart, until the
/// run has had all the room it wants at three limits in a row (no line
/// about room at all).  Returns what the steps lines said, by limit.
fn sweep(cnf: &Path, f: &Formula, options: &[&str], from: u64, must_answer_from: u64, what: &str) -> BTreeMap<u64, Steps> {
    sweep_by(cnf, f, options, from * MB, must_answer_from * MB, MB, what)
        .into_iter()
        .map(|(bytes, steps)| (bytes / MB, steps))
        .collect()
}

/// `sweep` with limits in bytes, `step` bytes apart.
fn sweep_by(cnf: &Path, f: &Formula, options: &[&str], from: u64, must_answer_from: u64, step: u64, what: &str) -> BTreeMap<u64, Steps> {
    sweep_range(cnf, f, options, from, u64::MAX, must_answer_from, step, what)
}

/// Every limit from `from` to `to` bytes, `step` apart, with no limit from
/// which the run must answer: a death while no step runs is allowed at any
/// of them.
fn sweep_until(cnf: &Path, f: &Formula, options: &[&str], from: u64, to: u64, step: u64, what: &str) -> BTreeMap<u64, Steps> {
    sweep_range(cnf, f, options, from, to, u64::MAX, step, what)
}

#[allow(clippy::too_many_arguments)]
fn sweep_range(cnf: &Path, f: &Formula, options: &[&str], from: u64, to: u64, must_answer_from: u64, step: u64, what: &str) -> BTreeMap<u64, Steps> {
    let mut seen: BTreeMap<u64, Steps> = BTreeMap::new();
    let mut quiet = 0;
    let mut bytes = from;
    while quiet < 3 && bytes <= to {
        assert!(bytes < 4096 * MB, "{}: still short of room at 4 GB", what);
        let o = solve(cnf, options, Some(bytes));
        let here = format!("{} under {} KB", what, bytes >> 10);
        match how_it_ended(&o, f, &here) {
            End::Answered => {}
            End::Died(name) => {
                assert_eq!(name, "none", "{}: died in a step:\n{}\n{}", here, tail(&o.stdout), o.stderr);
                assert!(bytes < must_answer_from, "{}: died, and the run with the steps off lives from {} KB:\n{}", here, (must_answer_from / 9 * 8) >> 10, o.stderr);
            }
        }
        let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room") || l.contains("status=short-of-room"));
        quiet = if room || (o.code != 10 && o.code != 20) { 0 } else { quiet + 1 };
        if let Some(steps) = steps_line(&o.stdout) {
            seen.insert(bytes, steps);
        }
        bytes += step;
    }
    // for a reader of the test's output (`cargo test -- --nocapture`)
    let mut stopped: BTreeMap<String, u32> = BTreeMap::new();
    let mut skipped: BTreeMap<String, u32> = BTreeMap::new();
    for s in seen.values() {
        for name in s.stopped.keys() {
            *stopped.entry(name.clone()).or_default() += 1;
        }
        for name in s.skipped.keys() {
            *skipped.entry(name.clone()).or_default() += 1;
        }
    }
    eprintln!(
        "{}: limits {} to {} KB, {} KB apart, the steps off need {} KB; a line about steps at {} limits; limits where a step was cut short {:?}, not started {:?}; swept at {}, a store grew by less than a doubling at {}",
        what,
        from >> 10,
        (bytes - step) >> 10,
        step >> 10,
        (must_answer_from / 9 * 8) >> 10,
        seen.len(),
        stopped,
        skipped,
        seen.values().filter(|s| s.swept > 0).count(),
        seen.values().filter(|s| s.gentle > 0).count()
    );
    seen
}

#[test]
fn far_from_a_limit_the_run_is_the_old_one() {
    let fx = Fixture::new("room-steps-far");
    let cnf = fx.path("mixed.cnf");
    mixed_formula().write(&cnf);
    let plain = run(&cnf, EAGER, &[]);
    let mut told: Vec<&str> = EAGER.to_vec();
    told.push("--memlimit=1000000");
    let roomy = run(&cnf, &told, &[]);
    assert_eq!(plain.status, "SATISFIABLE");
    for name in ["eliminated", "vivified", "substituted"] {
        assert!(plain.stats.get(name).copied().unwrap_or(0) > 0, "the formula keeps the steps busy: {} = {:?}", name, plain.stats.get(name));
    }
    assert_same_trajectory(&plain, &roomy, "a limit far away");
    for r in [&plain, &roomy] {
        assert!(!r.stdout.lines().any(|l| l.starts_with("c room")), "no line about room when nothing was short");
    }
}

#[test]
fn elimination_sweeps_its_garbage_out_before_it_gives_up() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-sweep");
    let cnf = fx.path("split.cnf");
    let f = split_formula();
    f.write(&cnf);
    let options: Vec<&str> = EAGER.to_vec();

    let free = solve(&cnf, &options, None);
    assert_model(&free, &f, "no limit");
    let all = counter(&free.stdout, "eliminated");
    assert!(all >= 20_000, "every split variable goes: {}", all);
    assert!(steps_line(&free.stdout).is_none(), "no limit, no line");

    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "elimination");

    // somewhere a store could not double, the round swept its garbage out,
    // and elimination removed every variable all the same
    let finished: Vec<u64> = seen
        .iter()
        .filter(|(_, s)| s.swept > 0 && !s.stopped.contains_key("eliminate"))
        .map(|(&mb, _)| mb)
        .collect();
    assert!(!finished.is_empty(), "no limit where the sweep let elimination finish: {:?}", seen);
    for &mb in &finished {
        let o = solve(&cnf, &options, Some(mb * MB));
        if steps_line(&o.stdout).map_or(false, |s| s.swept > 0 && s.stopped.is_empty() && s.skipped.is_empty()) {
            assert_eq!(counter(&o.stdout, "eliminated"), all, "under {} MB the sweep made room and every variable went", mb);
        }
    }
    // and somewhere it was cut short, the run answered, and the line says so
    let cut: Vec<u64> = seen.iter().filter(|(_, s)| s.stopped.contains_key("eliminate")).map(|(&mb, _)| mb).collect();
    assert!(!cut.is_empty(), "no limit where elimination was cut short: {:?}", seen);
    for s in seen.values() {
        assert!(s.stopped.values().all(|&n| n == 1), "a step that was cut short stays off: {:?}", s);
    }
}

#[test]
fn no_step_costs_a_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-life");
    let cnf = fx.path("mixed.cnf");
    let f = mixed_formula();
    f.write(&cnf);
    let options: Vec<&str> = EAGER.to_vec();
    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "every step");
    // the sweep met the steps: each of these was cut short or not started
    // under some limit
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.stopped.keys().cloned());
        met.extend(s.skipped.keys().cloned());
    }
    for name in ["eliminate", "vivify", "sweep", "substitute", "factor"] {
        assert!(met.contains(name), "no limit touched {}: {:?}", name, met);
    }
}

#[test]
fn the_passes_of_our_own_cost_no_run_its_life_either() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // the binary's own defaults: the passes before the search, the engines
    // and the control split are on, and each asks before it takes memory
    let fx = Fixture::new("room-steps-shipped");
    let cnf = fx.path("mixed.cnf");
    let f = mixed_formula();
    f.write(&cnf);
    let mut options: Vec<&str> = vec!["--shipped"];
    options.extend_from_slice(EAGER);
    let mut off: Vec<&str> = vec!["--shipped", "--structsym=0", "--structparity=0", "--structcount=0", "--structarith=0", "--structsort=0", "--structdiv=0", "--structdd=0", "--structpoints=0", "--gauss=0", "--card=0", "--freewalk=0", "--ctlsplit=0", "--structpair=0", "--structmatch=0", "--structplanes=0", "--structenum=0", "--structenumwide=0", "--gausssubsumed=0", "--structparts=0", "--structexcl=0", "--factortwin=0", "--structpartscut=0", "--freewalkswap=0", "--carddemandcover=0", "--structrelax=0", "--structtensor=0", "--structpartsequiv=0", "--freewalkrel=0", "--structdouble=0", "--structmatchtight=0", "--structmatchlift=0", "--structcancel=0", "--structexclclique=0"];
    off.extend_from_slice(STEPS_OFF);
    let floor = least_limit(&cnf, &f, &off, "everything off");
    let start = least_limit_to_start(&fx);
    let free = solve(&cnf, &options, None);
    assert_model(&free, &f, "no limit");
    assert!(!free.stdout.contains("status=no-room"), "no limit, no pass without room");
    let mut without_room = 0;
    let mut mb = start;
    let mut quiet = 0;
    while quiet < 3 {
        assert!(mb < 4096, "still short of room at 4 GB");
        let o = solve(&cnf, &options, Some(mb * MB));
        let here = format!("the shipped defaults under {} MB", mb);
        match how_it_ended(&o, &f, &here) {
            End::Answered => {}
            End::Died(name) => {
                assert_eq!(name, "none", "{}: died in a step:\n{}\n{}", here, tail(&o.stdout), o.stderr);
                assert!(mb < floor + floor / 8 + 1, "{}: died, and the run with everything off lives from {} MB:\n{}", here, floor, o.stderr);
            }
        }
        let no_room = o.stdout.contains("status=no-room") || o.stdout.contains("status=short-of-room");
        without_room += no_room as u32;
        let room = no_room || o.stdout.lines().any(|l| l.starts_with("c room"));
        quiet = if room || o.code != 10 { 0 } else { quiet + 1 };
        mb += 1;
    }
    eprintln!("the shipped defaults: limits {} to {} MB, everything off needs {} MB; a pass of our own stood aside at {} limits", start, mb - 1, floor, without_room);
    assert!(without_room > 0, "no limit where a pass of our own stood aside for lack of room");
}

/// A formula the search has to work on: random 3-SAT near the threshold.
/// Learned clauses, their clean-up, restarts, reordering, the walk.
fn hard_formula() -> Formula {
    let mut draw = Draw(0x5DEE_CE66_D1CE_4E5B);
    let mut f = Formula::new();
    f.core(230, 980, &mut draw);
    f
}

#[test]
fn the_search_keeps_house_without_room_for_its_tables() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // The search's own housekeeping cannot be dropped, but each part can do
    // without its table: this run is small, so the limits are 64 KB apart,
    // from the least under which it answers.
    let fx = Fixture::new("room-steps-house");
    let cnf = fx.path("hard.cnf");
    let mut f = hard_formula();
    f.write(&cnf);
    let options = ["--lucky=0"];
    let free = solve(&cnf, &options, None);
    assert!(free.code == 10 || free.code == 20, "an answer without a limit: {}", free.code);
    f.unsatisfiable = free.code == 20;
    assert!(counter(&free.stdout, "conflicts") > 5_000, "the search works: {} conflicts", counter(&free.stdout, "conflicts"));
    assert!(counter(&free.stdout, "reductions") > 2, "and cleans up: {} reductions", counter(&free.stdout, "reductions"));
    let step = 64 << 10;
    let least = least_limit_by(&cnf, &f, &options, step, "the hard formula");
    // (a death here is the search's own: it may come above the least limit
    // too, because what the search holds depends on which clean-ups it could
    // do; what must not happen is a death in a step, or a wrong answer)
    let top = least + least / 4;
    let seen = sweep_until(&cnf, &f, &options, least, top, step, "housekeeping");
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.skipped.keys().cloned());
    }
    eprintln!("housekeeping that did without its table at some limit: {:?}", met);
}

/// A formula with no model whose refutation goes through the steps: the
/// split part (elimination), gates with twins (congruence, sweeping,
/// substitution), and eight pigeons for seven holes written pair by pair
/// (factoring adds variables to it, elimination and the others rewrite it).
fn pigeon_formula() -> Formula {
    let mut draw = Draw(0x243F_6A88_85A3_08D3);
    let mut f = Formula::new();
    f.split(6_000, 20, 400, &mut draw);
    f.gates(300, 10_000, &mut draw);
    let (pigeons, holes) = (8usize, 7usize);
    let first = f.vars as i64 + 1;
    f.vars += pigeons * holes;
    let var = |p: usize, h: usize| first + (p * holes + h) as i64;
    for p in 0..pigeons {
        f.clauses.push((0..holes).map(|h| var(p, h)).collect());
    }
    for h in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                f.clauses.push(vec![-var(a, h), -var(b, h)]);
            }
        }
    }
    f.unsatisfiable = true;
    f
}

/// One literal in very many clauses: `count` clauses (h or x or y) with two
/// variables of their own each, a chain of implications over those
/// variables with shortcuts (transitive reduction has work), and a random
/// 3-SAT part.  A step's table that is as long as one literal's list of
/// clauses is then far longer than the number of variables suggests
/// (review round 1: transitive reduction's copy of one watch list).
fn crowded_formula() -> Formula {
    let mut draw = Draw(0x1357_9BDF_0246_8ACE);
    let mut f = Formula::new();
    let h = f.fresh();
    let count = 150_000;
    let first = f.vars as i64 + 1;
    for i in 0..count as i64 {
        let (x, y) = (first + 2 * i, first + 2 * i + 1);
        f.clauses.push(vec![h, x, y]);
    }
    f.vars += 2 * count;
    for i in (0..2 * count as i64 - 2).step_by(7) {
        f.clauses.push(vec![-(first + i), first + i + 1]);
        f.clauses.push(vec![-(first + i + 1), first + i + 2]);
        f.clauses.push(vec![-(first + i), first + i + 2]);
    }
    f.core(150, 600, &mut draw);
    f
}

#[test]
fn a_literal_in_very_many_clauses_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-crowded");
    let cnf = fx.path("crowded.cnf");
    let f = crowded_formula();
    f.write(&cnf);
    let options: Vec<&str> = EAGER.to_vec();
    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "a crowded literal");
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.stopped.keys().cloned());
        met.extend(s.skipped.keys().cloned());
    }
    assert!(met.contains("transitive"), "no limit touched transitive reduction: {:?}", met);
}

/// A few very long clauses: 100 clauses of 20,000 literals each over 30,000
/// variables, and a random 3-SAT part.  A loop over the clauses that looks
/// at the memory once in so many clauses never looks here (review round 3:
/// 128 clauses of 50,000 literals used up the reserve while elimination put
/// them on their lists).
fn long_formula() -> Formula {
    let mut draw = Draw(0x0BAD_C0FF_EE15_600D);
    let mut f = Formula::new();
    let (vars, clauses, length) = (30_000usize, 100usize, 20_000usize);
    let first = f.vars as i64 + 1;
    f.vars += vars;
    let mut pool: Vec<i64> = (first..first + vars as i64).collect();
    for _ in 0..clauses {
        for k in 0..length {
            let j = k + draw.below(vars - k);
            pool.swap(k, j);
        }
        f.clauses.push(pool[..length].iter().map(|&v| v * draw.sign()).collect());
    }
    f.core(150, 600, &mut draw);
    f
}

/// Many variables and long clauses: 300,000 variables, 3,000 clauses of 300
/// literals, and a random 3-SAT part.  Elimination's schedule has an entry
/// for every variable, and it is made after the clauses were put on their
/// lists; the room that was there when the step began can be gone by then
/// (review round 4: 2 million variables and 15,000 long clauses, and the
/// schedule's allocation failed).
fn wide_formula() -> Formula {
    let mut draw = Draw(0x7F4A_7C15_9E37_79B9);
    let mut f = Formula::new();
    let (vars, clauses, length) = (300_000usize, 3_000usize, 300usize);
    let first = f.vars as i64 + 1;
    f.vars += vars;
    for _ in 0..clauses {
        let mut clause: Vec<i64> = Vec::with_capacity(length);
        while clause.len() < length {
            let v = first + draw.below(vars) as i64;
            if !clause.iter().any(|&l| l.abs() == v) {
                clause.push(v * draw.sign());
            }
        }
        f.clauses.push(clause);
    }
    f.core(150, 600, &mut draw);
    f
}

#[test]
fn a_table_made_late_in_a_step_asks_again() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-wide");
    let cnf = fx.path("wide.cnf");
    let f = wide_formula();
    f.write(&cnf);
    let options: Vec<&str> = EAGER.to_vec();
    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "many variables, long clauses");
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.stopped.keys().cloned());
        met.extend(s.skipped.keys().cloned());
    }
    assert!(met.contains("eliminate"), "no limit touched elimination: {:?}", met);
}

/// Many long clauses over few variables: 100,000 clauses of 20 literals over
/// 2,000 variables.  The formula as it is read (4 bytes a literal) is then
/// nearly as large as the solver's own copy of it, so a buffer that holds
/// the whole formula while the solver is loaded doubles what the run needs.
fn bulky_formula() -> Formula {
    let mut draw = Draw(0x2545_F491_4F6C_DD1D);
    let mut f = Formula::new();
    let (vars, clauses, length) = (2_000usize, 100_000usize, 20usize);
    let first = f.vars as i64 + 1;
    f.vars += vars;
    for _ in 0..clauses {
        let mut clause: Vec<i64> = Vec::with_capacity(length);
        while clause.len() < length {
            let v = first + draw.below(vars) as i64;
            if !clause.iter().any(|&l| l.abs() == v) {
                clause.push(v * draw.sign());
            }
        }
        f.clauses.push(clause);
    }
    f
}

#[test]
fn a_buffer_kept_for_one_pass_alone_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // The weighing pass (`structweigh`, off by default) has a clause limit
    // of its own, so with it on the formula is kept in the stage's buffer
    // past `structclauses`, where no other pass reads it.  The pass
    // declines this formula at its first test, and the buffer then has to
    // go to the solver piece by piece: held whole while the solver is
    // loaded, it cost the run its life at limits where the run without the
    // pass has room to spare (review of 2026-12-01).  With the control
    // split on, the buffer is the split's copy of the formula, which the
    // run without the pass holds too.
    let fx = Fixture::new("room-steps-buffer");
    let cnf = fx.path("bulky.cnf");
    let f = bulky_formula();
    f.write(&cnf);
    let start = least_limit_to_start(&fx);
    for split in ["--ctlsplit=0", "--ctlsplit=1"] {
        let off = ["--structclauses=10", "--conflicts=1000", split];
        let on = ["--structweigh=1", "--structclauses=10", "--conflicts=1000", split];
        let free = solve(&cnf, &on, None);
        assert_model(&free, &f, "no limit");
        assert!(free.stdout.contains("c structweigh status=not-the-puzzle at=first-clauses work=0"), "{}: the pass's line:\n{}", split, tail(&free.stdout));
        let floor = least_limit(&cnf, &f, &off, "the pass off");
        // every limit from the least the solver starts with to twice what
        // the run without the pass needs (the buffer is smaller than that)
        let (mut whole, mut piecewise) = (0, 0);
        for mb in start..=2 * floor {
            let o = solve(&cnf, &on, Some(mb * MB));
            let here = format!("the weighing pass on, {}, under {} MB", split, mb);
            match how_it_ended(&o, &f, &here) {
                End::Answered => {}
                End::Died(name) => {
                    assert_eq!(name, "none", "{}: died in a step:\n{}\n{}", here, tail(&o.stdout), o.stderr);
                    assert!(mb < floor + floor / 8 + 1, "{}: died, and the run without the pass lives from {} MB:\n{}", here, floor, o.stderr);
                }
            }
            if o.stdout.contains("c structweigh status=not-the-puzzle") {
                whole += 1;
            } else if o.stdout.contains("c structweigh status=no-room") {
                piecewise += 1;
            }
        }
        eprintln!("the weighing pass on, {}: limits {} to {} MB, the run without the pass needs {} MB; the buffer held the whole formula at {} limits and had no room at {}", split, start, 2 * floor, floor, whole, piecewise);
        assert!(whole > 0 && piecewise > 0, "{}: the buffer was whole at {} limits and without room at {}", split, whole, piecewise);
    }
}

/// One long clause many times: 2,049 copies of a clause of 1,024 literals,
/// and a random 3-SAT part.  Every literal's list of clauses is just above a
/// power of two long, which is the worst case for a watch store that is
/// built from nothing: the walk builds one (review round 5: the store came
/// to nearly four times its live entries, the walk had asked for three, and
/// its loop went on after the refusal).
fn repeated_formula() -> Formula {
    let mut draw = Draw(0x3141_5926_5358_9793);
    let mut f = Formula::new();
    let length = 1_024usize;
    let first = f.vars as i64 + 1;
    f.vars += length;
    let clause: Vec<i64> = (0..length as i64).map(|i| (first + i) * draw.sign()).collect();
    for _ in 0..2_049 {
        f.clauses.push(clause.clone());
    }
    f.core(180, 760, &mut draw);
    f
}

#[test]
fn the_walk_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-walk");
    let cnf = fx.path("repeated.cnf");
    let mut f = repeated_formula();
    f.write(&cnf);
    // the walk comes with the first rephasing in the stable mode
    let options = ["--lucky=0", "--stable=2", "--rephaseinit=10", "--rephaseint=10"];
    let unlimited = solve(&cnf, &options, None);
    assert!(unlimited.code == 10 || unlimited.code == 20, "an answer without a limit: {}", unlimited.code);
    f.unsatisfiable = unlimited.code == 20;
    assert!(counter(&unlimited.stdout, "walks") > 0, "the run walks: {}", counter(&unlimited.stdout, "walks"));
    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "the walk");
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.stopped.keys().cloned());
        met.extend(s.skipped.keys().cloned());
    }
    assert!(met.contains("walk"), "no limit touched the walk: {:?}", met);
}

/// Pupils who each need two of the lesson slots, and a slot takes one pupil: the
/// formula of the count engine's networks with counts as rows (option
/// carddemand; tests/card.rs has the small ones). "At least two of a pupil's
/// slots" is "at most slots - 2 of their negations", a Sinz counter.
fn lessons_formula(pupils: i64, slots: i64) -> Formula {
    let mut f = Formula::new();
    f.vars = (pupils * slots) as usize;
    let k = (slots - 2) as usize;
    let n = slots as usize;
    for p in 0..pupils {
        let lits: Vec<i64> = (0..slots).map(|s| -(p * slots + s + 1)).collect();
        let mut s = vec![vec![0i64; k]; n];
        for row in s.iter_mut().take(n - 1) {
            for r in row.iter_mut() {
                f.vars += 1;
                *r = f.vars as i64;
            }
        }
        for i in 0..n - 1 {
            f.clauses.push(vec![-lits[i], s[i][0]]);
            if i > 0 {
                for j in 0..k {
                    f.clauses.push(vec![-s[i - 1][j], s[i][j]]);
                }
                for j in 1..k {
                    f.clauses.push(vec![-lits[i], -s[i - 1][j - 1], s[i][j]]);
                }
                f.clauses.push(vec![-lits[i], -s[i - 1][k - 1]]);
            }
        }
        f.clauses.push(vec![-lits[n - 1], -s[n - 2][k - 1]]);
    }
    for s in 0..slots {
        for p in 0..pupils {
            for q in p + 1..pupils {
                f.clauses.push(vec![-(p * slots + s + 1), -(q * slots + s + 1)]);
            }
        }
    }
    f
}

#[test]
fn the_grid_readers_list_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // The count engine's readers on the 12 pupils and 24 slots. The grid reader's
    // list of what a literal excludes among the domains grew by plain doubling
    // (`link_lit`), and under limits of 28, 31, 32, 35 and 36 MB one doubling of
    // 4 or 8 MB cost the run its life in the stage before the search (found on
    // 2026-12-06 by the test below). It asks before it grows now.
    let fx = Fixture::new("room-steps-grid");
    let cnf = fx.path("lessons.cnf");
    let f = lessons_formula(12, 24);
    f.write(&cnf);
    let options = ["--card=1", "--lucky=0"];
    let unlimited = solve(&cnf, &options, None);
    assert_model(&unlimited, &f, "no limit");
    assert!(counter(&unlimited.stdout, "conflicts") > 0 || unlimited.code == 10, "an answer without a limit");
    let floor = least_limit(&cnf, &f, &["--lucky=0"], "the engine off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "the count engine's readers");
    eprintln!("the count engine's readers: {} limits with a line about room; the engine off needs {} MB", seen.len(), floor);
}

#[test]
fn the_read_of_counts_as_rows_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // 12 pupils and 24 slots: a timetable exists, so every answer's model is
    // checked. The count engine builds its network with the 12 counts as rows
    // in the stage before the search and reads it once at the root; under real
    // limits a megabyte apart the run answers or dies while no step runs, and
    // it answers at every limit from an eighth above what it needs with the
    // engine off. (The read's own tables are a few hundred kilobytes; that a
    // run told it has no room skips the read is in tests/card.rs.)
    let fx = Fixture::new("room-steps-demand");
    let cnf = fx.path("lessons.cnf");
    let f = lessons_formula(12, 24);
    f.write(&cnf);
    let options = ["--card=1", "--carddemand=1", "--lucky=0"];
    let unlimited = solve(&cnf, &options, None);
    assert_model(&unlimited, &f, "no limit");
    assert!(unlimited.stdout.contains("c card demand nets=1 rows=12 caps=24 read=1 short=0 "), "the read happens:\n{}", tail(&unlimited.stdout));
    let floor = least_limit(&cnf, &f, &["--lucky=0"], "the engine off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "the read of counts as rows");
    eprintln!("the read of counts as rows: {} limits with a line about room; the engine off needs {} MB", seen.len(), floor);
}

/// Four copies of a graph of 16 vertices where the greedy cover of the maximal
/// cliques takes three and a helper solver's cover two (tests/carddemandcover.rs,
/// `rows`), and "at least 9 of the 64 ~x" as a Sinz counter over the vertices
/// taken copy by copy: the demand check's cover choice (option carddemandcover)
/// searches the cliques, asks the helper and refutes the formula with the read.
fn cover_formula() -> Formula {
    let (size, copies, need) = (16i64, 4i64, 9i64);
    let cliques: Vec<Vec<i64>> = vec![(1..=8).collect(), (9..=16).collect(), vec![1, 2, 3, 4, 5, 9, 10, 11, 12, 13], vec![6, 7, 14, 15], vec![8, 16]];
    let mut f = Formula::new();
    let n = size * copies;
    f.vars = n as usize;
    let mut edges = std::collections::BTreeSet::new();
    for c in 0..copies {
        for q in &cliques {
            for (i, &a) in q.iter().enumerate() {
                for &b in &q[i + 1..] {
                    edges.insert((a + c * size, b + c * size));
                }
            }
        }
    }
    for (a, b) in edges {
        f.clauses.push(vec![a, b]);
    }
    let lits: Vec<i64> = (1..=size).flat_map(|v| (0..copies).map(move |c| v + c * size)).collect();
    let k = (n - need) as usize;
    let mut s = vec![vec![0i64; k]; lits.len()];
    for row in s.iter_mut().take(lits.len() - 1) {
        for r in row.iter_mut() {
            *r = f.fresh();
        }
    }
    for i in 0..lits.len() - 1 {
        f.clauses.push(vec![-lits[i], s[i][0]]);
        if i > 0 {
            for j in 0..k {
                f.clauses.push(vec![-s[i - 1][j], s[i][j]]);
            }
            for j in 1..k {
                f.clauses.push(vec![-lits[i], -s[i - 1][j - 1], s[i][j]]);
            }
            f.clauses.push(vec![-lits[i], -s[i - 1][k - 1]]);
        }
    }
    f.clauses.push(vec![-lits[lits.len() - 1], -s[lits.len() - 2][k - 1]]);
    f.unsatisfiable = true;
    f
}

#[test]
fn the_cover_choice_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // The clique search, the greedy cover and the helper's question of the demand
    // check's cover choice (bead SAT-playground-d96.51) ask before every table;
    // under real limits a megabyte apart the run answers or dies while no step
    // runs, and from an eighth above what the run with the engine off needs it
    // answers
    let fx = Fixture::new("room-steps-cover");
    let cnf = fx.path("cover.cnf");
    let f = cover_formula();
    f.write(&cnf);
    let options = ["--card=1", "--carddemand=1", "--carddemandcover=3", "--lucky=0"];
    let unlimited = solve(&cnf, &options, None);
    assert_eq!(unlimited.code, 20, "no limit:\n{}", tail(&unlimited.stdout));
    assert!(unlimited.stdout.contains("questions=1 found=1"), "the helper is asked and finds the cover:\n{}", tail(&unlimited.stdout));
    let floor = least_limit(&cnf, &f, &["--lucky=0"], "the engine off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "the cover choice");
    eprintln!("the cover choice: {} limits with a line about room; the engine off needs {} MB", seen.len(), floor);
}

#[test]
fn a_helper_solver_of_the_split_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // The control split on two given variables, with a number of variables
    // that is no power of two (140,230): a helper solver's tables for the
    // variables are taken once at that size, as the run's own are.  Left to
    // grow they doubled to the next power of two, past what the split had
    // asked for (review round 7: the split died under 44 MiB).
    let fx = Fixture::new("room-steps-split");
    let cnf = fx.path("chains.cnf");
    let mut draw = Draw(0x2718_2818_2845_9045);
    let mut f = Formula::new();
    f.chains(2_000, 70);
    f.core(230, 960, &mut draw);
    assert_eq!(f.vars, 140_230);
    f.write(&cnf);
    let run_split = |bytes: Option<u64>| -> Outcome {
        let mut cmd = Command::new(solver_bin());
        cmd.args(common::STOCK_PATH).args(["-s", "--lucky=0", "--ctlsplit=1"]).arg(&cnf);
        for key in common::SOLVER_ENV_VARS {
            cmd.env_remove(key);
        }
        cmd.env("SAT_CTL_VARS", "1,2");
        if let Some(bytes) = bytes {
            unsafe {
                cmd.pre_exec(move || {
                    let r = libc::rlimit {
                        rlim_cur: bytes as libc::rlim_t,
                        rlim_max: bytes as libc::rlim_t,
                    };
                    if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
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
    };
    let free = run_split(None);
    assert!(free.code == 10 || free.code == 20, "an answer without a limit: {}", free.code);
    f.unsatisfiable = free.code == 20;
    assert!(free.stdout.contains("c control split:"), "the split runs");
    let start = least_limit_to_start(&fx);
    let (mut quiet, mut mb, mut split, mut without) = (0, start, 0, 0);
    while quiet < 3 {
        assert!(mb < 4096, "still short of room at 4 GB");
        let o = run_split(Some(mb * MB));
        let here = format!("the split under {} MB", mb);
        if let End::Died(name) = how_it_ended(&o, &f, &here) {
            assert_eq!(name, "none", "{}: died in a step:\n{}\n{}", here, tail(&o.stdout), o.stderr);
        }
        let room = o.stdout.lines().any(|l| l.starts_with("c room") || l.contains("status=no-room"));
        if o.code == 10 || o.code == 20 {
            if o.stdout.contains("status=no-room") || o.stdout.contains("status=stopped") {
                without += 1;
            } else {
                split += 1;
            }
        }
        quiet = if room || (o.code != 10 && o.code != 20) { 0 } else { quiet + 1 };
        mb += 1;
    }
    eprintln!("the split: limits {} to {} MB; an answer with the split at {} limits, with the split stood aside at {}", start, mb - 1, split, without);
    assert!(without > 0, "no limit where the split stood aside for lack of room");
}

#[test]
fn one_request_larger_than_all_that_is_left_costs_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // Review round 9: three formulas for which a single request inside a
    // step is larger than all the memory that is left, so that even "take
    // only what is needed now" fails.  One clause 100,000 times makes three
    // lists of 100,000 entries: such a list moves to the end of the watch
    // store in one piece when it grows (factoring's own lists), and every
    // copy goes into the small solver of the sweep.  And an option that
    // gives factoring tables of its own.
    let fx = Fixture::new("room-steps-one");
    let start = least_limit_to_start(&fx);
    let copies = |extra: &[Vec<i64>]| -> Formula {
        let mut f = Formula::new();
        f.vars = 4;
        for _ in 0..100_000 {
            f.clauses.push(vec![2, 3, 4]);
        }
        f.clauses.extend(extra.iter().cloned());
        f
    };
    let mut pairs = Formula::new();
    for _ in 0..54_000 {
        let first = pairs.vars as i64 + 1;
        pairs.vars += 5;
        let clause: Vec<i64> = (first..first + 5).collect();
        pairs.clauses.push(clause.clone());
        pairs.clauses.push(clause);
    }
    let cases: Vec<(&str, Formula, Vec<&str>)> = vec![
        ("one clause 100,000 times, factoring", copies(&[vec![1, 2, 3], vec![-1, 2, 4]]), vec!["--lucky=0"]),
        ("one clause 100,000 times, sweeping", copies(&[vec![1, 2], vec![-1, 2]]), vec!["--lucky=0"]),
        (
            "factoring's tables with its structural scores",
            pairs,
            vec!["--lucky=0", "--factorstructural=1", "--factorhops=10", "--factordelay=10"],
        ),
    ];
    for (name, f, options) in &cases {
        let cnf = fx.path("one.cnf");
        f.write(&cnf);
        let floor = least_limit(&cnf, f, STEPS_OFF, "the steps off");
        let seen = sweep(&cnf, f, options, start, floor + floor / 8 + 1, name);
        assert!(!seen.is_empty(), "{}: no limit where anything was short", name);
    }
}

#[test]
fn a_few_very_long_clauses_cost_no_run_its_life() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let fx = Fixture::new("room-steps-long");
    let cnf = fx.path("long.cnf");
    let f = long_formula();
    f.write(&cnf);
    let options: Vec<&str> = EAGER.to_vec();
    let floor = least_limit(&cnf, &f, STEPS_OFF, "the steps off");
    let start = least_limit_to_start(&fx);
    let seen = sweep(&cnf, &f, &options, start, floor + floor / 8 + 1, "long clauses");
    let mut met: BTreeSet<String> = BTreeSet::new();
    for s in seen.values() {
        met.extend(s.stopped.keys().cloned());
        met.extend(s.skipped.keys().cloned());
    }
    assert!(met.contains("eliminate"), "no limit touched elimination: {:?}", met);
}

/// tools/proof_gate.py on a proof: "ok" when the checker confirms it.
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

#[test]
fn a_proof_holds_through_steps_that_were_cut_short() {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    // "No model" answers under limits where steps are swept, cut short or
    // not started: each proof is checked.  The limits are 3 MB apart, from
    // the least under which the run answers to where nothing is short.
    let fx = Fixture::new("room-steps-proof");
    let cnf = fx.path("pigeons.cnf");
    let f = pigeon_formula();
    f.write(&cnf);
    let proof = fx.path("proof.drat");
    let options: Vec<&str> = EAGER.to_vec();
    let run_with_proof = |bytes: Option<u64>| -> Outcome {
        let _ = std::fs::remove_file(&proof);
        let mut cmd = Command::new(solver_bin());
        cmd.args(common::STOCK_PATH).arg("-s").args(&options).arg(&cnf).arg(&proof);
        for key in common::SOLVER_ENV_VARS {
            cmd.env_remove(key);
        }
        if let Some(bytes) = bytes {
            unsafe {
                cmd.pre_exec(move || {
                    let r = libc::rlimit {
                        rlim_cur: bytes as libc::rlim_t,
                        rlim_max: bytes as libc::rlim_t,
                    };
                    if libc::setrlimit(libc::RLIMIT_AS, &r) != 0 {
                        return Err(std::io::Error::last_os_error());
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
    };
    let free = run_with_proof(None);
    assert_eq!(free.code, 20, "no limit: UNSATISFIABLE; stderr:\n{}", free.stderr);
    assert_eq!(gate(&cnf, &proof), "ok", "no limit: the proof");
    let start = least_limit_to_start(&fx);
    let (mut checked, mut short) = (0, 0);
    let mut quiet = 0;
    let mut mb = start;
    while quiet < 2 {
        assert!(mb < 4096, "still short of room at 4 GB");
        let o = run_with_proof(Some(mb * MB));
        let here = format!("the pigeons under {} MB", mb);
        match how_it_ended(&o, &f, &here) {
            End::Answered => {
                assert_eq!(gate(&cnf, &proof), "ok", "{}: the proof; the line about steps: {:?}", here, steps_line(&o.stdout));
                checked += 1;
                let room = o.stdout.lines().any(|l| l.starts_with("c room"));
                short += room as u32;
                quiet = if room { 0 } else { quiet + 1 };
            }
            End::Died(name) => {
                assert_eq!(name, "none", "{}: died in a step:\n{}\n{}", here, tail(&o.stdout), o.stderr);
                quiet = 0;
            }
        }
        mb += 3;
    }
    eprintln!("the pigeons: limits {} to {} MB, 3 MB apart; {} proofs checked, {} of them from runs that were short of room", start, mb - 3, checked, short);
    assert!(short >= 3, "too few proofs from runs short of room: {}", short);
}

/// Not a check: writes the formulas of these tests to the folder named by
/// ROOM_STEPS_KEEP, for looking at a failure by hand
/// (`ROOM_STEPS_KEEP=/some/folder cargo test --release --test room_steps -- --ignored keep`).
#[test]
#[ignore]
fn keep_the_formulas() {
    let Some(dir) = std::env::var_os("ROOM_STEPS_KEEP") else {
        return;
    };
    let dir = Path::new(&dir);
    split_formula().write(&dir.join("split.cnf"));
    mixed_formula().write(&dir.join("mixed.cnf"));
    hard_formula().write(&dir.join("hard.cnf"));
    pigeon_formula().write(&dir.join("pigeons.cnf"));
    crowded_formula().write(&dir.join("crowded.cnf"));
    long_formula().write(&dir.join("long.cnf"));
    wide_formula().write(&dir.join("wide.cnf"));
    repeated_formula().write(&dir.join("repeated.cnf"));
}
