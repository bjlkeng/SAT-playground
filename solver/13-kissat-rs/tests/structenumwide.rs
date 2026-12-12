//! Gates over more than six variables in the input enumeration (bead
//! SAT-playground-d96.31.8, src/structenum.rs, `--structenumwide`, off by
//! default).
//!
//! A gate with several inputs and several outputs can be written as a
//! relation: over the gate's k variables, one clause of k literals for
//! every value combination that is no row of its table. The enumeration's
//! reading takes gates from the clauses over at most six variables and sees
//! nothing there. With the option a group of full-length clauses over one
//! set of 7 to 16 variables is read as a relation, and the cut and the
//! evaluation use it.
//!
//! The toy is a circuit of table gates with n inputs and n outputs each, in
//! layers, the last layer fixed by unit clauses to the outputs for a secret
//! input.
//!
//! What must hold: the enumeration finds a model of such a circuit and the
//! solver answers it, checked here against every clause; a circuit no input
//! fits is left to the search; with the option off nothing of it runs; on a
//! formula without such a group the run is the run without the option, the
//! work clock higher by the look's own work exactly; the look and the
//! reading stay inside the reading's work limit; and under an address-space
//! limit the run never dies of the option.

mod common;

use common::{php, run, solver_bin, Fixture, STOCK_PATH};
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

/// A gate written as a relation: over its inputs and outputs, one clause
/// of all of them for every value combination that is no row of its table
/// (`table[x]`: the outputs' bits for the inputs' bits x).
fn relation(ins: &[i64], outs: &[i64], table: &[u32]) -> Vec<Vec<i64>> {
    let k = ins.len() + outs.len();
    let mut cl = Vec::new();
    for a in 0..(1u32 << k) {
        let x = a & ((1 << ins.len()) - 1);
        if table[x as usize] == a >> ins.len() {
            continue;
        }
        // the clause that forbids a: a variable that is true in a is negated
        cl.push(ins.iter().chain(outs.iter()).enumerate().map(|(j, &v)| if a >> j & 1 == 1 { -v } else { v }).collect());
    }
    cl
}

fn random_table(n_in: usize, n_out: usize, seed: u64) -> Vec<u32> {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    (0..1u32 << n_in)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 20) as u32 & ((1 << n_out) - 1)
        })
        .collect()
}

/// A circuit of `layers` layers of `width` gates with `n` inputs and `n`
/// outputs each over `width * n` primary inputs (input j of gate g: output
/// j of gate g + j of the layer before), the last layer fixed by unit
/// clauses to the outputs for `secret`; with `wrong`, one of them flipped.
/// Returns the variable count, the clauses and the number of primary inputs.
fn circuit(n: usize, width: usize, layers: usize, secret: u64, seed: u64, wrong: bool) -> (usize, Vec<Vec<i64>>, usize) {
    let bits = width * n;
    let mut wires: Vec<i64> = (1..=bits as i64).collect();
    let mut value: Vec<bool> = (0..bits).map(|i| secret >> i & 1 == 1).collect();
    let mut next = bits as i64;
    let mut cl: Vec<Vec<i64>> = Vec::new();
    for layer in 0..layers {
        let (mut new_wires, mut new_value) = (Vec::new(), Vec::new());
        for g in 0..width {
            let ins: Vec<usize> = (0..n).map(|j| ((g + j) % width) * n + j).collect();
            let table = random_table(n, n, seed.wrapping_add((layer * width + g) as u64 * 7919 + 1));
            let x: u32 = ins.iter().enumerate().map(|(j, &w)| (value[w] as u32) << j).sum();
            let outs: Vec<i64> = (0..n)
                .map(|_| {
                    next += 1;
                    next
                })
                .collect();
            let in_vars: Vec<i64> = ins.iter().map(|&w| wires[w]).collect();
            cl.extend(relation(&in_vars, &outs, &table));
            for j in 0..n {
                new_wires.push(outs[j]);
                new_value.push(table[x as usize] >> j & 1 == 1);
            }
        }
        wires = new_wires;
        value = new_value;
    }
    for (i, &w) in wires.iter().enumerate() {
        let bit = value[i] ^ (wrong && i == 0);
        cl.push(vec![if bit { w } else { -w }]);
    }
    (next as usize, cl, bits)
}

/// A run with the stock option list and the options given: the answer and
/// the whole output.
fn solve(cnf: &Path, options: &[&str]) -> (String, String) {
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-s").args(STOCK_PATH).args(options).arg(cnf);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    let out = cmd.output().expect("run sat-solver");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let status = stdout.lines().find_map(|l| l.strip_prefix("s ").map(|s| s.trim().to_string())).unwrap_or_default();
    (status, stdout)
}

/// The statuses of the lines "c TAG status=...".
fn statuses(stdout: &str, tag: &str) -> Vec<String> {
    let head = format!("c {} status=", tag);
    stdout.lines().filter_map(|l| l.strip_prefix(&head)).map(|rest| rest.split_whitespace().next().unwrap_or("").to_string()).collect()
}

/// A field of the first line "c TAG status=STATUS ...".
fn field(stdout: &str, tag: &str, status: &str, key: &str) -> Option<u64> {
    let head = format!("c {} status={}", tag, status);
    let line = stdout.lines().find(|l| l.starts_with(&head))?;
    line.split_whitespace().find_map(|t| t.strip_prefix(&format!("{}=", key)).and_then(|v| v.parse().ok()))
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

/// The options under which the enumeration's turn comes before anything
/// else has found a model: no lucky phases, no preprocessing, no delay.
const FIRST: [&str; 4] = ["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0"];

fn with<'a>(base: &[&'a str], more: &[&'a str]) -> Vec<&'a str> {
    let mut v = base.to_vec();
    v.extend_from_slice(more);
    v
}

#[test]
fn the_toy_gate_of_three_inputs_and_four_outputs() {
    // the README's toy: inputs x1 x2 x3, outputs y1..y4 (variables 4..7)
    // with y1 = x1 AND x2, y2 = x2 XOR x3, y3 = NOT x1, y4 = x3, as 120
    // clauses of seven literals; the unit clauses y1, not y2, not y3 leave
    // one row of the table: x1 = x2 = x3 = 1
    let fx = Fixture::new("wide-toy");
    let table: Vec<u32> = (0..8u32)
        .map(|x| {
            let (a, b, c) = (x & 1, x >> 1 & 1, x >> 2 & 1);
            (a & b) | (b ^ c) << 1 | (1 - a) << 2 | c << 3
        })
        .collect();
    let mut cl = relation(&[1, 2, 3], &[4, 5, 6, 7], &table);
    assert_eq!(cl.len(), 120);
    cl.push(vec![4]);
    cl.push(vec![-5]);
    cl.push(vec![-6]);
    let cnf = fx.path("toy.cnf");
    write_cnf(&cnf, 7, &cl);
    // off: the reading finds no gate (every clause has seven literals) and
    // there is no line of the look
    let (status, out) = solve(&cnf, &FIRST);
    assert_eq!(status, "SATISFIABLE");
    assert!(statuses(&out, "structenumwide").is_empty());
    let st = statuses(&out, "structenum");
    assert!(st == vec!["no-gates"] || st == vec!["no-circuit"], "{:?}", st);
    // on: one group, no input (the unit clauses leave one row), and the one
    // value is a model
    let (status, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1"]));
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(statuses(&out, "structenumwide"), vec!["read"]);
    assert_eq!(field(&out, "structenumwide", "read", "groups"), Some(1));
    assert_eq!(field(&out, "structenumwide", "read", "clauses"), Some(120));
    assert_eq!(statuses(&out, "structenum"), vec!["planned", "model"]);
    assert_eq!(field(&out, "structenum", "planned", "inputs"), Some(0));
    assert!(satisfied(&cl, &out));
    let model: Vec<&str> = out.lines().filter(|l| l.starts_with("v ")).collect();
    assert_eq!(model, vec!["v 1 2 3 4 -5 -6 7 0"]);
}

#[test]
fn a_circuit_of_such_gates_is_answered_by_trying_every_input() {
    let fx = Fixture::new("wide-circuit");
    let mut by_enumeration = 0;
    for (n, width, layers, secret) in [(4usize, 3usize, 3usize, 0x9c3u64), (6, 2, 2, 0xb2d), (4, 4, 3, 0x5a71), (7, 2, 2, 0x2b5d)] {
        let (vars, cl, bits) = circuit(n, width, layers, secret, 11, false);
        let cnf = fx.path(&format!("c{}x{}x{}.cnf", n, width, layers));
        write_cnf(&cnf, vars, &cl);
        let (status, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1"]));
        assert_eq!(status, "SATISFIABLE", "{}x{}x{}", n, width, layers);
        assert_eq!(statuses(&out, "structenumwide"), vec!["read"], "{}x{}x{}", n, width, layers);
        assert_eq!(field(&out, "structenumwide", "read", "groups"), Some((width * layers) as u64));
        let st = statuses(&out, "structenum");
        assert_eq!(st[0], "planned", "{}x{}x{}: {:?}", n, width, layers, st);
        assert!(field(&out, "structenum", "planned", "inputs").unwrap() <= bits as u64);
        assert!(satisfied(&cl, &out), "{}x{}x{}: the model", n, width, layers);
        if st == vec!["planned", "model"] {
            by_enumeration += 1;
        }
    }
    assert!(by_enumeration >= 3, "the enumeration answered {} of the four", by_enumeration);
}

#[test]
fn a_circuit_no_input_fits_is_left_to_the_search() {
    let fx = Fixture::new("wide-wrong");
    let mut refuted = 0;
    for seed in 1..=4u64 {
        let (vars, cl, _) = circuit(4, 2, 2, 0x3c, seed, true);
        let cnf = fx.path(&format!("wrong{}.cnf", seed));
        write_cnf(&cnf, vars, &cl);
        let (status, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1"]));
        // (a flipped output can be the output of another input)
        if status == "SATISFIABLE" {
            assert!(satisfied(&cl, &out));
            continue;
        }
        assert_eq!(status, "UNSATISFIABLE", "seed {}", seed);
        refuted += 1;
        // the step said nothing: either the constants left a gate no row, or
        // every input value was tried and none survived
        let st = statuses(&out, "structenum");
        assert!(st == vec!["no-rows"] || st == vec!["planned", "exhausted"] || st == vec!["planned"], "seed {}: {:?}", seed, st);
    }
    assert!(refuted >= 1);
}

#[test]
fn the_option_off_is_the_run_before() {
    // with the option at 0, and with no word of it, the run is the same in
    // every counter, on a circuit of such gates and on a cipher of small
    // gates
    let fx = Fixture::new("wide-off");
    let (vars, cl, _) = circuit(4, 3, 3, 0x9c3, 11, false);
    let cnf = fx.path("circuit.cnf");
    write_cnf(&cnf, vars, &cl);
    let plain = run(&cnf, &["--structenum=1"], &[]);
    let off = run(&cnf, &["--structenum=1", "--structenumwide=0"], &[]);
    common::assert_same_trajectory(&plain, &off, "the option at 0");
    assert!(statuses(&plain.stdout, "structenumwide").is_empty());
    // the option alone, without the enumeration, does nothing either
    let alone = run(&cnf, &["--structenumwide=1"], &[]);
    let none = run(&cnf, &[], &[]);
    common::assert_same_trajectory(&none, &alone, "the option without the enumeration");
    assert!(statuses(&alone.stdout, "structenumwide").is_empty());
}

/// Random clauses of `len` literals over `vars` variables.
fn random_long(vars: usize, count: usize, len: usize, seed: u64) -> Vec<Vec<i64>> {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x >> 11
    };
    let mut cl = Vec::new();
    for _ in 0..count {
        let mut c: Vec<i64> = Vec::new();
        while c.len() < len {
            let v = (next() % vars as u64) as i64 + 1;
            if !c.iter().any(|&l: &i64| l.abs() == v) {
                c.push(if next() & 1 == 1 { v } else { -v });
            }
        }
        cl.push(c);
    }
    cl
}

#[test]
fn where_the_look_reads_nothing_the_run_is_the_run_without_it() {
    // The look's work goes on the clock; everything else is the same: the
    // -s counters, the reading's line with its work, the answer. Four
    // formulas: pigeons (no clause of 7 to 16 literals in number), a cipher
    // of small gates (the reading plans a cut), random clauses of eight
    // literals (the look hashes them and finds no group), and those clauses
    // with half of a gate's relation (a group with too few clauses).
    let fx = Fixture::new("wide-none");
    let php_cnf = fx.path("php8.cnf");
    php(8, &php_cnf);
    let cipher_cnf = fx.path("cipher.cnf");
    {
        // s' = (s AND rotated s) XOR key, three rounds, as in tests/structenum.rs
        let bits = 12i64;
        let key: Vec<i64> = (1..=bits).collect();
        let mut state = key.clone();
        let mut next = bits;
        let mut cl: Vec<Vec<i64>> = Vec::new();
        for round in 0..3 {
            let mut new = Vec::new();
            for i in 0..bits as usize {
                let (a, b) = (state[i], state[(i + 1) % bits as usize]);
                next += 1;
                let g = next;
                cl.extend(vec![vec![-g, a], vec![-g, b], vec![g, -a, -b]]);
                next += 1;
                let x = next;
                let k = key[(i + round) % bits as usize];
                cl.extend(vec![vec![-x, g, k], vec![-x, -g, -k], vec![x, -g, k], vec![x, g, -k]]);
                new.push(x);
            }
            state = new;
        }
        for (i, &x) in state.iter().enumerate() {
            cl.push(vec![if i % 3 == 0 { x } else { -x }]);
        }
        write_cnf(&cipher_cnf, next as usize, &cl);
    }
    let long_cnf = fx.path("long.cnf");
    let long = random_long(60, 400, 8, 5);
    write_cnf(&long_cnf, 60, &long);
    let half_cnf = fx.path("half.cnf");
    {
        let mut cl = random_long(60, 300, 8, 6);
        let rel = relation(&[61, 62, 63, 64], &[65, 66, 67, 68], &random_table(4, 4, 9));
        cl.extend(rel.into_iter().step_by(2));
        write_cnf(&half_cnf, 68, &cl);
    }
    for (name, cnf, hashed) in [("php8", &php_cnf, false), ("cipher", &cipher_cnf, false), ("long", &long_cnf, true), ("half", &half_cnf, true)] {
        // (a delay so long that the enumeration never takes its turn: the
        // reading's line is what is compared)
        let base = ["--structenum=1", "--structenumdelay=100000"];
        let plain = run(cnf, &base, &[]);
        let on = run(cnf, &with(&base, &["--structenumwide=1"]), &[]);
        assert_eq!(statuses(&on.stdout, "structenumwide"), vec!["none"], "{}", name);
        assert_eq!(plain.status, on.status, "{}: the answer", name);
        assert_eq!(plain.stats, on.stats, "{}: the -s counters differ", name);
        let reading = |out: &str| -> Vec<String> { out.lines().filter(|l| l.starts_with("c structenum ")).map(str::to_string).collect() };
        assert_eq!(reading(&plain.stdout), reading(&on.stdout), "{}: the reading's line", name);
        let look = field(&on.stdout, "structenumwide", "none", "work").unwrap();
        assert!(look > 0, "{}", name);
        for key in ["ticks", "work"] {
            assert_eq!(on.workclock[key], plain.workclock[key] + look, "{}: {} on the work clock", name, key);
        }
        for (key, value) in &plain.workclock {
            if key != "ticks" && key != "work" {
                assert_eq!(on.workclock[key], *value, "{}: {} on the work clock", name, key);
            }
        }
        // a formula with clauses of one length in number pays for their
        // hashes; one without pays for the count of the lengths alone
        let clauses = fs::read_to_string(cnf).unwrap().lines().count() as u64 - 1;
        assert_eq!(look > clauses / 32 + 1, hashed, "{}: the look's work is {}", name, look);
    }
    // and with the enumeration at its first turn the cipher's model is the
    // same model
    let first_plain = solve(&cipher_cnf, &FIRST);
    let first_on = solve(&cipher_cnf, &with(&FIRST, &["--structenumwide=1"]));
    let told = |out: &str| -> Vec<String> { out.lines().filter(|l| l.starts_with("s ") || l.starts_with("v ") || l.starts_with("c structenum ")).map(str::to_string).collect() };
    // (the enumeration's line holds its milliseconds)
    let no_ms = |lines: Vec<String>| -> Vec<String> { lines.into_iter().map(|l| l.split(" ms=").next().unwrap().to_string()).collect() };
    assert_eq!(no_ms(told(&first_plain.1)), no_ms(told(&first_on.1)));
}

#[test]
fn the_look_and_the_reading_stay_inside_the_reading_s_work_limit() {
    let fx = Fixture::new("wide-limit");
    let (vars, cl, _) = circuit(6, 2, 2, 0xb2d, 11, false);
    let cnf = fx.path("c6.cnf");
    write_cnf(&cnf, vars, &cl);
    // the whole reading, to know its work
    let (_, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1"]));
    let look = field(&out, "structenumwide", "read", "work").unwrap();
    let reading = field(&out, "structenum", "planned", "work").unwrap();
    assert!(look >= 1000 && reading > 0, "{} and {}", look, reading);
    // a limit of nothing: the look does nothing, and the reading neither
    let (status, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1", "--structenumreadticks=0"]));
    assert_eq!(status, "SATISFIABLE");
    assert_eq!(statuses(&out, "structenumwide"), vec!["limit"]);
    assert_eq!(field(&out, "structenumwide", "limit", "work"), Some(0));
    assert_eq!(field(&out, "structenum", "limit", "work"), Some(0));
    // limits in thousands of ticks around the look's and the whole
    // reading's work: the two together never pass the limit when a group
    // was read (they share it), and each alone never does
    let whole = (look + reading) / 1000 + 2;
    let mut read = 0;
    for k in 1..=whole {
        let option = format!("--structenumreadticks={}", k);
        let (status, out) = solve(&cnf, &with(&FIRST, &["--structenumwide=1", &option]));
        assert_eq!(status, "SATISFIABLE", "limit {}K", k);
        assert!(satisfied(&cl, &out), "limit {}K: the model", k);
        let wide = statuses(&out, "structenumwide");
        let st = statuses(&out, "structenum");
        let w_look = field(&out, "structenumwide", &wide[0], "work").unwrap();
        let w_read = field(&out, "structenum", &st[0], "work").unwrap();
        assert!(w_look <= k * 1000, "limit {}K: the look did {}", k, w_look);
        if wide[0] == "read" {
            assert!(w_look + w_read <= k * 1000, "limit {}K: the look {} and the reading {}", k, w_look, w_read);
            if st[0] == "planned" {
                read += 1;
            } else {
                assert_eq!(st[0], "limit", "limit {}K", k);
            }
        } else {
            assert_eq!(wide[0], "limit", "limit {}K", k);
            assert!(w_read <= k * 1000, "limit {}K: the reading did {}", k, w_read);
        }
    }
    assert!(read >= 1, "no limit up to {}K covered the reading", whole);
    // a work limit on the whole run: the look has what is left of it
    let tight = run(&cnf, &["--structenum=1", "--structenumwide=1"], &[("SAT_LIMIT_TICKS", "1")]);
    assert_eq!(statuses(&tight.stdout, "structenumwide"), vec!["limit"]);
    assert!(field(&tight.stdout, "structenumwide", "limit", "work").unwrap() <= 1);
}

#[test]
fn short_of_memory_the_run_goes_on() {
    // The look's tables and the plan's are asked of the memory guard first
    // (src/room.rs). Under address-space limits a megabyte apart the run
    // with the option lives wherever the run without it does: at the
    // smallest limits the stage has no room and there is no look; above
    // them the look reads the gates and the plan is made or refused; with
    // room the enumeration answers.
    let mut own = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut own) } != 0 || own.rlim_cur != libc::RLIM_INFINITY {
        return;
    }
    let fx = Fixture::new("wide-room");
    // 24 gates of 6 inputs and 6 outputs: 96,768 clauses of 12 literals
    let (vars, cl, _) = circuit(6, 4, 6, 0x5a_71c3, 11, false);
    let cnf = fx.path("c6.cnf");
    write_cnf(&cnf, vars, &cl);
    let limited = |options: &[&str], bytes: u64| -> (i32, String) {
        let mut cmd = Command::new(solver_bin());
        cmd.args(STOCK_PATH).args(options).arg(&cnf);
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
    // (a conflict limit: the search does not have to find the model, the
    // run only has to live)
    let base = ["--structenum=1", "--structenumdelay=0", "--lucky=0", "--preprocess=0", "--conflicts=2000"];
    let (mut survived, mut no_look, mut read, mut answered) = (0, 0, 0, 0);
    for mb in 8..=120u64 {
        let bytes = mb << 20;
        let (plain, _) = limited(&base, bytes);
        // (a signal ended it, or it could not even start)
        if plain != 10 && plain != 0 {
            continue;
        }
        survived += 1;
        let (code, out) = limited(&with(&base, &["--structenumwide=1"]), bytes);
        assert!(code == 10 || code == 0, "{} MiB: the run with the option ended with {} (without: {})", mb, code, plain);
        if code == 10 {
            assert!(satisfied(&cl, &out), "{} MiB: the model", mb);
        }
        let wide = statuses(&out, "structenumwide");
        let st = statuses(&out, "structenum");
        if wide.is_empty() {
            no_look += 1;
        } else {
            assert!(wide == vec!["read"] || wide == vec!["no-room"] || wide == vec!["stopped"], "{} MiB: {:?}", mb, wide);
            read += (wide[0] == "read") as u32;
        }
        if st.iter().any(|s| s == "model") {
            answered += 1;
        }
    }
    assert!(survived >= 40, "only {} limits left the run without the option alive", survived);
    assert!(no_look >= 1 && read >= 1 && answered >= 1, "{} limits without a look, {} with a read, {} with an answer", no_look, read, answered);
}

#[test]
fn the_option_is_off_by_default() {
    // with the binary's defaults (the enumeration is on) there is no line
    // of the look, and the run is the run that is given the 0
    let fx = Fixture::new("wide-default");
    let (vars, cl, _) = circuit(4, 3, 3, 0x9c3, 11, false);
    let cnf = fx.path("circuit.cnf");
    write_cnf(&cnf, vars, &cl);
    let shipped = common::run_shipped(&cnf, &[], &[]);
    let zero = common::run_shipped(&cnf, &["--structenumwide=0"], &[]);
    common::assert_same_trajectory(&shipped, &zero, "no option against the 0");
    assert!(statuses(&shipped.stdout, "structenumwide").is_empty());
    assert_eq!(shipped.status, "SATISFIABLE");
    // and given the 1, the look's line is there and the answer holds
    let on = common::run_shipped(&cnf, &["--structenumwide=1"], &[]);
    assert_eq!(on.status, "SATISFIABLE");
    assert!(!statuses(&on.stdout, "structenumwide").is_empty());
}
