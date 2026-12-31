// One VeriPB proof in the proof file (bead SAT-playground-m6x;
// src/proofmerge.rs). The SAT Competition checks a refutation with the one
// checker a team registers, on the input and the proof file alone. With
// `--veripb=1` the proof file of an UNSAT answer is one VeriPB proof, and
// tools/proof_gate.py checks it as the competition does: `veripb -u --cnf
// --elaborate`, then CakePB on the elaborated proof. Without the option the
// files are the DRAT proof and the stage's two sidecars, as before.
mod common;

use common::{solver_bin, Fixture, STOCK_PATH};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

struct Outcome {
    stdout: String,
    stderr: String,
    code: i32,
}

impl Outcome {
    fn answer(&self) -> &str {
        self.stdout.lines().find_map(|l| l.strip_prefix("s ")).unwrap_or("")
    }

    /// The fields of the `c veripb proof` line.
    fn line(&self) -> BTreeMap<String, String> {
        let mut m = BTreeMap::new();
        if let Some(rest) = self.stdout.lines().find_map(|l| l.strip_prefix("c veripb proof ")) {
            for tok in rest.split_whitespace() {
                if let Some((k, v)) = tok.split_once('=') {
                    m.insert(k.to_string(), v.to_string());
                }
            }
        }
        m
    }

    fn number(&self, name: &str) -> u64 {
        self.line().get(name).unwrap_or_else(|| panic!("no field {} in {:?}", name, self.line())).parse().unwrap()
    }

    /// The `-s` counters and the work-clock line, without the ones that
    /// measure time or memory.
    fn search(&self) -> BTreeMap<String, String> {
        let mut m = BTreeMap::new();
        let mut inside = false;
        for line in self.stdout.lines() {
            if line.contains("[ statistics ]") {
                inside = true;
                continue;
            }
            if inside && line.contains("[ ") && line.contains(" ]") {
                inside = false;
            }
            if let Some(rest) = line.strip_prefix("c workclock ") {
                m.insert("workclock".to_string(), rest.to_string());
            } else if inside {
                if let Some((name, tail)) = line.strip_prefix("c ").and_then(|r| r.split_once(':')) {
                    let name = name.trim();
                    if name == "process-time" || name.ends_with("seconds") || name == "maximum-resident-set-size" {
                        continue;
                    }
                    if let Some(first) = tail.split_whitespace().next() {
                        m.insert(name.to_string(), first.to_string());
                    }
                }
            }
        }
        m
    }
}

fn solve(cnf: &Path, proof: Option<&Path>, lists: &[&[&str]], file_bytes: Option<u64>) -> Outcome {
    solve_env(cnf, proof, lists, file_bytes, &[])
}

fn solve_env(cnf: &Path, proof: Option<&Path>, lists: &[&[&str]], file_bytes: Option<u64>, env: &[(&str, &str)]) -> Outcome {
    use std::os::unix::process::CommandExt as _;
    let mut cmd = Command::new(solver_bin());
    cmd.arg("-n");
    for list in lists {
        cmd.args(*list);
    }
    cmd.arg(cnf);
    if let Some(p) = proof {
        cmd.arg(p);
    }
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    for (k, v) in env {
        cmd.env(k, v);
    }
    if let Some(bytes) = file_bytes {
        unsafe {
            cmd.pre_exec(move || {
                libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                if libc::setrlimit(libc::RLIMIT_FSIZE, &r) != 0 {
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

fn sidecar(proof: &Path, suffix: &str) -> std::path::PathBuf {
    let mut s = proof.as_os_str().to_owned();
    s.push(suffix);
    s.into()
}

fn is_veripb(proof: &Path) -> bool {
    std::fs::read(proof).map(|b| b.starts_with(b"pseudo-Boolean proof version 3.0\n")).unwrap_or(false)
}

/// Only the proof file is left: the DRAT part and the stage's sidecars are
/// removed once the proof is written.
fn assert_one_file(proof: &Path, what: &str) {
    for suffix in [".drat", ".pbp", ".derived.cnf"] {
        assert!(!sidecar(proof, suffix).exists(), "{}: {} is left", what, suffix);
    }
}

const ON: &[&str] = &["--veripb=1"];

/// php(n) on kissat's own path: the DRAT lines become `rup` and `del spec`
/// lines, and the definitions that variable addition makes become `red`
/// lines with the new variable named `k<n>`. (php(5) has 30 variables;
/// variable addition makes the 31st.)
#[test]
fn kissat_alone_writes_one_checked_veripb_proof() {
    let fx = Fixture::new("veripb-stock");
    for n in [4, 5, 7] {
        let cnf = fx.path(&format!("php{}.cnf", n));
        common::php(n, &cnf);
        let proof = fx.path(&format!("php{}.proof", n));
        let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON], None);
        let what = format!("php({}) stock", n);
        assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}: {}", what, o.stderr);
        assert!(is_veripb(&proof), "{}: not a VeriPB proof", what);
        assert_eq!(o.number("stage_lines"), 0, "{}", what);
        assert!(o.number("rup") > 0, "{}", what);
        assert_one_file(&proof, &what);
        assert_eq!(gate(&cnf, &proof), "ok", "{}: the gate", what);
        if n >= 5 {
            assert!(o.number("red") > 0, "{}: no definition of a new variable: {:?}", what, o.line());
            let text = std::fs::read_to_string(&proof).unwrap();
            let first = (n + 1) * n + 1;
            assert!(text.contains(&format!("red 1 k{} ", first)), "{}: no red line for k{}", what, first);
        }
    }
}

/// The twin blocks (option factortwin) define a new variable for every
/// block: the definitions are `red` lines, and the proof is checked.
#[test]
fn the_twin_blocks_definitions_are_red_lines() {
    let fx = Fixture::new("veripb-twin");
    // the hierarchical pigeonhole of tests/factortwin.rs, m = 4, k = 0
    let m = 4usize;
    let n = 1usize << m;
    let var = |i: usize, c: usize| (1 + (i - 1) * n + c) as i64;
    let mut cls: Vec<Vec<i64>> = (0..n).map(|c| (1..=m).map(|i| var(i, c)).collect()).collect();
    for i in 1..=m {
        let sec = 1usize << i;
        let half = sec / 2;
        for s in (0..n).step_by(sec) {
            for a in s..s + half {
                for b in s + half..s + sec {
                    cls.push(vec![-var(i, a), -var(i, b)]);
                }
            }
        }
    }
    let cnf = fx.path("h4.cnf");
    let mut text = format!("p cnf {} {}\n", m * n, cls.len());
    for c in &cls {
        for l in c {
            text.push_str(&format!("{} ", l));
        }
        text.push_str("0\n");
    }
    std::fs::write(&cnf, text).unwrap();
    let proof = fx.path("h4.proof");
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, &["--factortwin=1", "--factortwinmin=1"], ON], None);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    assert!(o.stdout.lines().any(|l| l.starts_with("c factortwin status=rewritten")), "the step did not rewrite");
    assert!(o.number("red") > 0, "{:?}", o.line());
    assert_one_file(&proof, "twin");
    assert_eq!(gate(&cnf, &proof), "ok");
}

/// With the shipped defaults: a formula the stage refutes (its proof is the
/// whole proof, copied), and a formula where the stage derives clauses and
/// the search refutes it (the stage's proof, then the DRAT lines).
#[test]
fn the_stage_proof_comes_first() {
    let fx = Fixture::new("veripb-stage");
    let cnf = fx.path("php6.cnf");
    common::php(6, &cnf);
    let proof = fx.path("php6.proof");
    let o = solve(&cnf, Some(&proof), &[ON], None);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    assert_eq!(o.number("stage_refuted"), 1, "{:?}", o.line());
    assert_one_file(&proof, "php(6) defaults");
    assert_eq!(gate(&cnf, &proof), "ok", "php(6) defaults");

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cnf = root.join("tests/fixtures/lec_mult_DvW_11x10.cnf");
    let proof = fx.path("lec.proof");
    let o = solve(&cnf, Some(&proof), &[ON], None);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    assert_eq!(o.number("stage_refuted"), 0, "{:?}", o.line());
    assert!(o.number("stage_lines") > 0 && o.number("rup") > 0, "{:?}", o.line());
    assert_one_file(&proof, "lec_mult 11x10");
    assert_eq!(gate(&cnf, &proof), "ok", "lec_mult 11x10");
}

/// The option changes the files only: the search is the same, counter for
/// counter, on kissat's own path and with the shipped defaults.
#[test]
fn the_search_is_the_same_with_and_without_the_option() {
    let fx = Fixture::new("veripb-same");
    let cnf = fx.path("php8.cnf");
    common::php(8, &cnf);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lec = root.join("tests/fixtures/lec_mult_DvW_11x10.cnf");
    for (what, cnf, lists) in [("php(8) stock", cnf.as_path(), vec![STOCK_PATH]), ("lec_mult defaults", lec.as_path(), vec![])] {
        let mut with: Vec<&[&str]> = lists.clone();
        with.push(&["-s"]);
        let off = solve(cnf, Some(&fx.path("off.proof")), &with, None);
        with.push(ON);
        let on = solve(cnf, Some(&fx.path("on.proof")), &with, None);
        assert_eq!(on.answer(), off.answer(), "{}", what);
        let (a, b) = (on.search(), off.search());
        assert!(b.len() > 20, "{}: too few counters read: {:?}", what, b);
        assert_eq!(a, b, "{}: the search differs", what);
    }
}

/// A run that ends without a refutation leaves the proof file empty and no
/// DRAT part.
#[test]
fn no_refutation_leaves_an_empty_proof() {
    let fx = Fixture::new("veripb-none");
    let cnf = fx.path("sat.cnf");
    common::random_3sat(60, 3.0, 7, &cnf);
    let proof = fx.path("sat.proof");
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON], None);
    assert_eq!((o.code, o.answer()), (10, "SATISFIABLE"), "{}", o.stderr);
    assert_eq!(std::fs::metadata(&proof).unwrap().len(), 0);
    assert!(!sidecar(&proof, ".drat").exists());

    let cnf = fx.path("php9.cnf");
    common::php(9, &cnf);
    let proof = fx.path("php9.proof");
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON, &["--conflicts=100"]], None);
    assert_eq!((o.code, o.answer()), (0, "UNKNOWN"), "{}", o.stderr);
    assert_eq!(std::fs::metadata(&proof).unwrap().len(), 0);
    assert!(!sidecar(&proof, ".drat").exists());
}

/// A proof that cannot be written to its end backs no answer: with a limit
/// on the size of a file above the DRAT part's size and below the proof's,
/// the DRAT part is written whole and the proof is not.
#[test]
fn a_proof_that_cannot_be_written_whole_is_no_answer() {
    let fx = Fixture::new("veripb-cut");
    let cnf = fx.path("php7.cnf");
    common::php(7, &cnf);
    let drat = fx.path("php7.drat");
    let o = solve(&cnf, Some(&drat), &[STOCK_PATH], None);
    assert_eq!(o.code, 20);
    let x = std::fs::metadata(&drat).unwrap().len();
    let proof = fx.path("php7.proof");
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 20);
    let y = std::fs::metadata(&proof).unwrap().len();
    assert!(x < y / 2, "the DRAT part ({} bytes) should be well below the proof ({} bytes)", x, y);
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON], Some((x + y) / 2));
    assert_eq!(o.answer(), "", "an answer beside a proof cut short:\n{}", o.stdout);
    assert_eq!(o.code, 1, "{}", o.stderr);
    assert!(o.stderr.contains("the VeriPB proof could not be written"), "{}", o.stderr);
    assert_eq!(std::fs::metadata(&proof).unwrap().len(), 0, "a part of a proof is left");
}

/// Where the option cannot work, the run does not start.
#[test]
fn the_option_is_refused_where_it_cannot_work() {
    let fx = Fixture::new("veripb-refused");
    let cnf = fx.path("php4.cnf");
    common::php(4, &cnf);
    let o = solve(&cnf, Some(Path::new("-")), &[ON], None);
    assert_eq!(o.code, 1, "proof on stdout: {}", o.stdout);
    assert!(o.stderr.contains("<stdout>"), "{}", o.stderr);
    let o = solve(&cnf, Some(&fx.path("p.gz")), &[ON], None);
    assert_eq!(o.code, 1, "compressed proof: {}", o.stdout);
    assert!(o.stderr.contains("compressed"), "{}", o.stderr);
    // the DRAT part would be the input file
    let named = fx.path("p.drat");
    std::fs::copy(&cnf, &named).unwrap();
    let o = solve(&named, Some(&fx.path("p")), &[ON], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stderr.contains("DRAT part") && o.stderr.contains("is the input file"), "{}", o.stderr);
    assert_eq!(std::fs::read(&named).unwrap(), std::fs::read(&cnf).unwrap(), "the input was written to");
    let o = solve(&cnf, Some(&fx.path("q")), &[ON, &["--inccnf=1"]], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    // A named pipe: the proof file is written twice (emptied at the start,
    // then the merged proof at the end), and a pipe's reader would have had
    // the first part only. A reader that does not block is held open, so
    // that a solver that opened the pipe would not hang the test.
    let fifo = fx.path("p.fifo");
    let name = std::ffi::CString::new(fifo.to_str().unwrap()).unwrap();
    assert_eq!(unsafe { libc::mkfifo(name.as_ptr(), 0o600) }, 0, "mkfifo");
    let reader = unsafe { libc::open(name.as_ptr(), libc::O_RDONLY | libc::O_NONBLOCK) };
    assert!(reader >= 0, "open the pipe for reading");
    let o = solve(&cnf, Some(&fifo), &[ON], None);
    unsafe { libc::close(reader) };
    assert_eq!(o.code, 1, "proof to a pipe: {}", o.stdout);
    assert!(o.stderr.contains("not a regular file"), "{}", o.stderr);
}

/// The proof's three parts (PROOF.drat, PROOF.pbp, PROOF.derived.cnf) are
/// this run's: a part that is, by name, link or inode, the proof file, the
/// input or the file behind a standard stream is refused before anything is
/// written, a link elsewhere and an earlier run's stage proof are removed at
/// the start (the link, not the file it names), and a part that cannot be
/// removed stops the run (Codex review of bead m6x, rounds 1 and 2: the rule
/// of the stage's own sidecars). The formula is the four two-literal clauses
/// over two variables, refuted by kissat alone.
#[test]
fn the_proof_parts_are_this_runs() {
    use std::os::unix::fs::{symlink, PermissionsExt as _};
    let fx = Fixture::new("veripb-parts");
    let cnf = fx.path("four.cnf");
    let four = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
    std::fs::write(&cnf, four).unwrap();
    // the DRAT part a link to the proof file
    let p = fx.path("p1");
    symlink(&p, sidecar(&p, ".drat")).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stderr.contains("is the proof file"), "{}", o.stderr);
    // the DRAT part a link to /dev/null, the file behind the run's stdin
    // (Command::output gives the child /dev/null): refused, the link stays
    let p = fx.path("p2");
    symlink("/dev/null", sidecar(&p, ".drat")).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!((o.code, o.answer()), (1, ""), "{}", o.stdout);
    assert!(o.stderr.contains("is the file behind this process's stdin"), "{}", o.stderr);
    assert!(std::fs::symlink_metadata(sidecar(&p, ".drat")).is_ok(), "the link was removed");
    // the DRAT part a link to a file of no use to the run: the link goes, the
    // file it names is left as it was, and the proof is this run's
    let p = fx.path("p2b");
    let elsewhere = fx.path("elsewhere.txt");
    std::fs::write(&elsewhere, "keep\n").unwrap();
    symlink(&elsewhere, sidecar(&p, ".drat")).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    assert!(o.number("rup") > 0, "{:?}", o.line());
    assert_eq!(gate(&cnf, &p), "ok");
    assert!(std::fs::symlink_metadata(sidecar(&p, ".drat")).is_err(), "the DRAT part stays");
    assert_eq!(std::fs::read_to_string(&elsewhere).unwrap(), "keep\n", "the file behind the link was written to");
    // the DRAT part a hard link to the input
    let p = fx.path("p3");
    std::fs::hard_link(&cnf, sidecar(&p, ".drat")).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stderr.contains("is the input file"), "{}", o.stderr);
    assert_eq!(std::fs::read_to_string(&cnf).unwrap(), four, "the input was written to");
    // the input named as the stage proof of the proof file
    let q = fx.path("q");
    let named = sidecar(&q, ".pbp");
    std::fs::write(&named, four).unwrap();
    let o = solve(&named, Some(&q), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stderr.contains("stage proof") && o.stderr.contains("is the input file"), "{}", o.stderr);
    assert_eq!(std::fs::read_to_string(&named).unwrap(), four, "the input was removed or written to");
    // an earlier run's stage proof, a refutation of its own, with the stage
    // off: it goes, and the proof is this run's
    let p = fx.path("p4");
    let stale = "pseudo-Boolean proof version 3.0\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n";
    std::fs::write(sidecar(&p, ".pbp"), stale).unwrap();
    std::fs::write(sidecar(&p, ".derived.cnf"), "p cnf 2 1\n0\n").unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    assert_eq!((o.number("stage_lines"), o.number("stage_refuted")), (0, 0), "{:?}", o.line());
    assert_ne!(std::fs::read_to_string(&p).unwrap(), stale);
    assert_eq!(gate(&cnf, &p), "ok");
    // one that cannot be removed stops the run (a folder by that name)
    let p = fx.path("p5");
    std::fs::create_dir(sidecar(&p, ".pbp")).unwrap();
    std::fs::write(sidecar(&p, ".pbp").join("x"), stale).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stderr.contains("can not remove the earlier stage proof"), "{}", o.stderr);
    assert_eq!(o.answer(), "", "{}", o.stdout);
    // (a proof file in a folder that is not writable is refused by kissat's
    // own check before any of this)
    let dir = fx.path("ro");
    std::fs::create_dir(&dir).unwrap();
    let p = dir.join("p6");
    std::fs::write(&p, "").unwrap();
    std::fs::write(sidecar(&p, ".pbp"), stale).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
    let o = solve(&cnf, Some(&p), &[STOCK_PATH, ON], None);
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!((o.code, o.answer()), (1, ""), "{}", o.stdout);
    assert_eq!(std::fs::read_to_string(sidecar(&p, ".pbp")).unwrap(), stale);
}

/// A part of the proof may not be a file of the policy layer either: the
/// weights file of a learned policy (SAT_POLICY) or a path the wrapper
/// reserved (SAT_POLICY_LOG_RESERVED). The run is refused and the file is
/// left as it was (Codex review of bead m6x, round 2).
#[test]
fn the_proof_parts_are_not_the_policy_files() {
    let fx = Fixture::new("veripb-policy");
    let cnf = fx.path("four.cnf");
    std::fs::write(&cnf, "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n").unwrap();
    const EPOCHS: &str = "50000,200000";
    // a weights file as tests/policy_net.rs makes one, from the layout of a
    // stock run's log, named as the DRAT part of the proof p7
    let r3 = fx.path("r3.cnf");
    common::random_3sat(250, 4.26, 1, &r3);
    let log = fx.path("layout.log");
    let plain = common::run(&r3, &[], &[("SAT_POLICY", "stock"), ("SAT_POLICY_EPOCH_TICKS", EPOCHS), ("SAT_POLICY_LOG", log.to_str().unwrap())]);
    assert_eq!(plain.status, "SATISFIABLE");
    let p = fx.path("p7");
    let net = sidecar(&p, ".drat");
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tools/rl/policy_net.py");
    let made = Command::new("python3")
        .arg(script)
        .arg("--fixture")
        .arg(&log)
        .arg(&net)
        .arg("--seed")
        .arg("1")
        .arg("--stock-bias")
        .arg("1000")
        .output()
        .expect("python3 tools/rl/policy_net.py --fixture");
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let weights = std::fs::read(&net).unwrap();
    // the weights file loads: the same run with another proof answers
    let o = solve_env(&cnf, Some(&fx.path("other")), &[STOCK_PATH, ON], None,
        &[("SAT_POLICY", net.to_str().unwrap()), ("SAT_POLICY_EPOCH_TICKS", EPOCHS)]);
    assert_eq!((o.code, o.answer()), (20, "UNSATISFIABLE"), "{}", o.stderr);
    let o = solve_env(&cnf, Some(&p), &[STOCK_PATH, ON], None,
        &[("SAT_POLICY", net.to_str().unwrap()), ("SAT_POLICY_EPOCH_TICKS", EPOCHS)]);
    assert_eq!((o.code, o.answer()), (1, ""), "{}", o.stdout);
    assert!(o.stderr.contains("is the weights file"), "{}", o.stderr);
    assert_eq!(std::fs::read(&net).unwrap(), weights, "the weights file was removed or written to");
    // a path the wrapper reserved, named as the stage proof of the proof p8
    let p = fx.path("p8");
    let kept = sidecar(&p, ".pbp");
    std::fs::write(&kept, "the wrapper's\n").unwrap();
    let o = solve_env(&cnf, Some(&p), &[STOCK_PATH, ON], None, &[("SAT_POLICY_LOG_RESERVED", kept.to_str().unwrap())]);
    assert_eq!((o.code, o.answer()), (1, ""), "{}", o.stdout);
    assert!(o.stderr.contains("is the wrapper-reserved file"), "{}", o.stderr);
    assert_eq!(std::fs::read_to_string(&kept).unwrap(), "the wrapper's\n");
}

/// The gate rejects a proof that is wrong: a clause over a variable that
/// occurs nowhere, and a deletion of a clause the proof does not hold.
#[test]
fn the_gate_rejects_a_wrong_proof() {
    let fx = Fixture::new("veripb-wrong");
    let cnf = fx.path("php5.cnf");
    common::php(5, &cnf);
    let proof = fx.path("php5.proof");
    let o = solve(&cnf, Some(&proof), &[STOCK_PATH, ON], None);
    assert_eq!(o.code, 20);
    let text = std::fs::read_to_string(&proof).unwrap();
    let (head, body) = text.split_once('\n').unwrap();
    let bad = fx.path("bad1.proof");
    std::fs::write(&bad, format!("{}\nrup 1 x999 >= 1 ;\n{}", head, body)).unwrap();
    assert!(gate(&cnf, &bad).starts_with("FAIL:VeriPB rejected"), "{}", gate(&cnf, &bad));
    let bad = fx.path("bad2.proof");
    std::fs::write(&bad, format!("{}\ndel spec 1 x1 1 x2 1 x3 >= 1 ;\n{}", head, body)).unwrap();
    assert!(gate(&cnf, &bad).starts_with("FAIL:VeriPB rejected"), "{}", gate(&cnf, &bad));
}

/// The process `parent` started under the name `name`, if there is one: read
/// from /proc, the field after the name in `/proc/PID/stat` is the parent.
fn child_named(parent: u32, name: &str) -> Option<i32> {
    for entry in std::fs::read_dir("/proc").ok()?.flatten() {
        let Some(pid) = entry.file_name().to_str().and_then(|s| s.parse::<i32>().ok()) else {
            continue;
        };
        let Ok(stat) = std::fs::read_to_string(format!("/proc/{}/stat", pid)) else {
            continue;
        };
        let (Some(open), Some(close)) = (stat.find('('), stat.rfind(')')) else {
            continue;
        };
        let comm = &stat[open + 1..close];
        let ppid = stat[close + 1..].split_whitespace().nth(1).and_then(|s| s.parse::<u32>().ok());
        if comm == name && ppid == Some(parent) {
            return Some(pid);
        }
    }
    None
}

/// The competition's wrapper, run.sh, passes `--veripb=1` (bead m6x, the
/// owner's choice of 2026-12-30): an UNSAT answer leaves one VeriPB proof in
/// proof.out and no part beside it, whether the stage or the search refuted
/// the formula; `--veripb=0` in SAT_EXTRA_ARGS gives the DRAT proof back; a
/// model and a run stopped by a signal leave no proof; and no file the run
/// must not touch is removed or written over, even one with a part's name
/// (Codex review of route B, rounds 1 and 2). The wrapper is a copy of
/// run.sh in the fixture, beside the binary cargo built for this test run.
#[test]
fn the_wrapper_writes_one_veripb_proof() {
    let fx = Fixture::new("veripb-wrapper");
    let home = fx.path("wrapper");
    std::fs::create_dir_all(home.join("target/release")).unwrap();
    let script = home.join("run.sh");
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("run.sh"), &script).unwrap();
    std::os::unix::fs::symlink(solver_bin(), home.join("target/release/sat-solver")).unwrap();
    let wrapper = |cnf: &Path, outdir: &Path, extra: &str, env: &[(&str, &Path)]| -> Command {
        let mut cmd = Command::new("bash");
        for key in common::SOLVER_ENV_VARS {
            cmd.env_remove(key);
        }
        cmd.arg(&script).arg(cnf).arg(outdir).env("SAT_EXTRA_ARGS", extra);
        for (k, v) in env {
            cmd.env(k, v);
        }
        cmd
    };
    let answer = |o: &std::process::Output| -> String {
        String::from_utf8_lossy(&o.stdout).lines().find_map(|l| l.strip_prefix("s ")).unwrap_or("").to_string()
    };
    let parts = |outdir: &Path| -> Vec<&str> {
        ["proof.out.drat", "proof.out.pbp", "proof.out.derived.cnf"].into_iter().filter(|n| outdir.join(n).exists()).collect()
    };
    let status = |outdir: &Path| std::fs::read_to_string(outdir.join("status.txt")).unwrap_or_default().trim().to_string();
    let stock = STOCK_PATH.join(" ");

    // refuted by the stage (php(6) with the shipped defaults: the symmetry
    // pass) and by the search (php(6) on kissat's own path)
    let php6 = fx.path("php6.cnf");
    common::php(6, &php6);
    for (what, extra) in [("defaults", String::new()), ("stock", stock.clone())] {
        let out = fx.path(&format!("out-{}", what));
        let o = wrapper(&php6, &out, &extra, &[]).output().expect("run run.sh");
        assert_eq!(answer(&o), "UNSATISFIABLE", "{}: {}", what, String::from_utf8_lossy(&o.stderr));
        assert_eq!(status(&out), "UNSAT", "{}", what);
        let proof = out.join("proof.out");
        assert!(is_veripb(&proof), "{}: proof.out is not one VeriPB proof", what);
        assert!(parts(&out).is_empty(), "{}: parts left: {:?}", what, parts(&out));
        assert_eq!(gate(&php6, &proof), "ok", "{}: the gate", what);
    }

    // --veripb=0 after the wrapper's own option: the DRAT proof
    let out = fx.path("out-drat");
    let o = wrapper(&php6, &out, &format!("{} --veripb=0", stock), &[]).output().expect("run run.sh");
    assert_eq!(answer(&o), "UNSATISFIABLE");
    let proof = out.join("proof.out");
    assert!(proof.exists() && !is_veripb(&proof), "--veripb=0: not the DRAT proof");
    assert!(parts(&out).is_empty(), "--veripb=0: parts left: {:?}", parts(&out));
    assert_eq!(gate(&php6, &proof), "ok", "--veripb=0: the gate");

    // a policy log beside the run (the binary keeps the log off the parts by
    // itself; listing the parts in SAT_POLICY_LOG_RESERVED made it refuse them)
    let out = fx.path("out-log");
    let log = fx.path("policy.log");
    let o = wrapper(&php6, &out, &stock, &[("SAT_POLICY_LOG", &log)]).output().expect("run run.sh");
    assert_eq!(answer(&o), "UNSATISFIABLE", "with a policy log: {}", String::from_utf8_lossy(&o.stderr));
    assert!(is_veripb(&out.join("proof.out")) && parts(&out).is_empty());
    assert_eq!(gate(&php6, &out.join("proof.out")), "ok", "with a policy log: the gate");
    assert!(log.exists(), "the policy log was not written");

    // a model: no proof, and the binary removes its DRAT part (the stage's
    // two files stay, as they do with --veripb=0)
    let sat = fx.path("sat.cnf");
    common::random_3sat(60, 3.0, 1, &sat);
    let out = fx.path("out-sat");
    let o = wrapper(&sat, &out, "", &[]).output().expect("run run.sh");
    assert_eq!(answer(&o), "SATISFIABLE");
    assert_eq!(status(&out), "SAT");
    assert!(!out.join("proof.out").exists(), "a model: proof.out is left");
    assert!(!out.join("proof.out.drat").exists(), "a model: the DRAT part is left");

    // files with a part's name that are not the run's own stay: the input
    // (the binary refuses to run; with --veripb=0 it answers), and the policy
    // log with --veripb=0 (the binary writes it there)
    let sat_text = std::fs::read_to_string(&sat).unwrap();
    for (what, part, extra) in [
        ("pbp", "proof.out.pbp", ""),
        ("derived", "proof.out.derived.cnf", ""),
        ("drat", "proof.out.drat", ""),
        ("drat-off", "proof.out.drat", "--veripb=0"),
    ] {
        let out = fx.path(&format!("out-input-{}", what));
        std::fs::create_dir_all(&out).unwrap();
        let input = out.join(part);
        std::fs::write(&input, &sat_text).unwrap();
        let o = wrapper(&input, &out, extra, &[]).output().expect("run run.sh");
        assert_eq!(std::fs::read_to_string(&input).unwrap_or_default(), sat_text, "the input {} was touched ({:?})", part, answer(&o));
    }
    let out = fx.path("out-log-drat");
    std::fs::create_dir_all(&out).unwrap();
    let log = out.join("proof.out.drat");
    let o = wrapper(&sat, &out, "--veripb=0", &[("SAT_POLICY_LOG", &log)]).output().expect("run run.sh");
    assert_eq!(answer(&o), "SATISFIABLE", "{}", String::from_utf8_lossy(&o.stderr));
    assert!(log.exists() && std::fs::metadata(&log).unwrap().len() > 0, "the policy log named proof.out.drat was removed");

    // the wrapper's stdout redirected to a part's path: the binary cannot see
    // it behind the pipe to tee; the wrapper names it, and the binary refuses
    // to start rather than remove it
    let out = fx.path("out-stdout");
    std::fs::create_dir_all(&out).unwrap();
    let captured = out.join("proof.out.drat");
    let file = std::fs::File::create(&captured).unwrap();
    let o = wrapper(&php6, &out, "", &[]).stdout(file).output().expect("run run.sh");
    assert!(captured.exists(), "the wrapper's stdout file was removed");
    assert_eq!(status(&out), "UNKNOWN", "a stdout file at a part's path: the run must not start");
    assert!(String::from_utf8_lossy(&o.stderr).contains("wrapper-reserved"), "{}", String::from_utf8_lossy(&o.stderr));

    // a list of reserved files set by the caller is kept beside the
    // wrapper's own (Codex review of route B, round 3: replacing it removed
    // a part the caller had reserved): a part named there is refused and
    // stays, and a list that names another file leaves the run as it is
    let out = fx.path("out-inherited");
    std::fs::create_dir_all(&out).unwrap();
    let kept = out.join("proof.out.drat");
    std::fs::write(&kept, "the caller's file\n").unwrap();
    let o = wrapper(&php6, &out, "", &[("SAT_POLICY_LOG_RESERVED", &kept)]).output().expect("run run.sh");
    assert_eq!(std::fs::read_to_string(&kept).unwrap_or_default(), "the caller's file\n", "a part the caller reserved was touched");
    assert_eq!(status(&out), "UNKNOWN", "a part the caller reserved: the run must not start");
    assert!(String::from_utf8_lossy(&o.stderr).contains("wrapper-reserved"), "{}", String::from_utf8_lossy(&o.stderr));
    let out = fx.path("out-inherited-other");
    let elsewhere = fx.path("elsewhere.txt");
    let o = wrapper(&php6, &out, "", &[("SAT_POLICY_LOG_RESERVED", &elsewhere)]).output().expect("run run.sh");
    assert_eq!(answer(&o), "UNSATISFIABLE", "{}", String::from_utf8_lossy(&o.stderr));
    assert!(is_veripb(&out.join("proof.out")) && parts(&out).is_empty(), "a caller's list that names another file: not one VeriPB proof");

    // stopped by a signal while it searches (php(12) on kissat's own path
    // takes about a minute): the answer is UNKNOWN and proof.out goes (the
    // binary's DRAT part stays: nothing but the binary knows it is its own)
    let php12 = fx.path("php12.cnf");
    common::php(12, &php12);
    let out = fx.path("out-signal");
    let mut child = wrapper(&php12, &out, &stock, &[])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("start run.sh");
    let started = std::time::Instant::now();
    let solver = loop {
        if let Some(pid) = child_named(child.id(), "sat-solver") {
            if out.join("proof.out.drat").exists() {
                break pid;
            }
        }
        assert!(started.elapsed().as_secs() < 60, "the solver did not start");
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    std::thread::sleep(std::time::Duration::from_millis(300));
    assert_eq!(unsafe { libc::kill(solver, libc::SIGTERM) }, 0);
    let code = child.wait().expect("wait for run.sh");
    assert!(code.success(), "run.sh: {:?}", code);
    assert_eq!(status(&out), "UNKNOWN");
    assert!(!out.join("proof.out").exists(), "a signal: proof.out is left");
}
