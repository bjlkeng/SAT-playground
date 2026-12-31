// The room for the empty clause of a refutation, under real address-space
// limits (bead SAT-playground-8e2).
//
// A pass that refutes the formula hands the search an empty clause: one
// more entry in the list of derived clauses and, with a proof file, one
// more kept line of its VeriPB proof. Both lists can need a doubling just
// then, after the proof's first line is written, so every such pass asks
// `structure::room_for` before it writes the first line of its
// refutation, and a "no" ends the pass as its no-room ending: nothing
// written that derives the empty clause, nothing handed over, the search
// goes on.
//
// `sweep` runs one formula that a pass refutes, on the stock path with
// the pass's own options, under real limits: a megabyte apart from the
// least under which the solver starts at all until the pass has all the
// room it wants at three limits in a row, then 16 KB apart over the
// megabyte on each side of the least limit at which the pass refutes
// (where it gets as far as its last questions). At every limit the run
//   - answers "unsatisfiable", and its proof goes through
//     tools/proof_gate.py (each different proof once), refuted by the pass
//     or by the search after the pass or the stage stood aside for lack of
//     room; or
//   - dies on an allocation that failed while no step ran (the formula
//     being read, or the search), and only below an eighth above the least
//     limit under which the run with the pass off answers.
// Any other end fails: a model, "unknown", an abort that is no failed
// allocation, or one in a step. The sweep has to see the pass refute and
// the pass (or the stage) stand aside for lack of room.
//
// `ROOM_EMPTY_SOLVER` names another binary to sweep (the build before the
// change, to see which sweeps fail without it); by default the binary that
// cargo built.

use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const MB: u64 = 1 << 20;
/// The fine step near the window (a sweep a megabyte apart once missed a
/// window of 96 KB).
pub const FINE: u64 = 16 << 10;

/// The binary under test.
pub fn binary() -> String {
    std::env::var("ROOM_EMPTY_SOLVER").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| super::solver_bin().to_string())
}

/// The process has no address-space limit of its own.
pub fn no_limit_of_our_own() -> bool {
    let mut r = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) == 0 && r.rlim_cur == libc::RLIM_INFINITY }
}

pub struct Outcome {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// The proof file and the stage's two files beside it.
fn proof_files(proof: &Path) -> [PathBuf; 3] {
    let s = proof.to_str().unwrap();
    [proof.to_path_buf(), PathBuf::from(format!("{}.pbp", s)), PathBuf::from(format!("{}.derived.cnf", s))]
}

/// One run on the stock path with `options` after it (the later option
/// wins), a proof file (the files of an earlier run removed first) and an
/// optional real address-space limit in bytes.
pub fn solve(cnf: &Path, options: &[&str], proof: &Path, address_space: Option<u64>) -> Outcome {
    for p in proof_files(proof) {
        let _ = std::fs::remove_file(p);
    }
    let mut cmd = Command::new(binary());
    cmd.args(super::STOCK_PATH).args(options).arg(cnf).arg(proof);
    for key in super::SOLVER_ENV_VARS {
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
    Outcome {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// tools/proof_gate.py on the proof of the last run, each different proof
/// (the three files together) once.
struct Gate {
    seen: HashMap<u64, String>,
    calls: usize,
}

impl Gate {
    fn verdict(&mut self, cnf: &Path, proof: &Path) -> String {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        for p in proof_files(proof) {
            std::fs::read(&p).ok().hash(&mut h);
        }
        let key = h.finish();
        if let Some(v) = self.seen.get(&key) {
            return v.clone();
        }
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let out = Command::new("python3").arg(root.join("tools/proof_gate.py")).arg(cnf).arg(proof).output().expect("run proof_gate.py");
        let v = String::from_utf8_lossy(&out.stdout).trim().to_string();
        self.calls += 1;
        self.seen.insert(key, v.clone());
        v
    }
}

/// The run stood aside somewhere for lack of room: a pass's or the stage's
/// line says so, or the memory guard's exit line.
fn short(o: &Outcome) -> bool {
    o.stdout.lines().any(|l| l.contains("status=no-room") || l.contains("status=short-of-room") || l.contains("no-room for the empty clause") || l.starts_with("c room "))
}

/// Any line about room at all (also the steps' exit line).
fn any_room_line(o: &Outcome) -> bool {
    short(o) || o.stdout.lines().any(|l| l.starts_with("c room"))
}

fn tail(o: &Outcome) -> String {
    let lines: Vec<&str> = o.stdout.lines().filter(|l| l.starts_with("c struct") || l.starts_with("c room") || l.starts_with("s ")).collect();
    format!("{}\nstderr:\n{}", lines[lines.len().saturating_sub(20)..].join("\n"), o.stderr)
}

/// The least limit (bytes, to within `step`) from `low` up under which
/// `ok` holds, by bisection; `high` must hold.
fn least(ok: &dyn Fn(u64) -> bool, low: u64, high: u64, step: u64) -> u64 {
    let (mut low, mut high) = (low / step, high / step);
    assert!(ok(high * step), "nothing holds under {} MB", (high * step) >> 20);
    if ok(low * step) {
        return low * step;
    }
    while high - low > 1 {
        let mid = (low + high) / 2;
        if ok(mid * step) {
            high = mid;
        } else {
            low = mid;
        }
    }
    high * step
}

/// The sweep of the top of this file, for a formula `cnf` without a model
/// that the pass refutes with `options`; `refuted` are texts that are all
/// in its output when the pass refuted.
pub fn sweep(fx: &super::Fixture, name: &str, cnf: &Path, options: &[&str], refuted: &[&str]) {
    if !no_limit_of_our_own() {
        eprintln!("skipped: this process runs under an address-space limit");
        return;
    }
    let proof = fx.path(&format!("{}.proof", name));
    let by_pass = |o: &Outcome| o.code == 20 && refuted.iter().all(|t| o.stdout.contains(t));
    let mut gate = Gate { seen: HashMap::new(), calls: 0 };
    // no limit: the pass refutes the formula, and the gate confirms it
    let free = solve(cnf, options, &proof, None);
    assert!(by_pass(&free), "{}, no limit: not refuted by the pass:\n{}", name, tail(&free));
    assert!(!any_room_line(&free), "{}, no limit: a line about room:\n{}", name, tail(&free));
    assert_eq!(gate.verdict(cnf, &proof), "ok", "{}, no limit: the gate", name);
    // the least limit under which the solver starts at all, and the least
    // under which the run with the pass off (the stock path) answers
    let one = fx.path(&format!("{}-one.cnf", name));
    std::fs::write(&one, "p cnf 1 1\n1 0\n").unwrap();
    let start = least(&|b| solve(&one, &[], &proof, Some(b)).code == 10, MB, 256 * MB, MB);
    let floor = least(&|b| solve(cnf, &[], &proof, Some(b)).code == 20, start, 4096 * MB, MB);
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let check = |bytes: u64, seen: &mut BTreeMap<String, usize>, gate: &mut Gate| -> Outcome {
        let o = solve(cnf, options, &proof, Some(bytes));
        let here = format!("{} under {} KB (the pass off needs {} KB)", name, bytes >> 10, floor >> 10);
        let kind = match o.code {
            20 => {
                assert!(o.stdout.lines().any(|l| l == "s UNSATISFIABLE"), "{}: no UNSATISFIABLE line:\n{}", here, tail(&o));
                let verdict = gate.verdict(cnf, &proof);
                assert_eq!(verdict, "ok", "{}: the gate:\n{}", here, tail(&o));
                if by_pass(&o) {
                    "refuted by the pass"
                } else if short(&o) {
                    "stood aside for lack of room, refuted by the search"
                } else {
                    "refuted by the search"
                }
            }
            -1 => {
                assert!(o.stderr.contains("memory allocation of"), "{}: an abort that is no failed allocation:\n{}", here, tail(&o));
                let step = o.stdout.lines().rev().find_map(|l| l.strip_prefix("c room-failed step=")).and_then(|l| l.split_whitespace().next()).unwrap_or("no line");
                assert_eq!(step, "none", "{}: died in a step:\n{}", here, tail(&o));
                assert!(bytes < floor + floor / 8 + MB, "{}: died, and the run with the pass off answers from {} KB:\n{}", here, floor >> 10, tail(&o));
                "died while no step ran"
            }
            _ => panic!("{}: exit code {}, neither \"unsatisfiable\" nor a failed allocation:\n{}", here, o.code, tail(&o)),
        };
        *seen.entry(kind.to_string()).or_default() += 1;
        o
    };
    // a megabyte apart until the pass has all the room it wants three times in a row
    let (mut bytes, mut quiet, mut edge) = (start, 0, None);
    while quiet < 3 {
        assert!(bytes < 4096 * MB, "{}: still short of room at 4 GB: {:?}", name, seen);
        let o = check(bytes, &mut seen, &mut gate);
        if by_pass(&o) && edge.is_none() {
            edge = Some(bytes);
        }
        quiet = if by_pass(&o) && !any_room_line(&o) { quiet + 1 } else { 0 };
        bytes += MB;
    }
    let top = bytes - MB;
    // 16 KB apart over the megabyte on each side of the first limit at
    // which the pass refuted
    let edge = edge.expect("the pass refuted at the end of the sweep");
    let fine_from = edge.saturating_sub(MB).max(start);
    let mut b = fine_from;
    while b <= edge + MB {
        if (b - start) % MB != 0 {
            check(b, &mut seen, &mut gate);
        }
        b += FINE;
    }
    eprintln!(
        "{}: {} at limits {} to {} MB a megabyte apart and {} to {} KB 16 KB apart; the solver starts under {} MB, the pass off answers under {} KB, the pass first refutes under {} KB; {} proofs through the gate; outcomes {:?}",
        name,
        binary(),
        start >> 20,
        top >> 20,
        fine_from >> 10,
        (edge + MB) >> 10,
        start >> 20,
        floor >> 10,
        edge >> 10,
        gate.calls,
        seen
    );
    assert!(seen.get("refuted by the pass").copied().unwrap_or(0) > 0, "{}: the pass never refuted: {:?}", name, seen);
    assert!(seen.get("stood aside for lack of room, refuted by the search").copied().unwrap_or(0) > 0, "{}: the pass never stood aside for lack of room: {:?}", name, seen);
}
