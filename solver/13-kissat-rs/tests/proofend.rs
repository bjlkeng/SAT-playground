// A DRAT proof whose end cannot be written (bead SAT-playground-d96.106).
// kissat ignores the results of its last fflush and of fclose, and the port
// did the same, so a run could print `s UNSATISFIABLE` beside a proof file
// that was cut short (a disk that is full at the last moment, a file-size
// limit). Not in kissat: such a run prints no answer.
mod common;

use common::Fixture;
use std::path::Path;
use std::process::Output;

/// The solver with a proof file. With `bytes`, the process may write that many
/// bytes to a file and no more: a write past them fails with an error.
fn run_limited(lists: &[&[&str]], cnf: &Path, proof: &Path, bytes: Option<u64>) -> Output {
    use std::os::unix::process::CommandExt as _;
    let mut cmd = std::process::Command::new(common::solver_bin());
    for list in lists {
        cmd.args(*list);
    }
    cmd.arg(cnf).arg(proof);
    for key in common::SOLVER_ENV_VARS {
        cmd.env_remove(key);
    }
    if let Some(bytes) = bytes {
        unsafe {
            cmd.pre_exec(move || {
                // an error instead of a signal that ends the process
                libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
                let r = libc::rlimit { rlim_cur: bytes as libc::rlim_t, rlim_max: bytes as libc::rlim_t };
                if libc::setrlimit(libc::RLIMIT_FSIZE, &r) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    cmd.output().unwrap()
}

/// kissat's own path, the model not printed.
fn stock(cnf: &Path, proof: &Path, bytes: Option<u64>) -> Output {
    run_limited(&[&["-n"], common::STOCK_PATH], cnf, proof, bytes)
}

fn answer(out: &Output) -> Option<String> {
    String::from_utf8_lossy(&out.stdout).lines().find(|l| l.starts_with("s ")).map(|l| l.to_string())
}

fn gate(cnf: &Path, proof: &Path) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = std::process::Command::new("python3")
        .arg(root.join("tools/proof_gate.py"))
        .arg(cnf)
        .arg(proof)
        .output()
        .expect("run proof_gate.py");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn size(path: &Path) -> u64 {
    std::fs::metadata(path).unwrap().len()
}

/// Five pigeons in four holes on kissat's own path: a proof of a few hundred
/// bytes, which stays in the file's buffer until the last flush. With every
/// limit below the proof's size the answer has to go: the file holds a part of
/// the proof only. Before the fix the run printed `s UNSATISFIABLE` with exit
/// code 20 at every one of these limits.
#[test]
fn a_proof_cut_off_at_any_byte_is_no_answer() {
    let fx = Fixture::new("proofend-small");
    let cnf = fx.path("php4.cnf");
    let proof = fx.path("proof.out");
    common::php(4, &cnf);
    let out = stock(&cnf, &proof, None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(out.status.code(), Some(20));
    assert_eq!(gate(&cnf, &proof), "ok");
    let whole = size(&proof);
    assert!(whole > 16 && whole < 8192, "the test needs a proof that fits the file's buffer, not {} bytes", whole);
    // the limit that just fits changes nothing
    let out = stock(&cnf, &proof, Some(whole));
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(out.status.code(), Some(20));
    assert_eq!(size(&proof), whole);
    assert_eq!(gate(&cnf, &proof), "ok");
    for limit in 0..whole {
        let out = stock(&cnf, &proof, Some(limit));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(answer(&out), None, "limit {} of {}: an answer beside a cut proof", limit, whole);
        assert_eq!(out.status.code(), Some(1), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(stderr.contains("the proof could not be written to its end"), "limit {} of {}:\n{}", limit, whole, stderr);
        assert_eq!(size(&proof), limit, "limit {} of {}", limit, whole);
    }
}

/// Nine pigeons in eight holes: a proof of a third of a megabyte. Its bytes go
/// to the file in one piece at the end of the run, larger than the file's
/// buffer. Before this change a limit within the proof's last 8,191 bytes gave
/// the answer beside a cut proof (the rest of the piece went into the buffer),
/// and a smaller limit was a fatal error, as in kissat. Now the last piece of a
/// run is not fatal: no limit below the proof's size leaves an answer, and the
/// run ends with the error line and exit code 1.
#[test]
fn a_large_proof_cut_off_is_no_answer() {
    let fx = Fixture::new("proofend-large");
    let cnf = fx.path("php8.cnf");
    let proof = fx.path("proof.out");
    common::php(8, &cnf);
    let out = stock(&cnf, &proof, None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    let whole = size(&proof);
    assert!(whole > 100_000, "the test needs a proof larger than the file's buffer, not {} bytes", whole);
    let out = stock(&cnf, &proof, Some(whole));
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(gate(&cnf, &proof), "ok");
    for limit in [0, 1, 4096, 8191, 8192, 8193, whole / 2, whole - 8193, whole - 8192, whole - 8191, whole - 2, whole - 1] {
        let out = stock(&cnf, &proof, Some(limit));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(answer(&out), None, "limit {} of {}: an answer beside a cut proof", limit, whole);
        assert_eq!(out.status.code(), Some(1), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(stderr.contains("the proof could not be written to its end"), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(size(&proof) <= limit, "limit {} of {}", limit, whole);
    }
}

/// Ten pigeons in nine holes: a proof of more than a megabyte, so a piece of it
/// (kissat writes the proof in pieces of 1 MiB) is written while the search
/// runs. A piece that cannot be written in the middle of a run is a fatal
/// error, as in kissat: the run aborts with no answer. When the limit lies in
/// the last few kilobytes of that piece, the bytes that did not fit wait in
/// the file's own buffer, and the failure shows with the next piece, which
/// here is the last one: the error at the end, and still no answer.
#[test]
fn a_piece_that_cannot_be_written_in_the_middle_of_a_run_is_fatal() {
    let fx = Fixture::new("proofend-middle");
    let cnf = fx.path("php9.cnf");
    let proof = fx.path("proof.out");
    common::php(9, &cnf);
    let out = stock(&cnf, &proof, None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    let whole = size(&proof);
    assert!(
        whole > (1 << 20) + 8192 && whole < (2 << 20),
        "the test needs a proof of two pieces, not {} bytes",
        whole
    );
    for limit in [0, 4096, 1 << 19, (1 << 20) - 65536] {
        let out = stock(&cnf, &proof, Some(limit));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(answer(&out), None, "limit {} of {}: an answer beside a cut proof", limit, whole);
        assert_eq!(out.status.code(), None, "limit {} of {}: the run should abort\n{}", limit, whole, stderr);
        assert!(stderr.contains("fatal error: flushing"), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(size(&proof) <= limit, "limit {} of {}", limit, whole);
    }
    // the first piece fits, or all of it but a few bytes: the error at the end
    for limit in [(1 << 20) - 1, 1 << 20, (1 << 20) + 1, whole - 8192, whole - 1] {
        let out = stock(&cnf, &proof, Some(limit));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(answer(&out), None, "limit {} of {}: an answer beside a cut proof", limit, whole);
        assert_eq!(out.status.code(), Some(1), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(stderr.contains("the proof could not be written to its end"), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(size(&proof) <= limit, "limit {} of {}", limit, whole);
    }
}

/// A proof written through a compressor (`proof.out.gz`): the solver's own
/// writes go into a pipe and succeed, and it is the compressor that cannot
/// write. Its exit status is read when the pipe is closed.
#[test]
fn a_compressed_proof_cut_off_is_no_answer() {
    let fx = Fixture::new("proofend-gz");
    let cnf = fx.path("php6.cnf");
    let proof = fx.path("proof.out.gz");
    common::php(6, &cnf);
    let out = stock(&cnf, &proof, None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(out.status.code(), Some(20));
    let whole = size(&proof);
    assert!(whole > 16, "the test needs a compressed proof, not {} bytes", whole);
    let out = stock(&cnf, &proof, Some(whole));
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(out.status.code(), Some(20));
    for limit in [0, 1, whole / 2, whole - 1] {
        let out = stock(&cnf, &proof, Some(limit));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(answer(&out), None, "limit {} of {}: an answer beside a cut proof", limit, whole);
        assert_eq!(out.status.code(), Some(1), "limit {} of {}:\n{}", limit, whole, stderr);
        assert!(stderr.contains("the proof could not be written to its end"), "limit {} of {}:\n{}", limit, whole, stderr);
    }
}

/// A model needs no proof: with a proof file that cannot be written to its
/// end a satisfiable formula is still answered, and the model holds.
#[test]
fn a_model_is_answered_without_the_end_of_the_proof() {
    let fx = Fixture::new("proofend-model");
    let cnf = fx.path("random.cnf");
    let proof = fx.path("proof.out");
    // 60 variables at ratio 4.0, seeds tried until one has a model and a proof
    // with something in it (learned clauses before the model was found)
    let mut found = None;
    for seed in 1..40u64 {
        common::random_3sat(60, 4.0, seed, &cnf);
        let out = stock(&cnf, &proof, None);
        let whole = size(&proof);
        if answer(&out).as_deref() == Some("s SATISFIABLE") && whole > 16 && whole < 8192 {
            found = Some((seed, whole));
            break;
        }
    }
    let (seed, whole) = found.expect("a satisfiable formula with a short proof");
    common::random_3sat(60, 4.0, seed, &cnf);
    let clauses: Vec<Vec<i64>> = std::fs::read_to_string(&cnf)
        .unwrap()
        .lines()
        .filter(|l| !l.starts_with('p') && !l.starts_with('c'))
        .map(|l| l.split_whitespace().map(|t| t.parse::<i64>().unwrap()).filter(|&l| l != 0).collect())
        .collect();
    for limit in [0, 1, whole / 2, whole - 1] {
        // without `-n`: the model is printed
        let out = run_limited(&[common::STOCK_PATH], &cnf, &proof, Some(limit));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(answer(&out).as_deref(), Some("s SATISFIABLE"), "limit {} of {}", limit, whole);
        assert_eq!(out.status.code(), Some(10), "limit {} of {}", limit, whole);
        assert!(stdout.contains("the proof could not be written to its end"), "limit {} of {}: the run should say so in a comment\n{}", limit, whole, stdout);
        let model: std::collections::HashSet<i64> = stdout
            .lines()
            .filter(|l| l.starts_with("v "))
            .flat_map(|l| l[2..].split_whitespace().map(|t| t.parse::<i64>().unwrap()).collect::<Vec<i64>>())
            .filter(|&l| l != 0)
            .collect();
        assert!(!model.is_empty(), "limit {}: no model printed", limit);
        for c in &clauses {
            assert!(c.iter().any(|l| model.contains(l)), "limit {}: clause {:?} is not satisfied", limit, c);
        }
    }
}

/// The property behind this file and behind bead SAT-playground-d96.98, with
/// the options as shipped: whatever the file-size limit, an answer
/// `s UNSATISFIABLE` comes with a proof the gate accepts. Six pigeons in five
/// holes: a pass of the stage before the search refutes it, and the stage's
/// VeriPB file, its file of derived clauses and the DRAT file are of three
/// sizes, so the limits below cut each of them in turn; where the stage's
/// proof is lost the search has the say, and its longer DRAT proof is cut at
/// the limits below its own size.
#[test]
fn under_any_file_limit_an_unsat_answer_has_a_proof_the_gate_accepts() {
    let fx = Fixture::new("proofend-shipped");
    let cnf = fx.path("php5.cnf");
    let proof = fx.path("proof.out");
    let pbp = fx.path("proof.out.pbp");
    let derived = fx.path("proof.out.derived.cnf");
    common::php(5, &cnf);
    let out = run_limited(&[&["-n"]], &cnf, &proof, None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    assert_eq!(gate(&cnf, &proof), "ok");
    let sizes = [size(&proof), size(&pbp), size(&derived)];
    // the search's own proof, for the limits at which the stage's is lost
    let out = stock(&cnf, &fx.path("stock.out"), None);
    assert_eq!(answer(&out).as_deref(), Some("s UNSATISFIABLE"));
    let search = size(&fx.path("stock.out"));
    let mut limits: Vec<u64> = vec![0, 1, 2, 64];
    for s in sizes.iter().chain([search].iter()) {
        for d in [-2i64, -1, 0, 1] {
            limits.push((*s as i64 + d).max(0) as u64);
        }
        limits.push(s / 2);
    }
    limits.push(sizes.iter().copied().max().unwrap().max(search) * 2);
    limits.sort();
    limits.dedup();
    let (mut answered, mut silent) = (0, 0);
    for &limit in &limits {
        for path in [&proof, &pbp, &derived] {
            let _ = std::fs::remove_file(path);
        }
        let out = run_limited(&[&["-n"]], &cnf, &proof, Some(limit));
        match answer(&out).as_deref() {
            Some("s UNSATISFIABLE") => {
                assert_eq!(out.status.code(), Some(20), "limit {}", limit);
                assert_eq!(gate(&cnf, &proof), "ok", "limit {}: an answer with a proof the gate rejects", limit);
                answered += 1;
            }
            Some(other) => panic!("limit {}: {}", limit, other),
            None => {
                assert_ne!(out.status.code(), Some(20), "limit {}", limit);
                silent += 1;
            }
        }
    }
    // both happen: the sweep would test nothing if every run answered or none did
    assert!(answered >= 2 && silent >= 2, "answered {} silent {} of limits {:?}", answered, silent, limits);
}
