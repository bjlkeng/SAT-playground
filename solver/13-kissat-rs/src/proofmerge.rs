//! Not in kissat (bead SAT-playground-m6x, 2026-12-30). One VeriPB proof in
//! the proof file, as the SAT Competition reads it.
//!
//! The competition checks a refutation with the one checker a team
//! registers, on the input and the proof file alone. With VeriPB that is
//! `veripb -u --cnf --elaborate KERNEL INPUT PROOF` and then
//! `cake_pb_cnf INPUT KERNEL` (documentation of VeriPB and CakePB for the
//! SAT Competition 2026). Without this option a refutation that a step of
//! ours helped with is three files: the stage's VeriPB proof (`.pbp`), its
//! derived clauses (`.derived.cnf`) and a DRAT proof of the input plus those
//! clauses, which no checker of the competition accepts alone.
//!
//! With `--veripb=1` the search's DRAT goes to `PROOF.drat` while the solver
//! runs, and on an UNSAT answer this module writes PROOF before the answer
//! is printed:
//!
//! 1. the stage's VeriPB proof without its closing lines (`core`, `output`,
//!    `conclusion`, `end`). A stage proof that concludes UNSAT is the whole
//!    proof and is copied as it is. The stage proof never rests on a DRAT
//!    line (the gate checks it from the input alone), so it can go first.
//! 2. every DRAT line as a VeriPB rule. An added clause is `rup`. A clause
//!    that defines a variable kissat made (variable addition and the twin
//!    blocks define a fresh variable by RAT clauses, pivot first, one
//!    variable at a time) is `red` with the pivot made true as the witness.
//!    A deleted clause is `del spec`.
//! 3. `output NONE ; conclusion UNSAT ; end pseudo-Boolean proof ;`.
//!
//! What differs between drat-trim and VeriPB, and what is done here:
//!
//! - drat-trim ignores the deletion of a unit clause; VeriPB deletes it. A
//!   unit deletion is left out.
//! - VeriPB reads `1 x1 1 x1 >= 1` as `2 x1 >= 1`, which is not the clause
//!   the input file gave (its CNF reader drops a repeated literal). A
//!   repeated literal is written once; a clause with both literals of a
//!   variable is true and is left out.
//! - The stage's proof numbers the variables it defines for the proof alone
//!   (the parity engine's chains, the arithmetic pass's cells) after the
//!   formula's, and so does kissat for the variables it makes during the
//!   search. A variable of the DRAT lines at or above `first_new` (the
//!   external variables the solver had when the search began) is written
//!   `k<n>` instead of `x<n>`, so the two never share a name.
//!
//! Example (three pigeons, two holes, variables p11 p12 p21 p22 p31 p32 as
//! 1..6). The symmetry pass breaks the swap of the holes with
//! `red 1 x1 1 ~x2 >= 1 : x1 -> x2 x2 -> x1 ...` and refutes the formula
//! by unit propagation: its proof ends with `conclusion UNSAT` and is copied
//! whole. Plain kissat's DRAT proof `-2 0`, `1 0`, ..., `0` becomes
//! `rup 1 ~x2 >= 1 ;`, `rup 1 x1 >= 1 ;`, ..., `rup >= 1 ;`.

use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};

#[derive(Default, Debug, Clone)]
pub struct Stats {
    /// lines of the stage's proof copied
    pub stage_lines: u64,
    /// the stage's proof concluded UNSAT and is the whole proof
    pub stage_refuted: bool,
    pub rup: u64,
    pub red: u64,
    pub del: u64,
    /// deletions of unit clauses left out
    pub unit_deletions: u64,
    /// clauses with both literals of a variable left out
    pub tautologies: u64,
    /// bytes written
    pub bytes: u64,
}

fn is_closing(line: &[u8]) -> bool {
    let t = trim_start(line);
    t.starts_with(b"core id")
        || t.starts_with(b"core range")
        || t.starts_with(b"output")
        || t.starts_with(b"conclusion")
        || t.starts_with(b"end pseudo-Boolean")
}

fn trim_start(line: &[u8]) -> &[u8] {
    let mut i = 0;
    while i < line.len() && (line[i] == b' ' || line[i] == b'\t') {
        i += 1;
    }
    &line[i..]
}

/// Whether a `load_order` line loads an order (with no name it unloads one).
fn loads_order(line: &[u8]) -> Option<bool> {
    let t = trim_start(line);
    let rest = t.strip_prefix(b"load_order")?;
    let named = rest.iter().any(|&c| !(c == b' ' || c == b'\t' || c == b';' || c == b'\r' || c == b'\n'));
    Some(named)
}

/// A file read in large pieces, a byte at a time. `next` is the merge's hot
/// path and is inlined, with the refill a call of its own: in the solver's
/// binary the compiler had made `next` a call for every byte, and the merge
/// took twice as long there as the same code alone.
struct Chunks {
    file: File,
    buf: Vec<u8>,
    pos: usize,
    len: usize,
}

impl Chunks {
    #[inline(always)]
    fn next(&mut self) -> std::io::Result<Option<u8>> {
        if self.pos < self.len {
            let b = self.buf[self.pos];
            self.pos += 1;
            return Ok(Some(b));
        }
        self.refill()
    }

    #[cold]
    #[inline(never)]
    fn refill(&mut self) -> std::io::Result<Option<u8>> {
        self.len = loop {
            match self.file.read(&mut self.buf) {
                Ok(n) => break n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        };
        self.pos = 0;
        if self.len == 0 {
            return Ok(None);
        }
        self.pos = 1;
        Ok(Some(self.buf[0]))
    }
}

struct Lits {
    /// per variable: 0 unseen in this clause, 1 positive, 2 negative
    mark: Vec<u8>,
    clause: Vec<i32>,
}

impl Lits {
    /// Keeps the first occurrence of every literal, in order; false for a
    /// clause with both literals of a variable.
    #[inline(always)]
    fn normalize(&mut self, raw: &[i32]) -> bool {
        self.clause.clear();
        let mut taut = false;
        for &l in raw {
            let v = l.unsigned_abs() as usize;
            if v >= self.mark.len() {
                self.mark.resize(v + 1, 0);
            }
            let s = if l > 0 { 1 } else { 2 };
            match self.mark[v] {
                0 => {
                    self.mark[v] = s;
                    self.clause.push(l);
                }
                m if m == s => {}
                _ => taut = true,
            }
        }
        for &l in raw {
            self.mark[l.unsigned_abs() as usize] = 0;
        }
        !taut
    }
}

/// The proof file and the bytes still to be written to it. The lines are
/// made in this buffer itself, and it goes to the file once it holds 4 MB.
struct Out {
    file: File,
    buf: Vec<u8>,
    bytes: u64,
}

const OUT_FLUSH: usize = 1 << 22;

impl Out {
    fn new(file: File) -> Out {
        Out { file, buf: Vec::with_capacity(OUT_FLUSH + (1 << 16)), bytes: 0 }
    }

    #[inline(always)]
    fn put(&mut self, s: &[u8]) {
        self.buf.extend_from_slice(s);
    }

    #[inline(always)]
    fn line_end(&mut self) -> std::io::Result<()> {
        if self.buf.len() >= OUT_FLUSH {
            self.write_buf()?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn write_buf(&mut self) -> std::io::Result<()> {
        self.file.write_all(&self.buf)?;
        self.bytes += self.buf.len() as u64;
        self.buf.clear();
        Ok(())
    }

    /// Everything written, whatever an earlier file held past it cut off,
    /// and the file closed; the bytes written.
    fn finish(mut self) -> std::io::Result<u64> {
        self.write_buf()?;
        let bytes = self.bytes;
        if self.file.metadata()?.len() > bytes {
            self.file.set_len(bytes)?;
        }
        close_checked(self.file)?;
        Ok(bytes)
    }
}

/// Close the proof file and report what the close reports: a write that
/// failed on a network file system is often reported only there. No sync:
/// a reader of the file sees what was written whether or not it is on the
/// disk yet, and kissat does not sync its proof either (on a proof of 1 GB a
/// sync took 2.5 s of the merge's 6.2 s).
fn close_checked(file: File) -> std::io::Result<()> {
    use std::os::unix::io::IntoRawFd as _;
    let fd = file.into_raw_fd();
    // SAFETY: the descriptor was just taken out of the File, which owns it
    // no longer, and it is closed once.
    if unsafe { libc::close(fd) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(())
}

#[inline(always)]
fn digits(x: u32) -> usize {
    if x < 10 {
        1
    } else if x < 100 {
        2
    } else if x < 1_000 {
        3
    } else if x < 10_000 {
        4
    } else if x < 100_000 {
        5
    } else if x < 1_000_000 {
        6
    } else if x < 10_000_000 {
        7
    } else if x < 100_000_000 {
        8
    } else if x < 1_000_000_000 {
        9
    } else {
        10
    }
}

/// Writes `x<n>`, or `k<n>` for a variable kissat made, into `spare` from
/// `at` on; the position after it. At most 11 bytes.
#[inline(always)]
fn put_name(spare: &mut [std::mem::MaybeUninit<u8>], at: usize, var: u32, first_new: u32) -> usize {
    spare[at].write(if var >= first_new { b'k' } else { b'x' });
    let d = digits(var);
    let end = at + 1 + d;
    let mut x = var;
    let mut k = end;
    while k > at + 1 {
        k -= 1;
        spare[k].write(b'0' + (x % 10) as u8);
        x /= 10;
    }
    end
}

/// `x<n>` or `k<n>`, written in place. The bytes go straight to the buffer's
/// free room: a name made in a small buffer of its own and copied over cost
/// a fifth of the merge's time (a copy whose length is known only at run
/// time is a call, and a buffer of 16 bytes read back right after its bytes
/// were stored one by one is a stall of the processor's store forwarding).
#[inline(always)]
fn push_name(text: &mut Vec<u8>, var: u32, first_new: u32) {
    text.reserve(16);
    let len = text.len();
    let end = put_name(text.spare_capacity_mut(), 0, var, first_new);
    // SAFETY: put_name wrote the `end` bytes after `len`, inside the room
    // reserved above
    unsafe { text.set_len(len + end) };
}

/// ` 1 x<n>` or ` 1 ~x<n>` for each literal, then ` >= 1`.
#[inline(always)]
fn push_clause(text: &mut Vec<u8>, clause: &[i32], first_new: u32) {
    for &l in clause {
        text.reserve(16);
        let len = text.len();
        let spare = text.spare_capacity_mut();
        spare[0].write(b' ');
        spare[1].write(b'1');
        spare[2].write(b' ');
        let mut at = 3;
        if l < 0 {
            spare[3].write(b'~');
            at = 4;
        }
        let end = put_name(spare, at, l.unsigned_abs(), first_new);
        // SAFETY: the `end` bytes after `len` were all written just above,
        // inside the room reserved (the longest literal is 15 bytes)
        unsafe { text.set_len(len + end) };
    }
    text.extend_from_slice(b" >= 1");
}

/// Write the one VeriPB proof to `out_path` from the binary DRAT file
/// `drat_path` and, when the stage wrote one, its VeriPB proof `pbp_path`.
/// `first_new` is the first external variable kissat made itself. Any error
/// means `out_path` is no proof; the caller then gives no answer.
///
/// Kept out of line so that a profile names it; inlined, the merge of a 1 GB
/// proof took the same time (4.45 s, against 4.38 s out of line).
#[inline(never)]
pub fn merge(out_path: &str, drat_path: &str, pbp_path: Option<&str>, first_new: u32) -> std::io::Result<Stats> {
    let mut st = Stats::default();
    // Not File::create, which truncates: the run made the proof file empty
    // at its start, and ext4 writes a file that was truncated to nothing to
    // the disk when it is closed (its option auto_da_alloc), which took 2 s
    // of a merge of 4 s on a proof of 1 GB. Bytes of an earlier file past
    // the end are cut off at the end, by a cut to a length above nothing.
    let mut out = Out::new(std::fs::OpenOptions::new().write(true).create(true).open(out_path)?);
    let mut lits = Lits { mark: Vec::new(), clause: Vec::new() };

    // 1. the stage's proof
    if let Some(p) = pbp_path {
        let mut rd = BufReader::with_capacity(1 << 22, File::open(p)?);
        let mut held: Vec<Vec<u8>> = Vec::new();
        let mut line: Vec<u8> = Vec::new();
        let mut order_loaded = false;
        loop {
            line.clear();
            if rd.read_until(b'\n', &mut line)? == 0 {
                break;
            }
            if line.last() != Some(&b'\n') {
                line.push(b'\n');
            }
            if is_closing(&line) {
                held.push(line.clone());
                continue;
            }
            for h in held.drain(..) {
                out.put(&h);
            }
            if let Some(named) = loads_order(&line) {
                order_loaded = named;
            }
            out.put(&line);
            out.line_end()?;
            st.stage_lines += 1;
        }
        if held.iter().any(|h| trim_start(h).starts_with(b"conclusion UNSAT")) {
            for h in held.drain(..) {
                out.put(&h);
            }
            st.stage_refuted = true;
            st.bytes = out.finish()?;
            return Ok(st);
        }
        if st.stage_lines == 0 {
            return Err(std::io::Error::other("the stage's VeriPB proof is empty"));
        }
        // core deletions with an order loaded and derived constraints
        // around are refused by VeriPB; the stage unloads its orders, and
        // this keeps that true
        if order_loaded {
            out.put(b"load_order ;\n");
        }
    } else {
        out.put(b"pseudo-Boolean proof version 3.0\n");
    }

    // 2. the DRAT lines
    let mut rd = Chunks { file: File::open(drat_path)?, buf: vec![0u8; 1 << 22], pos: 0, len: 0 };
    let mut raw: Vec<i32> = Vec::new();
    // per variable kissat made (index var - first_new): seen in a line yet
    let mut seen: Vec<bool> = Vec::new();
    let mut def_var: u32 = 0;
    let mut empty = false;
    loop {
        // one line: a tag, then varints ending in 0
        let tag = match rd.next()? {
            None => break,
            Some(t) => t,
        };
        let delete = match tag {
            b'a' => false,
            b'd' => true,
            t => return Err(std::io::Error::other(format!("the DRAT file has the tag {} where a line starts", t))),
        };
        raw.clear();
        loop {
            let mut x: u64 = 0;
            let mut shift = 0u32;
            loop {
                let b = match rd.next()? {
                    None => return Err(std::io::Error::other("the DRAT file ends inside a line")),
                    Some(b) => b,
                };
                if shift > 35 {
                    return Err(std::io::Error::other("the DRAT file has a literal out of range"));
                }
                x |= ((b & 0x7f) as u64) << shift;
                shift += 7;
                if b & 0x80 == 0 {
                    break;
                }
            }
            if x == 0 {
                break;
            }
            let v = x >> 1;
            if v == 0 || v > i32::MAX as u64 {
                return Err(std::io::Error::other("the DRAT file has a literal out of range"));
            }
            raw.push(if x & 1 == 1 { -(v as i32) } else { v as i32 });
        }
        let pivot = raw.first().copied();
        if !lits.normalize(&raw) {
            st.tautologies += 1;
            continue;
        }
        if delete {
            if lits.clause.len() == 1 {
                st.unit_deletions += 1;
                continue;
            }
            out.put(b"del spec");
            push_clause(&mut out.buf, &lits.clause, first_new);
            out.put(b" ;\n");
            st.del += 1;
        } else {
            // a definition of a variable kissat made: its first literal is
            // that variable, unseen before, or the one being defined
            let rat = match pivot {
                Some(p) => {
                    let v = p.unsigned_abs();
                    let unseen = v >= first_new && !seen.get((v - first_new) as usize).copied().unwrap_or(false);
                    if v == def_var || unseen {
                        def_var = v;
                        true
                    } else {
                        def_var = 0;
                        false
                    }
                }
                None => {
                    def_var = 0;
                    false
                }
            };
            // only the variables kissat made are asked about
            for &l in &lits.clause {
                let v = l.unsigned_abs();
                if v >= first_new {
                    let i = (v - first_new) as usize;
                    if i >= seen.len() {
                        seen.resize(i + 1, false);
                    }
                    seen[i] = true;
                }
            }
            if rat {
                let p = pivot.unwrap();
                out.put(b"red");
                push_clause(&mut out.buf, &lits.clause, first_new);
                out.put(b" : ");
                push_name(&mut out.buf, p.unsigned_abs(), first_new);
                if p > 0 {
                    out.put(b" -> 1 ;\n");
                } else {
                    out.put(b" -> 0 ;\n");
                }
                st.red += 1;
            } else {
                out.put(b"rup");
                push_clause(&mut out.buf, &lits.clause, first_new);
                out.put(b" ;\n");
                st.rup += 1;
            }
            if lits.clause.is_empty() {
                empty = true;
            }
        }
        out.line_end()?;
        if empty {
            break;
        }
    }
    // 3. the conclusion (the empty clause first, should the DRAT lack it)
    if !empty {
        out.put(b"rup >= 1 ;\n");
    }
    out.put(b"output NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n");
    st.bytes = out.finish()?;
    Ok(st)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enc(lits: &[i32], tag: u8, out: &mut Vec<u8>) {
        out.push(tag);
        for &l in lits {
            let mut x: u32 = 2 * l.unsigned_abs() + (l < 0) as u32;
            while x & !0x7f != 0 {
                out.push(((x & 0x7f) | 0x80) as u8);
                x >>= 7;
            }
            out.push(x as u8);
        }
        out.push(0);
    }

    fn dir(name: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("proofmerge-{}-{}", name, std::process::id()));
        let _ = std::fs::create_dir_all(&d);
        d
    }

    #[test]
    fn plain_drat_becomes_rup_and_del_spec_lines() {
        let d = dir("plain");
        let mut drat = Vec::new();
        enc(&[-2], b'a', &mut drat);
        enc(&[1, 3, 3], b'a', &mut drat); // a repeated literal is written once
        enc(&[1, 3], b'd', &mut drat);
        enc(&[4], b'd', &mut drat); // a unit deletion is left out
        enc(&[5, -5, 6], b'd', &mut drat); // so is a tautology
        enc(&[], b'a', &mut drat);
        enc(&[7, 8], b'a', &mut drat); // nothing after the empty clause
        let dp = d.join("p.drat");
        std::fs::write(&dp, &drat).unwrap();
        let op = d.join("p");
        let st = merge(op.to_str().unwrap(), dp.to_str().unwrap(), None, 100).unwrap();
        let text = std::fs::read_to_string(&op).unwrap();
        assert_eq!(
            text,
            "pseudo-Boolean proof version 3.0\nrup 1 ~x2 >= 1 ;\nrup 1 x1 1 x3 >= 1 ;\ndel spec 1 x1 1 x3 >= 1 ;\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"
        );
        assert_eq!((st.rup, st.red, st.del, st.unit_deletions, st.tautologies), (3, 0, 1, 1, 1));
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn definitions_of_new_variables_are_red_and_named_apart() {
        // variables 1..9 are the formula's (first_new 10); kissat defines 10
        // by (10 | 1) (10 | 2) (-10 | 3) and 11 by (-11 | 4); a learned
        // clause that starts with 10 later is rup
        let d = dir("red");
        let mut drat = Vec::new();
        enc(&[10, 1], b'a', &mut drat);
        enc(&[10, 2], b'a', &mut drat);
        enc(&[-10, 3], b'a', &mut drat);
        enc(&[1, 3], b'd', &mut drat);
        enc(&[-11, 4], b'a', &mut drat);
        enc(&[5, 6], b'a', &mut drat);
        enc(&[10, 5], b'a', &mut drat);
        enc(&[], b'a', &mut drat);
        let dp = d.join("p.drat");
        std::fs::write(&dp, &drat).unwrap();
        let op = d.join("p");
        let st = merge(op.to_str().unwrap(), dp.to_str().unwrap(), None, 10).unwrap();
        let text = std::fs::read_to_string(&op).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[1], "red 1 k10 1 x1 >= 1 : k10 -> 1 ;");
        assert_eq!(lines[2], "red 1 k10 1 x2 >= 1 : k10 -> 1 ;");
        assert_eq!(lines[3], "red 1 ~k10 1 x3 >= 1 : k10 -> 0 ;");
        assert_eq!(lines[4], "del spec 1 x1 1 x3 >= 1 ;");
        assert_eq!(lines[5], "red 1 ~k11 1 x4 >= 1 : k11 -> 0 ;");
        assert_eq!(lines[6], "rup 1 x5 1 x6 >= 1 ;");
        assert_eq!(lines[7], "rup 1 k10 1 x5 >= 1 ;");
        assert_eq!((st.rup, st.red, st.del), (3, 4, 1));
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn the_stage_proof_goes_first_without_its_closing_lines() {
        let d = dir("stage");
        let pbp = "pseudo-Boolean proof version 3.0\nrup 1 x1 1 x2 >= 1 ;\nload_order lex x1 x2 ;\ncore id 4 ;\noutput EQUISATISFIABLE FILE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n";
        let pp = d.join("p.pbp");
        std::fs::write(&pp, pbp).unwrap();
        let mut drat = Vec::new();
        enc(&[-1], b'a', &mut drat);
        enc(&[], b'a', &mut drat);
        let dp = d.join("p.drat");
        std::fs::write(&dp, &drat).unwrap();
        let op = d.join("p");
        let st = merge(op.to_str().unwrap(), dp.to_str().unwrap(), Some(pp.to_str().unwrap()), 10).unwrap();
        let text = std::fs::read_to_string(&op).unwrap();
        assert_eq!(
            text,
            "pseudo-Boolean proof version 3.0\nrup 1 x1 1 x2 >= 1 ;\nload_order lex x1 x2 ;\nload_order ;\nrup 1 ~x1 >= 1 ;\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"
        );
        assert!(!st.stage_refuted);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn a_stage_proof_that_refutes_is_copied_whole() {
        let d = dir("refuted");
        let pbp = "pseudo-Boolean proof version 3.0\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n";
        let pp = d.join("p.pbp");
        std::fs::write(&pp, pbp).unwrap();
        let dp = d.join("p.drat");
        std::fs::write(&dp, [b'a', 0]).unwrap();
        let op = d.join("p");
        let st = merge(op.to_str().unwrap(), dp.to_str().unwrap(), Some(pp.to_str().unwrap()), 10).unwrap();
        assert_eq!(std::fs::read_to_string(&op).unwrap(), pbp);
        assert!(st.stage_refuted);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn an_earlier_longer_file_is_cut_to_the_proof() {
        let d = dir("longer");
        let (dp, op) = (d.join("p.drat"), d.join("p"));
        let mut drat = Vec::new();
        enc(&[-2], b'a', &mut drat);
        enc(&[], b'a', &mut drat);
        std::fs::write(&dp, &drat).unwrap();
        std::fs::write(&op, "x".repeat(5000)).unwrap();
        let st = merge(op.to_str().unwrap(), dp.to_str().unwrap(), None, 100).unwrap();
        let text = std::fs::read_to_string(&op).unwrap();
        assert_eq!(
            text,
            "pseudo-Boolean proof version 3.0\nrup 1 ~x2 >= 1 ;\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n"
        );
        assert_eq!(st.bytes, text.len() as u64);
    }

    #[test]
    fn a_cut_drat_file_is_an_error() {
        let d = dir("cut");
        let dp = d.join("p.drat");
        std::fs::write(&dp, [b'a', 4]).unwrap();
        let op = d.join("p");
        assert!(merge(op.to_str().unwrap(), dp.to_str().unwrap(), None, 10).is_err());
        std::fs::write(&dp, [b'x', 4, 0]).unwrap();
        assert!(merge(op.to_str().unwrap(), dp.to_str().unwrap(), None, 10).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }
}
