//! twin-check: the definitions of new variables in a DRAT proof, moved into the formula after a
//! check of their own (bead SAT-playground-d96.49; tools/twin_gate.py runs it).
//!
//!     twin-check FORMULA.cnf PROOF OUT.cnf OUT.proof
//!
//! Why.  drat-trim looks for the resolution partners of a RAT step by walking every clause it holds
//! (`checkRAT`).  The solver's twin-block step (src/twin.rs) and kissat's variable addition write a
//! new variable's definitions as RAT steps, and on a formula of 13 million clauses with 948,000
//! such steps that walk takes hours a proof.
//!
//! What.  A *new* variable is one that occurs in no clause of FORMULA.  The *definitions* of a new
//! variable v are one run of added clauses in a row, each with v or -v as its first literal and
//! every other literal over a variable of FORMULA or over a new variable defined before v; the run
//! starts at the first added clause that names v and ends at the next line of any other kind, a
//! deletion included (the solver's twin-block step and kissat's variable addition write all of a
//! variable's definitions before they delete the clauses they replace, and its later lemmas come
//! after that).  A new variable named first by a clause that is no definition has none.  A new variable is *accepted* when
//! every resolvent on v of two of its definitions, (v | a) and (-v | b), is a tautology or a clause
//! of FORMULA or of an accepted definition of an earlier variable (the literals compared as sets).
//! OUT.cnf is FORMULA and the accepted definitions; OUT.proof is PROOF without the lines of the
//! accepted definitions, in PROOF's own format (binary or text).
//!
//! Why that is sound.  Take a model M of FORMULA, give every new variable that is not accepted any
//! value, and go through the accepted variables in order.  For v, every other variable of its
//! definitions has a value already; v can be given a value that satisfies all of them unless some
//! (v | a) has a false and some (-v | b) has b false, and then the resolvent (a | b) would be
//! false; but it is a tautology or a clause that M (extended so far) satisfies.  So M extends to a
//! model of OUT.cnf: OUT.cnf has a model whenever FORMULA has one, and a refutation of OUT.cnf
//! (drat-trim on OUT.cnf and OUT.proof) refutes FORMULA.  That does not depend on where the
//! definitions stood in the proof or on what the proof deletes.
//!
//! What moving can change is the check of a line that stays (review round 4).  A line that is a
//! RUP step stays one with more clauses.  A RAT step on its first literal p is checked against
//! every clause that holds -p, so a moved clause with -p adds a resolvent to check: the unit (4),
//! a RAT step while no clause holds -4, fails once the definitions (5 | -4), (-5 | 4) of a later
//! variable stand in the formula.  So an accepted variable is *moved* only when none of its
//! definitions holds a literal m whose complement -m is the first literal of a line that stays
//! and comes before the definitions (an addition that is no definition; for a literal over a new
//! variable, a definition that stays: such a variable has to be moved itself).  An accepted
//! variable that is not moved is *kept*: its lines stay, and it counts as not accepted for the
//! variables after it.  A deletion that names a new variable before its definitions makes it no
//! candidate (moved, its clause would be deleted from the formula there).  tools/twin_gate.py also
//! checks the proof as written when drat-trim rejects the moved one.
//!
//! The literals of the resolvents are compared exactly, as sorted sets of at most MAXK literals; a
//! resolvent with more literals is not looked up, and its variable is not accepted.

use std::collections::HashSet;
use std::fs::File;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::{BufRead, BufReader, BufWriter, Read, Write};

const MAXK: usize = 6;
type Key = [i32; MAXK];

#[derive(Default)]
struct Fx(u64);

impl Hasher for Fx {
    fn finish(&self) -> u64 {
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x51_7cc1_b727_220a_95);
        }
    }
    fn write_i32(&mut self, x: i32) {
        self.0 = (self.0.rotate_left(5) ^ x as u32 as u64).wrapping_mul(0x51_7cc1_b727_220a_95);
    }
}

type Set = HashSet<Key, BuildHasherDefault<Fx>>;

/// A literal as an index: 2 * variable + sign.
fn code(l: i32) -> usize {
    2 * l.unsigned_abs() as usize + (l < 0) as usize
}

fn die(msg: &str) -> ! {
    eprintln!("twin-check: {}", msg);
    std::process::exit(2);
}

/// The literals as a sorted set: a key, or None when there are more than MAXK, and whether two
/// of them are complementary.
fn key_of(lits: &[i32]) -> (Option<Key>, bool) {
    let mut v: Vec<i32> = lits.to_vec();
    v.sort_unstable_by_key(|&l| (l.unsigned_abs(), l));
    v.dedup();
    let taut = v.windows(2).any(|w| w[0] == -w[1]);
    if v.len() > MAXK {
        return (None, taut);
    }
    let mut k = [0i32; MAXK];
    k[..v.len()].copy_from_slice(&v);
    (Some(k), taut)
}

/// The clauses of a DIMACS file, one at a time, read by the rules of the gate's reader
/// (`tools/proof_gate.py`, `iter_clauses`, which are kissat's): a `c` at the start of a token
/// comments the rest of the line, wherever it is and even right after a number; the header is
/// the first `p` line; any other character that does not start an integer is an error.
struct Cnf<R: BufRead> {
    r: R,
    line: Vec<u8>,
    cur: Vec<i32>,
    pos: usize,
    header: bool,
}

impl<R: BufRead> Cnf<R> {
    fn new(r: R) -> Self {
        Cnf { r, line: Vec::new(), cur: Vec::new(), pos: 0, header: false }
    }
    /// The next clause into `out`; false at the end.
    fn next(&mut self, out: &mut Vec<i32>) -> bool {
        out.clear();
        loop {
            while self.pos < self.line.len() {
                let b = self.line[self.pos];
                match b {
                    b' ' | b'\t' | b'\r' | b'\n' => {
                        self.pos += 1;
                        continue;
                    }
                    0 => die("binary data in the formula"),
                    b'c' => {
                        self.pos = self.line.len(); // a comment to the end of the line
                        continue;
                    }
                    b'p' => {
                        if self.header || !self.cur.is_empty() {
                            die("a second header in the formula");
                        }
                        self.header = true;
                        self.pos = self.line.len();
                        continue;
                    }
                    _ => {}
                }
                let neg = b == b'-';
                let mut j = self.pos + neg as usize;
                let mut x: i64 = 0;
                let first = j;
                while j < self.line.len() && self.line[j].is_ascii_digit() {
                    x = x * 10 + (self.line[j] - b'0') as i64;
                    if x > i32::MAX as i64 {
                        die("a literal too large in the formula");
                    }
                    j += 1;
                }
                if j == first {
                    die("a character that starts no literal in the formula");
                }
                self.pos = j;
                if x == 0 {
                    std::mem::swap(out, &mut self.cur);
                    self.cur.clear();
                    return true;
                }
                self.cur.push(if neg { -(x as i32) } else { x as i32 });
            }
            self.line.clear();
            self.pos = 0;
            match self.r.read_until(b'\n', &mut self.line) {
                Ok(0) => {
                    if !self.cur.is_empty() {
                        die("the formula ends inside a clause");
                    }
                    return false;
                }
                Ok(_) => {}
                Err(e) => die(&format!("reading the formula: {}", e)),
            }
        }
    }
}

/// drat-trim's `binChar`: a byte that no text proof starts with.
fn bin_char(c: u8) -> bool {
    !(c == 10 || c == 13 || c == 32 || c == 45 || c.is_ascii_digit() || c == 99 || c == 100)
}

/// Whether drat-trim reads the file as a binary proof: its own test, on the first twelve bytes.
fn drat_trim_reads_binary(data: &[u8]) -> bool {
    let Some(&c1) = data.first() else { return true };
    if bin_char(c1) {
        return true;
    }
    let mut comment = c1 == b'c';
    let Some(&c2) = data.get(1) else { return true };
    if bin_char(c2) {
        return true;
    }
    if c2 != b' ' {
        comment = false;
    }
    for &c in data.iter().skip(2).take(10) {
        if bin_char(c) && (!comment || !(65..=122).contains(&c)) {
            return true;
        }
    }
    false
}

/// The lines of a DRAT proof: (deletion, literals, byte span in the file).  A binary proof is
/// read as drat-trim reads it; a text proof only when it is written one lemma a line in plain
/// decimal (drat-trim reads its text literals with `%i`, for which a leading 0 means octal), and
/// anything else ends the tool with an error rather than with a reading drat-trim may not share.
struct Proof {
    data: Vec<u8>,
    binary: bool,
    pos: usize,
}

impl Proof {
    fn open(path: &str) -> Proof {
        let mut data = Vec::new();
        File::open(path).and_then(|mut f| f.read_to_end(&mut data)).unwrap_or_else(|e| die(&format!("{}: {}", path, e)));
        let binary = drat_trim_reads_binary(&data);
        Proof { data, binary, pos: 0 }
    }

    /// The next line: whether it deletes, its literals, and where it starts and ends.
    fn next(&mut self, lits: &mut Vec<i32>) -> Option<(bool, usize, usize)> {
        lits.clear();
        if self.binary {
            if self.pos >= self.data.len() {
                return None;
            }
            let start = self.pos;
            let del = match self.data[self.pos] {
                b'a' => false,
                b'd' => true,
                _ => die("a binary proof line that starts with neither 'a' nor 'd'"),
            };
            self.pos += 1;
            loop {
                let mut u: u64 = 0;
                let mut shift = 0;
                loop {
                    let Some(&b) = self.data.get(self.pos) else { die("the binary proof ends inside a line") };
                    self.pos += 1;
                    u |= ((b & 0x7f) as u64) << shift;
                    if b & 0x80 == 0 {
                        break;
                    }
                    shift += 7;
                    if shift > 35 {
                        die("a literal too large in the binary proof");
                    }
                }
                if u == 0 {
                    return Some((del, start, self.pos));
                }
                if u < 2 {
                    die("a literal of variable 0 in the binary proof");
                }
                let v = (u >> 1) as i64;
                if v > i32::MAX as i64 {
                    die("a literal too large in the binary proof");
                }
                lits.push(if u & 1 == 1 { -(v as i32) } else { v as i32 });
            }
        }
        loop {
            if self.pos >= self.data.len() {
                return None;
            }
            let start = self.pos;
            let end = self.data[self.pos..].iter().position(|&b| b == b'\n').map(|p| self.pos + p + 1).unwrap_or(self.data.len());
            let text = &self.data[start..end];
            self.pos = end;
            let toks: Vec<&[u8]> = text.split(|b| b.is_ascii_whitespace()).filter(|t| !t.is_empty()).collect();
            if toks.is_empty() {
                continue;
            }
            let mut i = 0;
            let del = toks[0] == b"d";
            if del {
                i = 1;
            }
            let mut ended = false;
            while i < toks.len() {
                let t = toks[i];
                i += 1;
                let digits = if t.first() == Some(&b'-') { &t[1..] } else { t };
                let plain = !digits.is_empty() && digits.iter().all(|b| b.is_ascii_digit()) && (digits[0] != b'0' || t == b"0");
                if !plain {
                    die("a token of the text proof that is no plain decimal literal");
                }
                if t == b"0" {
                    ended = true;
                    break;
                }
                let x: i64 = std::str::from_utf8(t).ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| die("a literal too large in the text proof"));
                if x.unsigned_abs() > i32::MAX as u64 {
                    die("a literal too large in the text proof");
                }
                lits.push(x as i32);
            }
            if !ended || i != toks.len() {
                die("a text proof line that is not one lemma ending in 0");
            }
            return Some((del, start, end));
        }
    }
}

/// What the tool knows about a new variable.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Unseen,
    /// Defined from this place in the order on, and still taking definitions.
    Open(u32),
    /// Named by a line that is no definition: takes no more.
    Closed(u32),
    /// Named before it was defined: never a candidate.
    Never,
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        die("usage: twin-check FORMULA.cnf PROOF OUT.cnf OUT.proof");
    }
    let (formula, proof_path, out_cnf, out_proof) = (&args[1], &args[2], &args[3], &args[4]);
    // TWIN_CHECK_UNGUARDED moves every accepted variable: only for the selftest of
    // tools/twin_gate.py, which then has to fall back on the proof as written
    let guard = std::env::var_os("TWIN_CHECK_UNGUARDED").is_none();

    // the formula: its variables and its clauses of at most MAXK literals
    let mut known: Set = Set::default();
    let mut occurs: Vec<bool> = Vec::new();
    let mut clauses = 0u64;
    let mut max_var = 0usize;
    {
        let f = File::open(formula).unwrap_or_else(|e| die(&format!("{}: {}", formula, e)));
        let mut cnf = Cnf::new(BufReader::with_capacity(1 << 20, f));
        let mut c = Vec::new();
        while cnf.next(&mut c) {
            clauses += 1;
            for &l in &c {
                let v = l.unsigned_abs() as usize;
                if v >= occurs.len() {
                    occurs.resize(v + 1, false);
                }
                occurs[v] = true;
                max_var = max_var.max(v);
            }
            if let (Some(k), _) = key_of(&c) {
                known.insert(k);
            }
        }
    }
    let is_old = |v: usize, occurs: &Vec<bool>| v < occurs.len() && occurs[v];

    // pass 1: the definitions of the new variables, by variable
    let mut proof = Proof::open(proof_path);
    let mut state: Vec<State> = Vec::new();
    let mut order: Vec<u32> = Vec::new(); // the new variables in the order of their first definition
    let mut defs: Vec<Vec<(usize, Vec<i32>)>> = Vec::new(); // by order: (line, clause)
    let mut lines = 0usize;
    let mut lits = Vec::new();
    let mut new_seen = 0u64;
    // the new variable whose run of definitions is open
    let mut current: Option<usize> = None;
    // by literal: the first line that is an addition and no definition with it as first literal
    let mut first_kept: Vec<usize> = Vec::new();
    while let Some((del, _, _)) = proof.next(&mut lits) {
        let line = lines;
        lines += 1;
        if del {
            // a deletion ends the run of definitions that is open, and a new variable it names
            // before any definition is no candidate
            if let Some(w) = current.take() {
                if let State::Open(p) = state[w] {
                    state[w] = State::Closed(p);
                }
            }
            for &l in &lits {
                let v = l.unsigned_abs() as usize;
                if !is_old(v, &occurs) {
                    if v >= state.len() {
                        state.resize(v + 1, State::Unseen);
                    }
                    if state[v] == State::Unseen {
                        state[v] = State::Never;
                    }
                }
            }
            continue;
        }
        for &l in &lits {
            let v = l.unsigned_abs() as usize;
            if !is_old(v, &occurs) && v >= state.len() {
                state.resize(v + 1, State::Unseen);
            }
        }
        let mut definition = false;
        if let Some(&first) = lits.first() {
            let v = first.unsigned_abs() as usize;
            if !is_old(v, &occurs) {
                let mine = match state[v] {
                    State::Unseen => Some(order.len() as u32),
                    State::Open(o) if current == Some(v) => Some(o),
                    _ => None,
                };
                if let Some(o) = mine {
                    let rest_ok = lits[1..].iter().all(|&x| {
                        let u = x.unsigned_abs() as usize;
                        if u == v {
                            return false;
                        }
                        if is_old(u, &occurs) {
                            return true;
                        }
                        matches!(state[u], State::Open(p) | State::Closed(p) if p < o)
                    });
                    if rest_ok {
                        if state[v] == State::Unseen {
                            if let Some(w) = current {
                                if let State::Open(p) = state[w] {
                                    state[w] = State::Closed(p);
                                }
                            }
                            current = Some(v);
                            state[v] = State::Open(o);
                            order.push(v as u32);
                            defs.push(Vec::new());
                            new_seen += 1;
                        }
                        defs[o as usize].push((line, lits.clone()));
                        definition = true;
                    }
                }
            }
        }
        if !definition {
            // a line that stays: its first literal can be the pivot of a RAT step
            if let Some(&first) = lits.first() {
                let c = code(first);
                if c >= first_kept.len() {
                    first_kept.resize(c + 1, usize::MAX);
                }
                first_kept[c] = first_kept[c].min(line);
            }
            if let Some(w) = current.take() {
                if let State::Open(p) = state[w] {
                    state[w] = State::Closed(p);
                }
            }
            for &l in &lits {
                let v = l.unsigned_abs() as usize;
                if !is_old(v, &occurs) {
                    state[v] = match state[v] {
                        State::Open(o) => State::Closed(o),
                        State::Unseen => State::Never,
                        s => s,
                    };
                }
            }
        }
    }

    // the check, variable by variable in their order
    let mut moved: Vec<bool> = vec![false; lines];
    let mut moved_var: Vec<bool> = vec![false; state.len()];
    let (mut accepted, mut rejected, mut kept, mut moved_lines, mut lookups) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut extra: Vec<Vec<i32>> = Vec::new();
    for (o, &v) in order.iter().enumerate() {
        let start = defs[o][0].0;
        let v = v as i32;
        let pos: Vec<&Vec<i32>> = defs[o].iter().filter(|(_, c)| c[0] == v).map(|(_, c)| c).collect();
        let neg: Vec<&Vec<i32>> = defs[o].iter().filter(|(_, c)| c[0] == -v).map(|(_, c)| c).collect();
        let mut ok = true;
        let mut r: Vec<i32> = Vec::new();
        'all: for a in &pos {
            for b in &neg {
                r.clear();
                r.extend_from_slice(&a[1..]);
                r.extend_from_slice(&b[1..]);
                lookups += 1;
                match key_of(&r) {
                    (_, true) => {}
                    (Some(k), false) if known.contains(&k) => {}
                    _ => {
                        ok = false;
                        break 'all;
                    }
                }
            }
        }
        if !ok {
            rejected += 1;
            continue;
        }
        accepted += 1;
        // moved only when no line that stays before the definitions is a RAT step that a moved
        // clause would join (see the head of this file)
        let movable = defs[o].iter().all(|(_, c)| {
            c[1..].iter().all(|&m| {
                let u = m.unsigned_abs() as usize;
                if !is_old(u, &occurs) && !moved_var[u] {
                    return false;
                }
                first_kept.get(code(-m)).is_none_or(|&at| at > start)
            })
        });
        if !movable && guard {
            kept += 1;
            continue;
        }
        moved_var[v.unsigned_abs() as usize] = true;
        for (line, c) in &defs[o] {
            if let (Some(k), _) = key_of(c) {
                known.insert(k);
            }
            moved[*line] = true;
            moved_lines += 1;
            for &l in c {
                max_var = max_var.max(l.unsigned_abs() as usize);
            }
            extra.push(c.clone());
        }
    }

    // OUT.cnf: the formula's clauses as read, and the accepted definitions
    {
        let out = File::create(out_cnf).unwrap_or_else(|e| die(&format!("{}: {}", out_cnf, e)));
        let mut w = BufWriter::with_capacity(1 << 20, out);
        let total = clauses + extra.len() as u64;
        writeln!(w, "p cnf {} {}", max_var, total).unwrap_or_else(|e| die(&format!("{}", e)));
        let f = File::open(formula).unwrap_or_else(|e| die(&format!("{}: {}", formula, e)));
        let mut cnf = Cnf::new(BufReader::with_capacity(1 << 20, f));
        let mut c = Vec::new();
        let mut line = String::new();
        let emit = |w: &mut BufWriter<File>, c: &[i32], line: &mut String| {
            line.clear();
            for &l in c {
                line.push_str(&l.to_string());
                line.push(' ');
            }
            line.push_str("0\n");
            w.write_all(line.as_bytes()).unwrap_or_else(|e| die(&format!("{}", e)));
        };
        while cnf.next(&mut c) {
            emit(&mut w, &c, &mut line);
        }
        for c in &extra {
            emit(&mut w, c, &mut line);
        }
        w.flush().unwrap_or_else(|e| die(&format!("{}", e)));
    }
    // OUT.proof: every line that was not moved, byte for byte
    {
        let out = File::create(out_proof).unwrap_or_else(|e| die(&format!("{}: {}", out_proof, e)));
        let mut w = BufWriter::with_capacity(1 << 20, out);
        let mut again = Proof { data: std::mem::take(&mut proof.data), binary: proof.binary, pos: 0 };
        let mut i = 0usize;
        while let Some((_, start, end)) = again.next(&mut lits) {
            if !moved[i] {
                w.write_all(&again.data[start..end]).unwrap_or_else(|e| die(&format!("{}", e)));
            }
            i += 1;
        }
        if !again.binary && again.data.last().is_some_and(|&b| b != b'\n') {
            w.write_all(b"\n").unwrap_or_else(|e| die(&format!("{}", e)));
        }
        w.flush().unwrap_or_else(|e| die(&format!("{}", e)));
    }
    println!(
        "c twin-check clauses={} lines={} new={} accepted={} rejected={} kept={} moved={} lookups={} binary={}",
        clauses, lines, new_seen, accepted, rejected, kept, moved_lines, lookups, proof.binary as u8
    );
}
