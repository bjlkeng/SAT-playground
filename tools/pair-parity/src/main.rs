//! pair-parity: pairs and an odd count, read off a formula that we know nothing about.
//!
//! The argument, in everyday words.  19 dancers must all dance in couples.
//! "Everyone has a partner" and "nobody has two" cannot both hold: the number
//! of couples would be nine and a half.  In a formula: a variable for every
//! possible couple; for every dancer a group "exactly one of my couples is
//! true"; every couple variable is in two groups (its two dancers); the
//! number of groups is odd.  Add the groups up: twice the number of couples
//! equals 19.  Halve: contradiction.
//!
//! More generally: take any set of groups "exactly one of these literals".
//! If some of them can be picked so that every variable occurs an even
//! number of times among the picked groups while the number of ones they ask
//! for is odd, the formula has no model.
//!
//! This is the fast half of tools/pair_parity.py (steps 1 to 4 of its
//! docstring), with the same method, the same caps and the same statuses:
//!   1. Unit propagation at the root, and failed literals: set a literal,
//!      propagate; a conflict makes its negation a fact.  (Unit propagation:
//!      when all literals of a clause but one are false, the last is true.)
//!      Up to 5 rounds over all open literals.
//!   2. "Not both": a and b exclude each other when setting one makes
//!      propagation set the other false.
//!   3. Groups.  For a literal a, set a and the literals it excludes to
//!      false one after the other.  When propagation fails, or sets one of
//!      them true, the literals whose being false caused it form a clause
//!      "at least one of these" that the formula implies.  If they also
//!      exclude each other two by two, that is a group "exactly one".
//!   4. Even and odd: elimination over the groups.
//! Step 5, the proof and its check by VeriPB, stays in the Python tool:
//! `pair_parity.py check FILE DUMP` reads what `--dump` writes here.
//!
//! Propagation here looks at the clauses in the order the Python tool does,
//! and every choice with a tie is broken the same way.  So where both tools
//! finish they print the same numbers, `work` included, and comparing the
//! two lines is the test that this port is the same method.
//!
//!   pair-parity FILE [--seconds N] [--dump OUT]
//!
//! One line on standard output: "c pairparity status=... key=value ...".
//!   refuted        a contradiction among the groups (picked = how many)
//!   root-conflict  the formula's own units, or failed literals, refute it
//!   none           no contradiction among the groups found
//!   limit          a budget ran out; where= says which:
//!                    reading, probing, groups   the time of --seconds
//!                      (reading also: more than 2^30 variables or 2^31
//!                      literals, which this tool's numbers do not hold)
//!                    exclusions   more than 300 million "not both" entries
//!                      would have to be kept (4 bytes each; while they are
//!                      put together up to three such tables exist), or
//!                      the time ran out while they were put together
//!                    elimination  the stored rows of step 4 pass 2 GiB, or
//!                      the time
//!                    memory   the process was refused memory (it runs
//!                      under a limit and the formula does not fit)
//! `seconds` is the whole run, reading included (`read_seconds` is that
//! part); `work` counts the watch entries that propagation looked at, as in
//! the Python tool; `peak_mb` is the most memory the process held.
//!
//! --dump OUT writes what the proof needs, for `refuted` and for a
//! `root-conflict` that failed literals gave: line 1 "facts" and the failed
//! literals in the order found, then one line "group l1 l2 ..." for every
//! picked group.  For any other status nothing is written (a file that is
//! already there is left as it is).
//!
//! FILE is DIMACS, plain or .xz.  The 2026 suite is never read.

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

type Lit = u32; // 2 * variable + (1 when negative), as ix() in the Python tool

/// A literal that excludes more than this many others is not looked at.
const MAX_NEIGHBOURS: usize = 4000;
// the ranking of a literal's neighbours packs a place among them into 12 bits
const _: () = assert!(MAX_NEIGHBOURS <= 4096);
/// Orders tried for one literal.
const PASSES: usize = 4;
/// Rounds of failed-literal probing.
const ROUNDS: usize = 5;
/// The most "not both" entries that are kept (4 bytes each).
const MAX_EXCLUSION_ENTRIES: usize = 300_000_000;
/// The most memory the rows of the elimination may take.
const MAX_ELIMINATION_BYTES: usize = 2 << 30;
/// How much counted work passes between two looks at the clock.
const CLOCK_STEP: u64 = 1 << 20;

// A watch entry and a reason are one number.  With the top bit set it stands
// for a two-literal clause and the rest is that clause's other literal;
// without it, it is where a longer clause starts in the clause store.
const BIN: u32 = 1 << 31;
const ASSUMED: u32 = u32::MAX; // reason: the literal was set by us, on trial
const AT_ROOT: u32 = u32::MAX - 1; // reason: a unit of the formula, or a fact

/// All memory is asked for through here, so that "no more memory" under a
/// limit ends the run with a status line, like any other budget, and not
/// with a crash.  Otherwise this is the system's allocator, unchanged.
struct Memory;

unsafe impl GlobalAlloc for Memory {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc(layout);
        if p.is_null() {
            out_of_memory();
        }
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc_zeroed(layout);
        if p.is_null() {
            out_of_memory();
        }
        p
    }
    unsafe fn realloc(&self, old: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let p = System.realloc(old, layout, size);
        if p.is_null() {
            out_of_memory();
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        System.dealloc(p, layout)
    }
}

#[global_allocator]
static MEMORY: Memory = Memory;

/// Say so in the one line this tool prints, and end.  Nothing here may ask
/// for memory, so the line is fixed text written straight to standard output
/// (nothing else has been printed there yet: the result line comes last).
#[cold]
fn out_of_memory() -> ! {
    use std::os::fd::FromRawFd;
    let mut out = unsafe { File::from_raw_fd(1) };
    let _ = out.write_all(b"c pairparity status=limit where=memory\n");
    std::mem::forget(out);
    std::process::exit(0);
}

fn lit_of(x: i64) -> Lit {
    2 * x.unsigned_abs() as u32 + (x < 0) as u32
}

fn dimacs(l: Lit) -> i64 {
    let v = (l >> 1) as i64;
    if l & 1 == 1 {
        -v
    } else {
        v
    }
}

/// The time budget.  Every loop that can run long counts its work here, and
/// every so often the count leads to a look at the real clock.
struct Clock {
    start: Instant,
    seconds: f64,
    ops: u64,
    next: u64,
    out: bool,
}

impl Clock {
    fn new(start: Instant, seconds: f64) -> Clock {
        Clock { start, seconds, ops: 0, next: 0, out: false }
    }

    /// Count `n` steps of work.  True when the time is up (and from then on).
    #[inline(always)]
    fn tick(&mut self, n: u64) -> bool {
        self.ops += n;
        if self.ops >= self.next {
            self.look();
        }
        self.out
    }

    #[cold]
    fn look(&mut self) {
        self.next = self.ops + CLOCK_STEP;
        if self.start.elapsed().as_secs_f64() > self.seconds {
            self.out = true;
        }
    }
}

/// The formula as read: every clause without doubled literals, clauses with
/// x and not x dropped (they say nothing), in the order of the file.
struct Formula {
    nv: usize,
    n_clauses: usize,
    /// clauses of two or more literals, one after the other: length, literals
    store: Vec<u32>,
    units: Vec<Lit>,
    empty: bool, // the file has a clause with no literal
}

/// Why reading stopped without a formula.
enum NoFormula {
    /// the time ran out, or the formula is too large for this tool's numbers
    Limit,
    Bad(String),
}

fn read_cnf(path: &str, clock: &mut Clock) -> Result<Formula, NoFormula> {
    let bad = NoFormula::Bad;
    // the holdout is told by where the file really is, so a link into it counts
    let real = std::fs::canonicalize(path).map_err(|e| bad(format!("{path}: {e}")))?;
    if real.components().any(|c| c.as_os_str() == "sat-comp-2026") {
        return Err(bad("the 2026 suite is held out and is never read".into()));
    }
    let mut child = None;
    let reader: Box<dyn Read> = if path.ends_with(".xz") {
        let mut c = Command::new("xz")
            .arg("-dc")
            .arg(path)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| bad(format!("xz: {e}")))?;
        let out = c.stdout.take().unwrap();
        child = Some(c);
        Box::new(out)
    } else {
        Box::new(File::open(path).map_err(|e| bad(format!("{path}: {e}")))?)
    };
    let parsed = parse_dimacs(BufReader::with_capacity(1 << 20, reader), clock);
    if let Some(mut c) = child {
        if parsed.is_err() {
            let _ = c.kill();
        }
        // a file that xz cannot unpack to its end is no formula, whatever was read of it
        let st = c.wait().map_err(|e| bad(format!("xz: {e}")))?;
        if parsed.is_ok() && !st.success() {
            return Err(bad(format!("{path}: xz failed ({st})")));
        }
    }
    parsed
}

fn parse_dimacs<R: BufRead>(mut rd: R, clock: &mut Clock) -> Result<Formula, NoFormula> {
    let bad = |s: &str| NoFormula::Bad(s.to_string());
    let mut f = Formula { nv: 0, n_clauses: 0, store: Vec::new(), units: Vec::new(), empty: false };
    let mut cur: Vec<Lit> = Vec::new();
    let mut seen: Vec<u32> = Vec::new(); // by literal: the last long clause it was seen in
    let mut stamp = 0u32;
    let mut line = Vec::new();
    loop {
        line.clear();
        let n = rd.read_until(b'\n', &mut line).map_err(|e| NoFormula::Bad(e.to_string()))?;
        if n == 0 {
            break;
        }
        if clock.tick(n as u64) {
            return Err(NoFormula::Limit);
        }
        let first = line.iter().copied().find(|c| !c.is_ascii_whitespace());
        match first {
            None | Some(b'c') | Some(b'%') => continue,
            Some(b'p') => {
                let text = String::from_utf8_lossy(&line);
                let mut it = text.split_whitespace().skip(2);
                let header: usize = it.next().and_then(|t| t.parse().ok()).ok_or_else(|| bad("bad p line"))?;
                if header > (1 << 30) - 2 {
                    return Err(NoFormula::Limit);
                }
                f.nv = f.nv.max(header);
                continue;
            }
            _ => {}
        }
        let mut i = 0;
        while i < line.len() {
            while i < line.len() && line[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= line.len() {
                break;
            }
            let negative = line[i] == b'-';
            if negative {
                i += 1;
            }
            let mut x: i64 = 0;
            let from = i;
            while i < line.len() && line[i].is_ascii_digit() {
                x = x * 10 + (line[i] - b'0') as i64;
                if x > (1 << 30) - 2 {
                    return Err(NoFormula::Limit);
                }
                i += 1;
            }
            if i == from {
                return Err(bad("not a DIMACS file"));
            }
            if x == 0 {
                add_clause(&mut f, &mut cur, &mut seen, &mut stamp)?;
            } else {
                f.nv = f.nv.max(x as usize);
                cur.push(lit_of(if negative { -x } else { x }));
            }
        }
    }
    if !cur.is_empty() {
        return Err(bad("the last clause has no closing 0"));
    }
    Ok(f)
}

/// One clause of the file into the formula.  A literal written twice is kept
/// once, at its first place; a clause with x and not x is dropped.
fn add_clause(f: &mut Formula, cur: &mut Vec<Lit>, seen: &mut Vec<u32>, stamp: &mut u32) -> Result<(), NoFormula> {
    f.n_clauses += 1;
    let mut both_signs = false;
    let mut kept = 0;
    if cur.len() <= 8 {
        // short: compare every literal with the ones kept so far
        for i in 0..cur.len() {
            let x = cur[i];
            let mut twice = false;
            for j in 0..kept {
                if cur[j] == x {
                    twice = true;
                    break;
                }
                if cur[j] == x ^ 1 {
                    both_signs = true;
                }
            }
            if !twice {
                cur[kept] = x;
                kept += 1;
            }
        }
    } else {
        // long: a table by literal that says "seen in this clause"
        if *stamp == u32::MAX {
            seen.iter_mut().for_each(|s| *s = 0);
            *stamp = 0;
        }
        *stamp += 1;
        if seen.len() < 2 * f.nv + 2 {
            seen.resize(2 * f.nv + 2, 0);
        }
        for i in 0..cur.len() {
            let x = cur[i];
            if seen[x as usize] == *stamp {
                continue;
            }
            if seen[(x ^ 1) as usize] == *stamp {
                both_signs = true;
            }
            seen[x as usize] = *stamp;
            cur[kept] = x;
            kept += 1;
        }
    }
    cur.truncate(kept);
    if !both_signs {
        match cur.len() {
            0 => f.empty = true,
            1 => f.units.push(cur[0]),
            n => {
                if f.store.len() + n + 1 >= BIN as usize {
                    return Err(NoFormula::Limit); // a place in the store has to fit in 31 bits
                }
                f.store.push(n as u32);
                f.store.extend_from_slice(cur);
            }
        }
    }
    cur.clear();
    Ok(())
}

/// What a round of propagation ended with.
#[derive(Clone, Copy)]
enum Hit {
    /// nothing: every clause still has a literal that is not false
    Quiet,
    /// a clause of three or more literals is all false (where it starts)
    Long(u32),
    /// a two-literal clause is all false (its two literals)
    Pair(Lit, Lit),
    /// the time is up; the propagation is not finished
    Time,
}

/// Unit propagation with two watched literals, a trail, and the reason of
/// every literal.  It visits clauses in the order the Python tool does, so
/// the two tools find the same conflicts and the same reasons.
struct Prop {
    nv: usize,
    val: Vec<i8>,          // by literal: 1 true, -1 false, 0 open
    watch: Vec<Vec<u32>>,  // by literal: the clauses that watch it
    store: Vec<u32>,       // clauses: length, literals; the first two are the watched ones
    trail: Vec<Lit>,
    reason: Vec<u32>,      // by variable
    pos: Vec<u32>,         // by variable: its place on the trail
    qhead: usize,
    ok: bool,
    loaded: bool,          // false when the time ran out while the clauses were put in
    root: usize,           // the trail up to here holds for good
    work: u64,             // watch entries looked at
    clock: Clock,
    // scratch for causes() and demand()
    seen_var: Vec<u32>,
    seen_stamp: u32,
    in_order: Vec<u32>,
    order_stamp: u32,
    stack: Vec<Lit>,
}

impl Prop {
    fn new(f: Formula, mut clock: Clock) -> Prop {
        let n = 2 * f.nv + 2;
        // count first, so that every watch list is made once at its size
        let mut count = vec![0u32; n];
        let mut i = 0;
        while i < f.store.len() && !clock.tick(4) {
            let len = f.store[i] as usize;
            count[f.store[i + 1] as usize] += 1;
            count[f.store[i + 2] as usize] += 1;
            i += len + 1;
        }
        let mut watch: Vec<Vec<u32>> = if clock.out {
            Vec::new()
        } else {
            count.iter().map(|&c| Vec::with_capacity(c as usize)).collect()
        };
        drop(count);
        let mut i = 0;
        while i < f.store.len() && !clock.tick(4) {
            let len = f.store[i] as usize;
            let (a, b) = (f.store[i + 1], f.store[i + 2]);
            if len == 2 {
                watch[a as usize].push(BIN | b);
                watch[b as usize].push(BIN | a);
            } else {
                watch[a as usize].push(i as u32);
                watch[b as usize].push(i as u32);
            }
            i += len + 1;
        }
        let loaded = !clock.out;
        let mut p = Prop {
            nv: f.nv,
            val: vec![0; n],
            watch,
            store: f.store,
            trail: Vec::new(),
            reason: vec![AT_ROOT; f.nv + 1],
            pos: vec![0; f.nv + 1],
            qhead: 0,
            ok: !f.empty,
            loaded,
            root: 0,
            work: 0,
            clock,
            seen_var: vec![0; f.nv + 1],
            seen_stamp: 0,
            in_order: vec![0; n],
            order_stamp: 0,
            stack: Vec::new(),
        };
        if !loaded {
            return p;
        }
        for &u in &f.units {
            match p.val[u as usize] {
                -1 => p.ok = false,
                0 => p.set(u, AT_ROOT),
                _ => {}
            }
        }
        if p.ok && !matches!(p.propagate(), Hit::Quiet | Hit::Time) {
            p.ok = false;
        }
        p.root = p.trail.len();
        p
    }

    #[inline(always)]
    fn set(&mut self, x: Lit, why: u32) {
        self.val[x as usize] = 1;
        self.val[(x ^ 1) as usize] = -1;
        self.pos[(x >> 1) as usize] = self.trail.len() as u32;
        self.reason[(x >> 1) as usize] = why;
        self.trail.push(x);
    }

    /// Follow every literal on the trail that has not been followed yet.
    fn propagate(&mut self) -> Hit {
        while self.qhead < self.trail.len() {
            let fl = self.trail[self.qhead] ^ 1; // this literal has just become false
            let mut ws = std::mem::take(&mut self.watch[fl as usize]);
            let n = ws.len();
            if self.clock.tick(n as u64 + 1) {
                self.watch[fl as usize] = ws;
                return Hit::Time;
            }
            self.qhead += 1;
            self.work += n as u64;
            let mut scanned = 0u64;
            let (mut i, mut j) = (0, 0);
            let mut hit = Hit::Quiet;
            while i < n {
                let e = ws[i];
                i += 1;
                if e & BIN != 0 {
                    // a two-literal clause: the other literal has to be true
                    let o = e & !BIN;
                    ws[j] = e;
                    j += 1;
                    match self.val[o as usize] {
                        1 => {}
                        0 => self.set(o, BIN | fl),
                        _ => {
                            hit = Hit::Pair(fl, o);
                            break;
                        }
                    }
                    continue;
                }
                let at = e as usize;
                let len = self.store[at] as usize;
                let c = &mut self.store[at + 1..at + 1 + len];
                if c[0] == fl {
                    c.swap(0, 1);
                }
                let o = c[0]; // the other watched literal
                if self.val[o as usize] == 1 {
                    ws[j] = e;
                    j += 1;
                    continue;
                }
                // look for another literal to watch in place of the false one
                let mut moved = false;
                for k in 2..len {
                    if self.val[c[k] as usize] != -1 {
                        c.swap(1, k);
                        self.watch[c[1] as usize].push(e);
                        moved = true;
                        scanned += k as u64;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                scanned += len as u64;
                ws[j] = e;
                j += 1;
                if self.val[o as usize] == -1 {
                    hit = Hit::Long(e);
                    break;
                }
                self.set(o, e);
            }
            // on a conflict the entries not looked at stay as they are
            while i < n {
                ws[j] = ws[i];
                j += 1;
                i += 1;
            }
            ws.truncate(j);
            self.watch[fl as usize] = ws;
            self.clock.ops += scanned;
            if !matches!(hit, Hit::Quiet) {
                return hit;
            }
        }
        Hit::Quiet
    }

    /// Take back everything on the trail from place `size` on.
    fn back(&mut self, size: usize) {
        while self.trail.len() > size {
            let x = self.trail.pop().unwrap();
            self.val[x as usize] = 0;
            self.val[(x ^ 1) as usize] = 0;
        }
        self.qhead = size;
    }

    /// x is true in every model: set it at the root for good.
    fn fact(&mut self, x: Lit) {
        debug_assert_eq!(self.trail.len(), self.root);
        if self.val[x as usize] == -1 {
            self.ok = false;
            return;
        }
        if self.val[x as usize] == 0 {
            self.set(x, AT_ROOT);
            if !matches!(self.propagate(), Hit::Quiet | Hit::Time) {
                self.ok = false;
            }
        }
        self.root = self.trail.len();
    }

    /// The literals we set on trial that the false literals on `self.stack`
    /// go back to.  They are appended to `out`.
    fn causes(&mut self, out: &mut Vec<Lit>) {
        if self.seen_stamp == u32::MAX {
            self.seen_var.iter_mut().for_each(|s| *s = 0);
            self.seen_stamp = 0;
        }
        self.seen_stamp += 1;
        while let Some(y) = self.stack.pop() {
            let v = (y >> 1) as usize;
            if self.seen_var[v] == self.seen_stamp || (self.pos[v] as usize) < self.root {
                continue;
            }
            self.seen_var[v] = self.seen_stamp;
            let r = self.reason[v];
            if r == ASSUMED {
                out.push(self.trail[self.pos[v] as usize]);
            } else if r == AT_ROOT {
                continue;
            } else if r & BIN != 0 {
                self.stack.push(r & !BIN);
            } else {
                let at = r as usize;
                let len = self.store[at] as usize;
                for k in at + 1..at + 1 + len {
                    let z = self.store[k];
                    if (z >> 1) as usize != v {
                        self.stack.push(z);
                    }
                }
            }
        }
    }

    /// Put the literals of a clause on the stack, all but `skip`.
    fn push_clause(&mut self, r: u32, skip: Lit) {
        if r & BIN != 0 {
            self.stack.push(r & !BIN);
        } else {
            let at = r as usize;
            let len = self.store[at] as usize;
            for k in at + 1..at + 1 + len {
                let z = self.store[k];
                if z != skip {
                    self.stack.push(z);
                }
            }
        }
    }

    /// Set the literals of `order` false one after the other.  Returns the
    /// first clause "at least one of these" that shows, as literals of
    /// `order`, or None.  It shows when propagation fails, or when it sets a
    /// literal of `order` true: the ones set false so far then leave that
    /// one as the last.  (None also when the time ran out: the caller looks
    /// at the clock.)
    fn demand(&mut self, order: &[Lit]) -> Option<Vec<Lit>> {
        let base = self.trail.len();
        if self.order_stamp == u32::MAX {
            self.in_order.iter_mut().for_each(|s| *s = 0);
            self.order_stamp = 0;
        }
        self.order_stamp += 1;
        for &b in order {
            self.in_order[b as usize] = self.order_stamp;
        }
        let mut found: Option<Vec<Lit>> = None;
        for &b in order {
            if self.val[b as usize] != 0 {
                continue; // false already; or true at the root
            }
            let mark = self.trail.len();
            self.set(b ^ 1, ASSUMED);
            let mut out = Vec::new();
            match self.propagate() {
                Hit::Time => break,
                Hit::Long(at) => {
                    self.stack.clear();
                    self.push_clause(at, u32::MAX);
                    self.causes(&mut out);
                    for x in out.iter_mut() {
                        *x ^= 1;
                    }
                    found = Some(out);
                    break;
                }
                Hit::Pair(x, y) => {
                    self.stack.clear();
                    self.stack.push(x);
                    self.stack.push(y);
                    self.causes(&mut out);
                    for x in out.iter_mut() {
                        *x ^= 1;
                    }
                    found = Some(out);
                    break;
                }
                Hit::Quiet => {
                    // did the ones already false force one of the list true?
                    let mut forced = None;
                    for i in mark + 1..self.trail.len() {
                        let t = self.trail[i];
                        if self.in_order[t as usize] == self.order_stamp {
                            forced = Some(t);
                            break;
                        }
                    }
                    if let Some(t) = forced {
                        let r = self.reason[(t >> 1) as usize];
                        self.stack.clear();
                        self.push_clause(r, t);
                        self.causes(&mut out);
                        for x in out.iter_mut() {
                            *x ^= 1;
                        }
                        out.push(t);
                        found = Some(out);
                        break;
                    }
                }
            }
        }
        self.back(base);
        found
    }
}

/// What the run found.  A field that is None is not printed, as in the
/// Python tool: it says how far the run came.
#[derive(Default)]
struct Res {
    status: &'static str,
    place: &'static str, // for status limit: the step the budget ran out in
    vars: Option<usize>,
    clauses: Option<usize>,
    root_units: Option<usize>,
    rounds: Option<usize>,
    failed: Option<usize>,
    exclusions: Option<u64>,
    demands: Option<u64>,
    groups: Option<usize>,
    largest_group: Option<usize>,
    picked: Option<usize>,
    picked_sizes: Option<String>,
    work: Option<u64>,
    /// the failed literals' negations in the order found, when a proof can be written
    facts: Option<Vec<Lit>>,
    /// the picked groups, for status refuted
    picked_groups: Option<Vec<Vec<Lit>>>,
}

impl Res {
    fn limit(&mut self, place: &'static str) {
        self.status = "limit";
        self.place = place;
    }
}

fn say(clock: &Clock, text: &str) {
    eprintln!("c {text}, {:.1} s", clock.start.elapsed().as_secs_f64());
}

/// How many numbers are in the sorted lists `a` or `b`; with `out` they are
/// written there too, in rising order.
fn union_sorted(a: &[u32], b: &[u32], mut out: Option<&mut Vec<u32>>) -> usize {
    let (mut i, mut j, mut n) = (0, 0, 0);
    while i < a.len() || j < b.len() {
        let x = if j == b.len() || (i < a.len() && a[i] <= b[j]) {
            if j < b.len() && a[i] == b[j] {
                j += 1;
            }
            i += 1;
            a[i - 1]
        } else {
            j += 1;
            b[j - 1]
        };
        n += 1;
        if let Some(o) = out.as_mut() {
            o.push(x);
        }
    }
    n
}

/// Steps 1 to 4.
fn analyse(p: &mut Prop, res: &mut Res) {
    res.status = "none";
    if !p.loaded {
        return res.limit("reading");
    }
    res.root_units = Some(p.root);
    if p.clock.out {
        return res.limit("probing");
    }
    if !p.ok {
        res.status = "root-conflict";
        return;
    }
    let n = 2 * p.nv + 2;

    // 1 and 2: every open literal set once; rounds until no literal fails any more.
    // What followed from x in the last round is kept: imp[imp_start[x] .. imp_start[x + 1]].
    let mut facts: Vec<Lit> = Vec::new();
    let mut imp: Vec<u32> = Vec::new();
    let mut imp_start: Vec<u32> = vec![0; n + 1];
    let mut tried: Vec<bool> = vec![false; n]; // set in this round without failing
    for round in 1..=ROUNDS {
        let mut changed = false;
        imp.clear();
        tried.iter_mut().for_each(|t| *t = false);
        for x in 2..n {
            imp_start[x] = imp.len() as u32;
            if p.val[x] != 0 {
                continue;
            }
            let base = p.trail.len();
            p.set(x as Lit, ASSUMED);
            match p.propagate() {
                Hit::Time => return res.limit("probing"),
                Hit::Quiet => {
                    let out = &p.trail[base + 1..];
                    if imp.len() + out.len() > MAX_EXCLUSION_ENTRIES {
                        return res.limit("exclusions");
                    }
                    imp.extend_from_slice(out);
                    tried[x] = true;
                    p.back(base);
                }
                Hit::Long(_) | Hit::Pair(..) => {
                    // x fails: its negation is a fact
                    p.back(base);
                    let fact = x as Lit ^ 1;
                    facts.push(fact);
                    p.fact(fact);
                    changed = true;
                    if p.clock.out {
                        return res.limit("probing");
                    }
                    if !p.ok {
                        res.status = "root-conflict";
                        res.failed = Some(facts.len());
                        res.facts = Some(facts);
                        return;
                    }
                }
            }
        }
        imp_start[n] = imp.len() as u32;
        res.rounds = Some(round);
        if !changed {
            break;
        }
    }
    res.failed = Some(facts.len());

    // "x excludes b": setting x made propagation set b false, or the other way round.
    // Only literals that are open at the end and did not fail in the last round count.
    for x in 2..n {
        if p.val[x] != 0 {
            tried[x] = false;
        }
    }
    let counts = tried; // from here on: the literal can be in an exclusion
    // the lists as probing gave them, one direction: keep what counts, sorted
    let mut w = 0usize;
    let mut s = imp_start[2] as usize;
    for x in 2..n {
        let e = imp_start[x + 1] as usize;
        imp_start[x] = w as u32;
        if counts[x] {
            let from = w;
            for i in s..e {
                let b = imp[i] ^ 1;
                if counts[b as usize] {
                    imp[w] = b;
                    w += 1;
                }
            }
            imp[from..w].sort_unstable();
            if p.clock.tick((w - from) as u64) {
                return res.limit("exclusions");
            }
        }
        s = e;
    }
    imp_start[n] = w as u32;
    imp.truncate(w);
    imp.shrink_to_fit();
    // the other direction: for b, every x whose list holds b (they come out sorted)
    let mut back_start: Vec<u32> = vec![0; n + 1];
    for part in imp.chunks(1 << 16) {
        for &b in part {
            back_start[b as usize + 1] += 1;
        }
        if p.clock.tick(part.len() as u64) {
            return res.limit("exclusions");
        }
    }
    for x in 0..n {
        back_start[x + 1] += back_start[x];
    }
    let mut back: Vec<u32> = vec![0; imp.len()];
    {
        let mut fill: Vec<u32> = back_start[..n].to_vec();
        for x in 2..n {
            let list = &imp[imp_start[x] as usize..imp_start[x + 1] as usize];
            for &b in list {
                back[fill[b as usize] as usize] = x as u32;
                fill[b as usize] += 1;
            }
            if p.clock.tick(list.len() as u64) {
                return res.limit("exclusions");
            }
        }
    }
    // both directions together: first count, so that the cap is asked before the memory
    let mut total = 0usize;
    for x in 2..n {
        let a = &imp[imp_start[x] as usize..imp_start[x + 1] as usize];
        let b = &back[back_start[x] as usize..back_start[x + 1] as usize];
        total += if b.is_empty() { a.len() } else { union_sorted(a, b, None) };
        if p.clock.tick((a.len() + b.len()) as u64) {
            return res.limit("exclusions");
        }
    }
    if total > MAX_EXCLUSION_ENTRIES {
        return res.limit("exclusions");
    }
    let mut excl: Vec<u32> = Vec::with_capacity(total);
    let mut excl_start: Vec<u32> = vec![0; n + 1];
    for x in 2..n {
        excl_start[x] = excl.len() as u32;
        let a = &imp[imp_start[x] as usize..imp_start[x + 1] as usize];
        let b = &back[back_start[x] as usize..back_start[x + 1] as usize];
        union_sorted(a, b, Some(&mut excl));
        if p.clock.tick((a.len() + b.len()) as u64) {
            return res.limit("exclusions");
        }
    }
    excl_start[n] = excl.len() as u32;
    drop(imp);
    drop(imp_start);
    drop(back);
    drop(back_start);
    res.exclusions = Some(total as u64 / 2);
    say(&p.clock, &format!("probed: {} failed literals, {} exclusions", facts.len(), total / 2));
    let ex = |x: usize| &excl[excl_start[x] as usize..excl_start[x + 1] as usize];
    // by literal: where in its list the literals above itself start ("excludes" goes both
    // ways, so every pair is in two lists, and step 3 looks at it from the smaller literal)
    let above_start: Vec<u32> = (0..n).map(|x| excl_start[x] + ex(x).partition_point(|&u| u <= x as u32) as u32).collect();

    // 3: groups.  For a literal a: first all it excludes, set false in rising order (no
    // clause shows: nothing to find near a).  Then sets of literals that exclude each other
    // two by two (cliques), a first, grown greedily and so that each new one holds literals
    // no group of a has yet; the clause that shows inside such a set is a group.
    let mut groups: Vec<Vec<Lit>> = Vec::new();
    let mut known: HashSet<Vec<Lit>> = HashSet::new();
    let mut member: HashMap<Lit, Vec<u32>> = HashMap::new(); // literal -> the groups it is in
    let mut demands = 0u64;
    let mut place: Vec<u32> = vec![0; n]; // by literal: 1 + its place among a's neighbours
    let mut order: Vec<Lit> = Vec::new();
    let mut rows: Vec<u64> = Vec::new(); // who excludes whom among the neighbours, as bits
    let mut ranked: Vec<u64> = Vec::new();
    for a in 2..n {
        if !counts[a] {
            continue;
        }
        let nb = ex(a);
        let k = nb.len();
        if k == 0 || k > MAX_NEIGHBOURS {
            continue;
        }
        if p.clock.tick(k as u64) {
            return res.limit("groups");
        }
        let words = (k + 63) / 64;
        for (i, &v) in nb.iter().enumerate() {
            place[v as usize] = i as u32 + 1;
        }
        // covered: the neighbours that a group of a holds already
        let mut covered = vec![0u64; words];
        if let Some(gs) = member.get(&(a as Lit)) {
            for &g in gs {
                for &x in &groups[g as usize] {
                    let i = place[x as usize];
                    if i != 0 {
                        covered[(i as usize - 1) >> 6] |= 1 << ((i - 1) & 63);
                    }
                }
            }
        }
        let all_covered = |covered: &[u64]| (0..k).all(|i| covered[i >> 6] >> (i & 63) & 1 == 1);
        let mut first_shows = false;
        if !all_covered(&covered) {
            order.clear();
            order.push(a as Lit);
            order.extend_from_slice(nb);
            first_shows = p.demand(&order).is_some();
            demands += 1;
        }
        if p.clock.out {
            return res.limit("groups");
        }
        if first_shows {
            // who excludes whom among the neighbours: row i has bit j when they exclude
            // each other.  A pair found from one side is written for both.  A short list is
            // walked, and only its part above its own literal; a long list is asked for
            // each neighbour instead.
            rows.clear();
            rows.resize(k * words, 0);
            let mut cost = 0u64;
            for (i, &v) in nb.iter().enumerate() {
                let ev = ex(v as usize);
                if ev.len() <= 16 * k {
                    let above = &excl[above_start[v as usize] as usize..excl_start[v as usize + 1] as usize];
                    for &u in above {
                        let j = place[u as usize] as usize;
                        if j != 0 {
                            rows[i * words + ((j - 1) >> 6)] |= 1 << ((j - 1) & 63);
                            rows[(j - 1) * words + (i >> 6)] |= 1 << (i & 63);
                        }
                    }
                    cost += above.len() as u64;
                } else {
                    for (j, u) in nb.iter().enumerate() {
                        if ev.binary_search(u).is_ok() {
                            rows[i * words + (j >> 6)] |= 1 << (j & 63);
                            rows[j * words + (i >> 6)] |= 1 << (i & 63);
                        }
                    }
                    cost += 16 * k as u64;
                }
            }
            if p.clock.tick(cost) {
                return res.limit("groups");
            }
            let near: Vec<u32> = (0..k).map(|i| rows[i * words..(i + 1) * words].iter().map(|w| w.count_ones()).sum()).collect();
            for _ in 0..PASSES {
                if all_covered(&covered) {
                    break;
                }
                let open_bit = |i: usize| covered[i >> 6] >> (i & 63) & 1 == 0; // not covered yet
                // for each neighbour: how many not yet covered ones it excludes
                let fresh: Vec<u32> = (0..k)
                    .map(|i| (0..words).map(|w| (rows[i * words + w] & !covered[w]).count_ones()).sum())
                    .collect();
                // the order to try them in: most uncovered ones excluded first, then most
                // neighbours excluded, then the uncovered before the covered, then the smaller
                // literal.  The four are packed into one number so that sorting is cheap.
                ranked.clear();
                ranked.extend((0..k).map(|i| {
                    (4095 - fresh[i] as u64) << 25 | (4095 - near[i] as u64) << 13 | (!open_bit(i) as u64) << 12 | i as u64
                }));
                ranked.sort_unstable();
                // start from the uncovered one that excludes the most uncovered ones
                let first = (0..k).filter(|&i| open_bit(i)).min_by_key(|&i| (std::cmp::Reverse(fresh[i]), i)).unwrap();
                // the clique: a, then every neighbour in ranked order that all taken so far exclude
                let mut fits = vec![u64::MAX; words];
                order.clear();
                order.push(a as Lit);
                let mut taken: Vec<usize> = Vec::new();
                for i in std::iter::once(first).chain(ranked.iter().map(|&key| (key & 4095) as usize)) {
                    if fits[i >> 6] >> (i & 63) & 1 == 1 {
                        order.push(nb[i]);
                        taken.push(i);
                        for w in 0..words {
                            fits[w] &= rows[i * words + w];
                        }
                    }
                }
                if p.clock.tick((k * words) as u64 * 2) {
                    return res.limit("groups");
                }
                let d = p.demand(&order);
                demands += 1;
                if p.clock.out {
                    return res.limit("groups");
                }
                if let Some(mut d) = d {
                    if d.len() >= 2 {
                        d.sort_unstable();
                        if known.insert(d.clone()) {
                            for &x in &d {
                                member.entry(x).or_default().push(groups.len() as u32);
                            }
                            groups.push(d);
                        }
                    }
                }
                for i in taken {
                    covered[i >> 6] |= 1 << (i & 63);
                }
            }
        }
        for &v in nb {
            place[v as usize] = 0;
        }
    }
    drop(known);
    drop(member);
    res.demands = Some(demands);
    res.groups = Some(groups.len());
    res.largest_group = Some(groups.iter().map(|g| g.len()).max().unwrap_or(0));
    say(&p.clock, &format!("groups: {}", groups.len()));

    // 4: even and odd.
    match eliminate(&groups, p.nv, &mut p.clock) {
        Odd::Limit => res.limit("elimination"),
        Odd::Nothing => {}
        Odd::Picked(ids) => {
            let picked: Vec<Vec<Lit>> = ids.iter().map(|&i| groups[i].clone()).collect();
            res.status = "refuted";
            res.picked = Some(picked.len());
            let lo = picked.iter().map(|g| g.len()).min().unwrap();
            let hi = picked.iter().map(|g| g.len()).max().unwrap();
            res.picked_sizes = Some(format!("{lo}-{hi}"));
            res.facts = Some(facts);
            res.picked_groups = Some(picked);
        }
    }
}

/// What the elimination ended with.
enum Odd {
    /// these groups (by number, rising) use every variable an even number of
    /// times and ask for an odd number of ones
    Picked(Vec<usize>),
    Nothing,
    Limit,
}

/// A stored row of the elimination: the variables of some groups added up,
/// even and odd.  Kept as a list of columns, or as bits when that is smaller.
enum Row {
    List(Vec<u32>),
    Bits { first_word: usize, words: Vec<u64> },
}

struct Pivot {
    row: Row,
    low_word: usize, // the lowest word of the working row it can touch
    odd: bool,       // the sum of its variables is odd
    group: u32,      // the group this row started from
    chain: usize,    // where its list of earlier rows starts in `chains`
}

/// Step 4.  A group "exactly one of l1..lk" says: its variables add up to
/// an odd number when the count of negated literals is even, to an even
/// number otherwise.  The groups are taken one by one; each is added to the
/// stored row that has the same highest variable until its highest variable
/// is new (then it is stored) or nothing is left.  Nothing left and "odd":
/// the groups that went into it are the contradiction.
///
/// Which groups went into a row is not carried along.  Every stored row
/// remembers the earlier rows that were added to it, and the picked groups
/// are counted back from that at the end.
fn eliminate(groups: &[Vec<Lit>], nv: usize, clock: &mut Clock) -> Odd {
    // columns: the variables that occur in a group, in rising order
    let mut column = vec![u32::MAX; nv + 1];
    for g in groups {
        for &x in g {
            column[(x >> 1) as usize] = 0;
        }
    }
    let mut columns = 0u32;
    for c in column.iter_mut() {
        if *c == 0 {
            *c = columns;
            columns += 1;
        }
    }
    let mut work = vec![0u64; (columns as usize + 63) / 64 + 1];
    let mut pivot_at = vec![u32::MAX; columns as usize]; // by highest column: the stored row
    let mut pivots: Vec<Pivot> = Vec::new();
    let mut chains: Vec<u32> = Vec::new();
    let mut used: Vec<u32> = Vec::new(); // the stored rows added to the row at hand
    let mut bytes = 0usize;
    for (gi, g) in groups.iter().enumerate() {
        let (mut lo, mut hi) = (usize::MAX, 0usize);
        let mut odd = true;
        for &x in g {
            let c = column[(x >> 1) as usize] as usize;
            work[c >> 6] ^= 1 << (c & 63);
            lo = lo.min(c >> 6);
            hi = hi.max(c >> 6);
            odd ^= x & 1 == 1;
        }
        used.clear();
        let mut cost = (hi - lo + 1) as u64;
        let mut w = hi as isize;
        let mut stored = false;
        loop {
            while w >= lo as isize && work[w as usize] == 0 {
                w -= 1;
            }
            if w < lo as isize {
                break; // nothing left
            }
            let top = w as usize * 64 + 63 - work[w as usize].leading_zeros() as usize;
            let at = pivot_at[top];
            if at == u32::MAX {
                // a new highest variable: keep the row
                let wu = w as usize;
                let ones: usize = work[lo..=wu].iter().map(|x| x.count_ones() as usize).sum();
                let row = if 4 * ones <= 8 * (wu - lo + 1) {
                    let mut list = Vec::with_capacity(ones);
                    for k in lo..=wu {
                        let mut bits = work[k];
                        while bits != 0 {
                            list.push((k * 64) as u32 + bits.trailing_zeros());
                            bits &= bits - 1;
                        }
                    }
                    bytes += 4 * ones;
                    Row::List(list)
                } else {
                    bytes += 8 * (wu - lo + 1);
                    Row::Bits { first_word: lo, words: work[lo..=wu].to_vec() }
                };
                bytes += 4 * used.len() + std::mem::size_of::<Pivot>();
                pivot_at[top] = pivots.len() as u32;
                pivots.push(Pivot { row, low_word: lo, odd, group: gi as u32, chain: chains.len() });
                chains.extend_from_slice(&used);
                stored = true;
                break;
            }
            let pv = &pivots[at as usize];
            match &pv.row {
                Row::List(list) => {
                    for &c in list {
                        work[(c >> 6) as usize] ^= 1 << (c & 63);
                    }
                    cost += list.len() as u64;
                }
                Row::Bits { first_word, words } => {
                    for (k, &x) in words.iter().enumerate() {
                        work[first_word + k] ^= x;
                    }
                    cost += words.len() as u64;
                }
            }
            lo = lo.min(pv.low_word);
            odd ^= pv.odd;
            used.push(at);
            if clock.tick(std::mem::take(&mut cost) + 1) {
                return Odd::Limit;
            }
        }
        for x in work[lo..=hi].iter_mut() {
            *x = 0;
        }
        if !stored && odd {
            // count back which groups are in: a stored row is in when it was added an odd
            // number of times, and then so are the rows that were added to it
            let mut times = vec![false; pivots.len()];
            for &at in &used {
                times[at as usize] ^= true;
            }
            let mut picked = vec![false; groups.len()];
            picked[gi] = true;
            for at in (0..pivots.len()).rev() {
                if !times[at] {
                    continue;
                }
                picked[pivots[at].group as usize] ^= true;
                let end = if at + 1 < pivots.len() { pivots[at + 1].chain } else { chains.len() };
                for &earlier in &chains[pivots[at].chain..end] {
                    times[earlier as usize] ^= true;
                }
            }
            let ids: Vec<usize> = (0..groups.len()).filter(|&i| picked[i]).collect();
            check_picked(groups, &ids, nv);
            return Odd::Picked(ids);
        }
        if bytes > MAX_ELIMINATION_BYTES || clock.tick(cost + used.len() as u64) {
            return Odd::Limit;
        }
    }
    Odd::Nothing
}

/// The claim itself, counted directly: among the picked groups every
/// variable occurs an even number of times and the ones asked for are odd.
/// A slip in the elimination must never come out as "refuted".
fn check_picked(groups: &[Vec<Lit>], ids: &[usize], nv: usize) {
    let mut times = vec![false; nv + 1];
    let mut odd = false;
    for &i in ids {
        odd ^= true;
        for &x in &groups[i] {
            times[(x >> 1) as usize] ^= true;
            odd ^= x & 1 == 1;
        }
    }
    assert!(odd && times.iter().all(|t| !t), "internal error: the picked groups do not add up to a contradiction");
}

/// The most memory this process has held, in megabytes (0 when unknown).
fn peak_mb() -> u64 {
    let Ok(text) = std::fs::read_to_string("/proc/self/status") else { return 0 };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: u64 = rest.split_whitespace().next().and_then(|t| t.parse().ok()).unwrap_or(0);
            return (kb + 512) / 1024;
        }
    }
    0
}

/// What the proof needs, as text: line 1 "facts" and the failed literals in the order found,
/// then a line "group l1 l2 ..." for every picked group.
fn dump_text(facts: &[Lit], groups: Option<&Vec<Vec<Lit>>>) -> String {
    let mut text = String::from("facts");
    for &x in facts {
        text.push_str(&format!(" {}", dimacs(x)));
    }
    text.push('\n');
    for g in groups.into_iter().flatten() {
        text.push_str("group");
        for &x in g {
            text.push_str(&format!(" {}", dimacs(x)));
        }
        text.push('\n');
    }
    text
}

fn write_dump(path: &str, facts: &[Lit], groups: Option<&Vec<Vec<Lit>>>) -> std::io::Result<()> {
    // the whole text first, the file in one piece after: a run that is refused memory on
    // the way leaves no half-written dump
    std::fs::write(path, dump_text(facts, groups))
}

fn result_line(res: &Res, seconds: f64, read_seconds: Option<f64>) -> String {
    let mut s = format!("c pairparity status={}", res.status);
    let mut add = |k: &str, v: Option<String>| {
        if let Some(v) = v {
            s.push_str(&format!(" {k}={v}"));
        }
    };
    add("where", (!res.place.is_empty()).then(|| res.place.to_string()));
    add("vars", res.vars.map(|v| v.to_string()));
    add("clauses", res.clauses.map(|v| v.to_string()));
    add("root_units", res.root_units.map(|v| v.to_string()));
    add("rounds", res.rounds.map(|v| v.to_string()));
    add("failed", res.failed.map(|v| v.to_string()));
    add("exclusions", res.exclusions.map(|v| v.to_string()));
    add("demands", res.demands.map(|v| v.to_string()));
    add("groups", res.groups.map(|v| v.to_string()));
    add("largest_group", res.largest_group.map(|v| v.to_string()));
    add("picked", res.picked.map(|v| v.to_string()));
    add("picked_sizes", res.picked_sizes.clone());
    add("seconds", Some(format!("{seconds:.1}")));
    add("work", res.work.map(|v| v.to_string()));
    add("read_seconds", read_seconds.map(|v| format!("{v:.1}")));
    add("peak_mb", Some(peak_mb().to_string()));
    s
}

/// Read the formula and run steps 1 to 4 on it.
fn run(path: &str, seconds: f64, start: Instant) -> Result<(Res, Option<f64>), String> {
    let mut res = Res::default();
    let mut clock = Clock::new(start, seconds);
    let f = match read_cnf(path, &mut clock) {
        Ok(f) => f,
        Err(NoFormula::Limit) => {
            res.limit("reading");
            return Ok((res, None));
        }
        Err(NoFormula::Bad(e)) => return Err(e),
    };
    res.vars = Some(f.nv);
    res.clauses = Some(f.n_clauses);
    let read_seconds = start.elapsed().as_secs_f64();
    let mut p = Prop::new(f, clock);
    analyse(&mut p, &mut res);
    res.work = Some(p.work);
    Ok((res, Some(read_seconds)))
}

fn main() {
    let start = Instant::now();
    let usage = "usage: pair-parity FILE [--seconds N] [--dump OUT]";
    let mut file: Option<String> = None;
    let mut seconds = 3600.0f64;
    let mut dump: Option<String> = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let (key, mut value) = match a.split_once('=') {
            Some((k, v)) if k.starts_with("--") => (k.to_string(), Some(v.to_string())),
            _ => (a.clone(), None),
        };
        let mut need = |name: &str| -> String {
            value.take().or_else(|| args.next()).unwrap_or_else(|| {
                eprintln!("{name} needs a value\n{usage}");
                std::process::exit(2);
            })
        };
        match key.as_str() {
            "--seconds" => {
                seconds = need("--seconds").parse().ok().filter(|s: &f64| s.is_finite() && *s >= 0.0).unwrap_or_else(|| {
                    eprintln!("--seconds needs a number that is not negative\n{usage}");
                    std::process::exit(2);
                })
            }
            "--dump" => dump = Some(need("--dump")),
            "-h" | "--help" => {
                println!("{usage}");
                return;
            }
            _ if key.starts_with("--") || file.is_some() => {
                eprintln!("unknown argument {a}\n{usage}");
                std::process::exit(2);
            }
            _ => file = Some(a),
        }
    }
    let Some(file) = file else {
        eprintln!("{usage}");
        std::process::exit(2);
    };
    // the dump must not land on the formula itself, under whatever name
    if let Some(path) = &dump {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(a), Ok(b)) = (std::fs::metadata(path), std::fs::metadata(&file)) {
            if a.dev() == b.dev() && a.ino() == b.ino() {
                eprintln!("pair-parity: --dump names the formula itself");
                std::process::exit(2);
            }
        }
    }
    let (res, read_seconds) = match run(&file, seconds, start) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("pair-parity: {e}");
            std::process::exit(2);
        }
    };
    // the dump first: a status line that says "refuted" then always has its dump
    if let (Some(path), Some(facts)) = (&dump, &res.facts) {
        if let Err(e) = write_dump(path, facts, res.picked_groups.as_ref()) {
            eprintln!("pair-parity: {path}: {e}");
            std::process::exit(2);
        }
    }
    println!("{}", result_line(&res, start.elapsed().as_secs_f64(), read_seconds));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A perfect matching on n points where every two may pair (the Python
    /// tool's toy): a variable for every two points, every point in exactly
    /// one pair.  `counter` writes "at most one" with helper variables.
    fn toy(counter: bool, n: usize) -> String {
        let mut var = HashMap::new();
        for i in 0..n {
            for j in i + 1..n {
                var.insert((i, j), var.len() as i64 + 1);
            }
        }
        let mut nv = var.len() as i64;
        let mut clauses: Vec<Vec<i64>> = Vec::new();
        for i in 0..n {
            let star: Vec<i64> = (0..n).filter(|&j| j != i).map(|j| var[&(i.min(j), i.max(j))]).collect();
            clauses.push(star.clone());
            if !counter {
                for a in 0..star.len() {
                    for b in a + 1..star.len() {
                        clauses.push(vec![-star[a], -star[b]]);
                    }
                }
            } else {
                let s: Vec<i64> = (0..star.len() as i64 - 1).map(|k| nv + 1 + k).collect();
                nv += star.len() as i64 - 1;
                for k in 0..star.len() - 1 {
                    clauses.push(vec![-star[k], s[k]]);
                    if k > 0 {
                        clauses.push(vec![-s[k - 1], s[k]]);
                        clauses.push(vec![-star[k], -s[k - 1]]);
                    }
                }
                clauses.push(vec![-star[star.len() - 1], -s[s.len() - 1]]);
            }
        }
        let mut text = format!("p cnf {nv} {}\n", clauses.len());
        for c in clauses {
            for l in c {
                text.push_str(&format!("{l} "));
            }
            text.push_str("0\n");
        }
        text
    }

    fn status_of(text: &str) -> Res {
        let mut clock = Clock::new(Instant::now(), 600.0);
        let f = parse_dimacs(text.as_bytes(), &mut clock).ok().unwrap();
        let mut res = Res::default();
        let mut p = Prop::new(f, clock);
        analyse(&mut p, &mut res);
        res
    }

    #[test]
    fn matching_toys() {
        for counter in [false, true] {
            for (n, want) in [(3, "root-conflict"), (4, "none"), (5, "refuted"), (6, "none"), (7, "refuted"), (9, "refuted")] {
                let res = status_of(&toy(counter, n));
                assert_eq!(res.status, want, "counter={counter} n={n}");
                if want == "refuted" {
                    // n points, each in one group of n - 1 pairs
                    assert_eq!(res.picked, Some(n));
                    assert_eq!(res.picked_sizes.as_deref(), Some(format!("{}-{}", n - 1, n - 1).as_str()));
                }
            }
        }
    }

    #[test]
    fn units_and_empty_clauses() {
        assert_eq!(status_of("p cnf 2 3\n1 0\n-1 2 0\n-2 0\n").status, "root-conflict");
        assert_eq!(status_of("p cnf 1 1\n0\n").status, "root-conflict");
        assert_eq!(status_of("p cnf 2 2\n1 -1 0\n1 2 2 0\n").status, "none");
        // a failed literal: 1 gives 2 and not 2
        let res = status_of("p cnf 3 3\n-1 2 0\n-1 -2 0\n1 3 0\n");
        assert_eq!(res.status, "none");
        assert_eq!(res.failed, Some(1));
    }

    #[test]
    fn untidy_clauses_are_read_as_the_python_tool_reads_them() {
        let read = |text: &str| {
            let mut clock = Clock::new(Instant::now(), 600.0);
            parse_dimacs(text.as_bytes(), &mut clock).ok().unwrap()
        };
        // a literal twice is kept once, at its first place; x and not x drops the clause;
        // a clause may run over lines; comment lines may stand between clauses
        let f = read("c one\np cnf 3 4\n1 2\n1 -3 0\nc two\n2 -2 3 0\n3 3 0\n-1 -2 0\n");
        assert_eq!((f.nv, f.n_clauses), (3, 4));
        assert_eq!(f.store, vec![3, lit_of(1), lit_of(2), lit_of(-3), 2, lit_of(-1), lit_of(-2)]);
        assert_eq!(f.units, vec![lit_of(3)]);
        assert!(!f.empty);
        // the same for a clause of more than eight literals, which is read another way
        let f = read("p cnf 12 3\n1 2 3 4 5 6 7 8 9 10 3 11 1 0\n1 2 3 4 5 6 7 8 9 10 11 -4 0\n0\n");
        assert_eq!(f.n_clauses, 3);
        let want: Vec<u32> = std::iter::once(11).chain((1..=11).map(lit_of)).collect();
        assert_eq!(f.store, want);
        assert!(f.empty);
        // a variable above the header's count is taken as it is
        assert_eq!(read("p cnf 2 1\n1 5 0\n").nv, 5);
        let mut clock = Clock::new(Instant::now(), 600.0);
        assert!(matches!(parse_dimacs("p cnf 2 1\n1 2\n".as_bytes(), &mut clock), Err(NoFormula::Bad(_))));
    }

    #[test]
    fn two_sorted_lists_as_one() {
        let mut out = Vec::new();
        assert_eq!(union_sorted(&[2, 5, 9], &[1, 5, 9, 12], Some(&mut out)), 5);
        assert_eq!(out, vec![1, 2, 5, 9, 12]);
        assert_eq!(union_sorted(&[], &[4], None), 1);
        assert_eq!(union_sorted(&[4, 6], &[], None), 2);
    }

    #[test]
    fn the_dump_is_what_the_proof_needs() {
        // five points: no failed literal, five groups of four pairs
        let res = status_of(&toy(false, 5));
        let text = dump_text(res.facts.as_ref().unwrap(), res.picked_groups.as_ref());
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[0], "facts");
        assert_eq!(lines.len(), 6);
        assert_eq!(lines[1], "group 1 2 3 4");
        assert!(lines[1..].iter().all(|l| l.starts_with("group ") && l.split(' ').count() == 5));
        // three points: failed literals alone, so facts and no group
        let res = status_of(&toy(false, 3));
        let text = dump_text(res.facts.as_ref().unwrap(), res.picked_groups.as_ref());
        assert!(text.starts_with("facts -") && text.lines().count() == 1, "{text}");
        // no contradiction: nothing to dump
        assert!(status_of(&toy(false, 4)).facts.is_none());
    }

    #[test]
    fn the_time_limit_ends_the_run() {
        let mut clock = Clock::new(Instant::now(), -1.0);
        let text = toy(false, 9);
        assert!(matches!(parse_dimacs(text.as_bytes(), &mut clock), Err(NoFormula::Limit)));
    }

    /// Step 4 as the Python tool writes it: a row is one number with a bit for every
    /// variable, and the groups that went into it are carried along as a second number.
    fn eliminate_plainly(groups: &[Vec<Lit>]) -> Option<Vec<usize>> {
        let mut pivots: HashMap<u32, (u64, bool, u128)> = HashMap::new();
        for (gi, g) in groups.iter().enumerate() {
            let mut row = g.iter().fold(0u64, |r, &x| r ^ 1 << (x >> 1));
            let mut odd = g.iter().filter(|&&x| x & 1 == 1).count() % 2 == 0;
            let mut comb = 1u128 << gi;
            while row != 0 {
                let top = 63 - row.leading_zeros();
                let Some(&(r2, o2, c2)) = pivots.get(&top) else {
                    pivots.insert(top, (row, odd, comb));
                    break;
                };
                row ^= r2;
                odd ^= o2;
                comb ^= c2;
            }
            if row == 0 && odd {
                return Some((0..groups.len()).filter(|&i| comb >> i & 1 == 1).collect());
            }
        }
        None
    }

    #[test]
    fn elimination_picks_the_groups_the_plain_way_picks() {
        // many small random systems: groups of two to five literals over a few variables
        let mut seed = 12345u64;
        let mut next = move |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let (mut with, mut without) = (0, 0);
        for round in 0..3000 {
            let nv = 4 + next(40) as usize;
            let count = 1 + next(100) as usize;
            let mut groups: Vec<Vec<Lit>> = Vec::new();
            for _ in 0..count {
                let mut g: Vec<Lit> = Vec::new();
                for _ in 0..2 + next(4) {
                    let v = 1 + next(nv as u64) as u32;
                    if !g.iter().any(|&x| x >> 1 == v) {
                        g.push(2 * v + next(2) as u32);
                    }
                }
                g.sort_unstable();
                groups.push(g);
            }
            let mut clock = Clock::new(Instant::now(), 600.0);
            let got = match eliminate(&groups, nv, &mut clock) {
                Odd::Picked(ids) => Some(ids),
                Odd::Nothing => None,
                Odd::Limit => panic!("a limit on a toy"),
            };
            assert_eq!(got, eliminate_plainly(&groups), "round {round}");
            if got.is_some() {
                with += 1;
            } else {
                without += 1;
            }
        }
        assert!(with > 300 && without > 300, "{with} with a contradiction, {without} without");
    }

    #[test]
    fn elimination_finds_an_odd_sum() {
        // three groups over the pairs of three points: every variable twice, three ones
        let g = vec![vec![lit_of(1), lit_of(2)], vec![lit_of(1), lit_of(3)], vec![lit_of(2), lit_of(3)]];
        let mut clock = Clock::new(Instant::now(), 600.0);
        assert!(matches!(eliminate(&g, 3, &mut clock), Odd::Picked(ids) if ids == vec![0, 1, 2]));
        // with one literal negated the count of ones is even: no contradiction
        let g = vec![vec![lit_of(1), lit_of(2)], vec![lit_of(1), lit_of(3)], vec![lit_of(2), lit_of(-3)]];
        assert!(matches!(eliminate(&g, 3, &mut clock), Odd::Nothing));
    }
}
