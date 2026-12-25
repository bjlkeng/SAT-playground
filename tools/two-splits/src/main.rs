//! two-splits2: one set of literals split two ways into at-most-one groups,
//! read off a formula that we know nothing about.  Round 2 of tools/two-splits:
//! the same principle, with a reading whose result depends only on the formula
//! (not on the numbering of variables, their signs, or the order of clauses and
//! literals) and whose work is bounded by a limit in counted units.
//!
//! The principle (double counting).  Let E be a set of literals, and let
//! A = {A_1..A_p} and B = {B_1..B_q} be two partitions of E into groups of
//! which at most one literal may be true (at-most-one groups): every literal
//! of E lies in exactly one A-group and in exactly one B-group.  In every
//! model the number of A-groups with a true member equals the number of
//! B-groups with a true member, because both equal the number of true
//! literals of E.  With an indicator a(G) <-> OR(G) for every group this is
//! the cardinality constraint "exactly q of a(A_1)..a(A_p), -a(B_1)..-a(B_q)".
//! Clause learning does not derive it cheaply (it is a pigeonhole argument).
//!
//! Seen as a graph: the groups are vertices, every literal of E an edge
//! between its A-group and its B-group, and the true literals of a model a
//! matching.  In the weighing formulas a literal is "ball l on the left pan
//! opposite ball r in weighing w", its A-group the left port of l (l on the
//! left opposite anyone), its B-group the right port of r.
//!
//! The method (defaults; the options below change them).
//!   0. Unit propagation at the root.  A long clause (three or more literals)
//!      with a true literal is dropped; one with at least m open literals (m is
//!      --min-len, 6) is read; the others only give implications (step 1).
//!      With no clause read the status is none at once.  This first pass over
//!      the clauses is counted apart (scan_work=), like loading, and not
//!      against the work limit.
//!   1. "x excludes y": not-y is reached from x in the binary implication graph
//!      at the root, made of the two-literal clauses and the long clauses with
//!      exactly two open literals.  x reaches not-y exactly when y reaches
//!      not-x, so the relation is symmetric.  Only the literals of the clauses
//!      that are read are searched from (probes=), and only exclusions between
//!      two of them are kept.  A search that reaches a literal and its
//!      negation names a failed literal; after the round the failed literals
//!      are set false at the root (--rounds, 1).  With no exclusion the status
//!      is none.
//!   2. Clauses read as cliques.  In a clause that is read, at most two
//!      literals (guards) may be left out so that the rest K is a clique of the
//!      exclusion graph (every two members exclude each other).  The clause
//!      then says: when the guards are false, exactly one of K.  Every smallest
//!      guard set is kept (a literal of every pair that does not exclude has to
//!      be a guard, so they are found without a choice).  A clause of l open
//!      literals can give a clique of s0 = max(2, l - 2) literals at the least,
//!      and each of them excludes the s0 - 1 others; a clause in which fewer
//!      than s0 literals exclude s0 - 1 literals or more gives none and is
//!      passed over (no_pair=; a test of list sizes, before any pair is looked
//!      up).  With no clique the status is none.
//!   3. A clique split by its readers.  A guard g of a clause with clique K
//!      gives a reader t = -g: under t, the clause holds one of K, and t's
//!      direct exclusions take a part P of K away (in the weighing formulas
//!      the reader "row ix names ball b as heavy" forbids b's port on the pan
//!      that goes up, and the clause "b is on the scale" is left with the
//!      other port).  t excludes x here when a two-literal clause (-t v -x)
//!      says so, or two of them through one literal z between, (-t v z) and
//!      (-z v -x).  So K splits into P and K \ P.  The split given by most
//!      readers is taken, then the more even one; every split that is as good
//!      is taken (tied_splits=).  A clique that no guard splits is split in two
//!      parts when each part is its meet with another clique (trace_split=);
//!      else by the literals outside that exclude, by a two-literal clause, at
//!      least two of its members and leave at least two, given by two readers
//!      or more, when neither they nor their negations lie in a clique that
//!      meets K and the part is not just K's intersection with another clique.
//!      A clique that nothing splits stays whole.
//!   4. Candidates are the parts and the whole cliques.  A candidate that is
//!      the union of two other candidates is dropped (in the weighing formulas
//!      the "cross" of a ball, its two ports together), and so is a candidate
//!      that is a clique of step 2 or another candidate and one literal more
//!      (plus_one=; Z3's definitions "not X, or one of these").
//!   5. Selection: candidates by size (largest first), then by how many
//!      readers gave them, then by a key from a few rounds of colour refinement
//!      (as in the Weisfeiler-Leman test) over the clauses that are read.
//!      Candidates that none of the three tells apart form a class (classes=,
//!      tied=), and a class is taken as a whole: every candidate of it that
//!      can be taken beside the groups taken so far and conflicts with no other
//!      candidate of the class is taken, the conflicting ones are all left out
//!      (left_out=).  A candidate can be taken when no literal of it is in two
//!      taken groups already and it shares at most one literal with every taken
//!      group.  Then, for every literal that is in exactly one taken group, the
//!      literal with its exclusion neighbours that are themselves in exactly one
//!      other taken group is tried as one more group, when it is a clique (a
//!      pure matrix: rows from clauses, columns only cliques), in classes too.
//!   6. E is the literals in exactly two taken groups; each group is cut down
//!      to E.  A group left with one literal is peeled off, and its literal
//!      taken out of E and of its other group, until no such group is left
//!      (peeled=).  Groups that share a literal of E are joined; every
//!      connected part whose groups can be coloured with two colours so that
//!      the two groups of every literal differ is a component, its colours A
//!      and B.  A component with an odd cycle is counted and not used.
//!   7. Every group is checked again to be a clique, and its indicator is
//!      tested at the root: when setting all its members false makes
//!      propagation fail, a(G) is true in every model ("fixed").  A component
//!      whose fixed indicators already break the identity refutes the formula
//!      ("contradictions").
//!
//! Nothing in steps 0 to 7 chooses by the number of a literal: every set the
//! method forms (the literals reached in a search, generation by generation;
//! the guard sets; the splits; the classes of the selection) is defined by the
//! formula alone, so a renamed copy (variables renumbered, signs exchanged,
//! clauses and literals in another order) gives the same groups, renamed.
//!
//! The work limit.  Work is counted in units that do not depend on the
//! numbering or the order (sizes of sets the method defines, numbers of
//! occurrences; Prop::charge), so a renamed copy reaches the limit at the same
//! point or not at all.  The limit is --budget (100,000,000) plus --per-slot
//! (70) units for every literal of the clauses that are read, at most
//! --max-budget (800,000,000); --budget 0 removes it.  A reading over the limit
//! ends with status limit (where= says in which step).  The time a unit takes
//! is not fixed: about 6 ns in the weighing formulas, up to about 60 ns where
//! the searches of step 1 jump through a large implication graph.  --seconds
//! (3600) is a clock on top, for safety; a reading it ends is not reproducible.
//!
//!   two-splits2 FILE [--seconds N] [--write OUT.cnf] [--dump OUT.txt]
//!       [--relation big|up|direct] [--min-len N] [--rounds N] [--budget UNITS]
//!       [--per-slot UNITS] [--max-budget UNITS] [--cap UNITS] [--depth N]
//!       [--colours N]
//!
//! --relation up uses unit propagation from x in place of the graph (layered,
//! one generation at a time, so the sets are again independent of the order);
//! direct uses only the two-literal clauses.  --cap and --depth stop each
//! search of step 1 after the generation that passes that many units or steps
//! (0: no stop; measured: the weighing formulas need searches deeper than four
//! steps).  --rounds 0 repeats the failed literals until none is found.
//!
//! One line on standard output: "c twosplits status=... key=value ...".
//! A component is used when p >= 2, q >= 2 and its groups take two colours.
//! It is wide when its groups hold on average at least three literals
//! (2 E >= 3 (p + q)); otherwise it is narrow: with one or two literals a
//! group the groups form a path or a cycle, and the identity is a chain of
//! two-literal implications.
//!   found          a wide component with a free indicator
//!   fixed          wide components, every indicator fixed at the root (the
//!                  identity then says nothing that is not known at the root,
//!                  or it refutes the formula: wide_contradictions=)
//!   narrow         used components, none of them wide
//!   none           no used component
//!   root-conflict  unit propagation or failed literals refute the formula
//!   limit          the work limit, the clock or a cap ran out; where= says
//!                  which (reading, probing, exclusions: more than 300 million
//!                  "not both" entries, cliques, splits, selection, components,
//!                  fixed, memory)
//! wide=, wide_free=, wide_groups=, wide_literals=, wide_fixed= and
//! wide_contradictions= count the wide components (only their indicators are
//! tested at the root); components=, groups= and literals= count every used
//! component.  Components with p = 1 or q = 1 are counted apart (small=,
//! small_literals=): the identity then follows from the one group's own
//! at-most-one; odd= counts the ones with an odd cycle.  work= is the counted
//! work after loading and the first pass, budget= the limit it had, scan_work=
//! the first pass, load_work= loading; load_seconds=, scan_seconds= and
//! probe_seconds= the clock at the end of loading, of the first pass and of
//! step 1.
//! comp= lists up to 24 used components, wide ones first, then by size, as
//!   PxQ:E:a=MIN-MAX:b=MIN-MAX:fix=FA+FB:wide|narrow
//! (P A-groups, Q B-groups, E literals, the A- and B-group sizes, the fixed
//! indicators on each side).
//!
//! --write OUT.cnf writes the formula as it is in FILE (its clauses copied
//! line by line) and, for every wide component with a free indicator (at
//! most 4,096 groups), a new variable a(G) for every group with
//! the clauses (-a v members...) and (a v -m) for every member, and a
//! totalizer with both directions for "exactly q of a(A_1)..a(A_p),
//! -a(B_1)..-a(B_q)".  Every clause added is implied by the formula and the
//! definitions of the new variables: a model of OUT is a model of FILE on
//! FILE's variables, and OUT has a model when FILE has one.
//! --dump OUT.txt lists the components and their groups as DIMACS literals
//! ("A free 3 7 9": an A-group whose indicator is not fixed), and a last line
//! "root N ..." with the N literals true at the root after the failed literals.
//! Both are written for status none too (no component, the root literals), also
//! when the reading ended early because nothing could be found; not for a limit
//! or a root conflict.
//!
//! FILE is DIMACS, plain or .xz.  The 2026 suite is never read.

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

#[cfg(test)]
thread_local! {
    /// Clauses the size test of step 2 passed over, in this thread (tests only).
    static SKIPPED_IN_TESTS: std::cell::Cell<u64> = std::cell::Cell::new(0);
}

type Lit = u32; // 2 * variable + (1 when negative)

/// The work limit after reading, in counted units (see `Prop::charge`), unless
/// --budget says otherwise.
const DEFAULT_BUDGET: u64 = 100_000_000;
/// The units the work limit grows by for every literal of the clauses that are read,
/// unless --per-slot says otherwise, and the most it may grow to (--max-budget).
const DEFAULT_PER_SLOT: u64 = 70;
const DEFAULT_MAX_BUDGET: u64 = 800_000_000;
/// The work limit of one probe, in counted units, unless --cap says otherwise.
const DEFAULT_CAP: u64 = 0;
/// Rounds of colour refinement for the keys that order candidates.
const DEFAULT_COLOUR_ROUNDS: usize = 3;
/// The most "not both" entries that are kept (4 bytes each).
const MAX_EXCLUSION_ENTRIES: usize = 300_000_000;
/// How much counted work passes between two looks at the clock.
const CLOCK_STEP: u64 = 1 << 20;
/// A clause with more open literals than this is not read as a clique.
const MAX_CLAUSE_READ: usize = 20_000;
/// The most groups of one component that --write gives a totalizer.
const MAX_TOTALIZER_INPUTS: usize = 4096;
/// The most components listed in comp=.
const MAX_LISTED: usize = 24;
/// The most two-literal-clause entries looked at for one reader's exclusions
/// through one literal between; a reader over it is not used.
const MAX_TWO_STEP: u64 = 200_000;
/// The most entries looked at for the readers outside one clique; a clique over
/// it stays whole.
const MAX_FALLBACK_STEPS: u64 = 4_000_000;

const BIN: u32 = 1 << 31;
const ASSUMED: u32 = u32::MAX;
const AT_ROOT: u32 = u32::MAX - 1;
const NONE: u32 = u32::MAX;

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
/// for memory.  A --write or --dump file that was being written is left
/// unfinished: the status line says limit, so it is not to be used.
#[cold]
fn out_of_memory() -> ! {
    use std::os::fd::FromRawFd;
    let mut out = unsafe { File::from_raw_fd(1) };
    let _ = out.write_all(b"c twosplits status=limit where=memory\n");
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

// ------------------------------------------------------------------ reading

struct Formula {
    nv: usize,
    n_clauses: usize,
    store: Vec<u32>,
    units: Vec<Lit>,
    empty: bool,
}

enum NoFormula {
    Limit,
    Bad(String),
}

fn held_out(path: &str) -> Result<(), String> {
    let real = std::fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
    if real.components().any(|c| c.as_os_str() == "sat-comp-2026") {
        return Err("the 2026 suite is held out and is never read".into());
    }
    Ok(())
}

/// The file's text, unpacked when it ends in .xz, and the xz process to wait for.
fn open_text(path: &str) -> Result<(Box<dyn Read>, Option<std::process::Child>), String> {
    held_out(path)?;
    if path.ends_with(".xz") {
        let mut c = Command::new("xz")
            .arg("-dc")
            .arg(path)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("xz: {e}"))?;
        let out = c.stdout.take().unwrap();
        Ok((Box::new(out), Some(c)))
    } else {
        Ok((Box::new(File::open(path).map_err(|e| format!("{path}: {e}"))?), None))
    }
}

fn read_cnf(path: &str, clock: &mut Clock) -> Result<Formula, NoFormula> {
    let (reader, child) = open_text(path).map_err(NoFormula::Bad)?;
    let parsed = parse_dimacs(BufReader::with_capacity(1 << 20, reader), clock);
    if let Some(mut c) = child {
        if parsed.is_err() {
            let _ = c.kill();
        }
        let st = c.wait().map_err(|e| NoFormula::Bad(format!("xz: {e}")))?;
        if parsed.is_ok() && !st.success() {
            return Err(NoFormula::Bad(format!("{path}: xz failed ({st})")));
        }
    }
    parsed
}

fn parse_dimacs<R: BufRead>(mut rd: R, clock: &mut Clock) -> Result<Formula, NoFormula> {
    let bad = |s: &str| NoFormula::Bad(s.to_string());
    let mut f = Formula { nv: 0, n_clauses: 0, store: Vec::new(), units: Vec::new(), empty: false };
    let mut cur: Vec<Lit> = Vec::new();
    let mut seen: Vec<u32> = Vec::new();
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
/// once; a clause with x and not x is dropped.
fn add_clause(f: &mut Formula, cur: &mut Vec<Lit>, seen: &mut Vec<u32>, stamp: &mut u32) -> Result<(), NoFormula> {
    f.n_clauses += 1;
    let mut both_signs = false;
    let mut kept = 0;
    if cur.len() <= 8 {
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
                    return Err(NoFormula::Limit);
                }
                f.store.push(n as u32);
                f.store.extend_from_slice(cur);
            }
        }
    }
    cur.clear();
    Ok(())
}

// ------------------------------------------------------------------ propagation

#[derive(Clone, Copy)]
enum Hit {
    Quiet,
    Long,
    Pair,
    Time,
}

/// Unit propagation with two watched literals and a trail (tools/pair-parity's).
struct Prop {
    nv: usize,
    val: Vec<i8>,
    /// by literal: the long clauses (places in the store) it watches
    watch: Vec<Vec<u32>>,
    /// by literal x: the other literal o of every two-literal clause (x or o); setting x
    /// false sets o true.  One list for all literals (bstart[x]..bstart[x + 1] in blist):
    /// a search in the binary implication graph then reads every list from one array
    bstart: Vec<u32>,
    blist: Vec<Lit>,
    store: Vec<u32>,
    trail: Vec<Lit>,
    reason: Vec<u32>,
    pos: Vec<u32>,
    qhead: usize,
    ok: bool,
    loaded: bool,
    root: usize,
    /// watch entries looked at (the real work of propagation, for the record)
    visits: u64,
    clock: Clock,
    /// by literal: the clauses of two or more literals that hold it
    occ: Vec<u32>,
    /// by literal: set in the generation being collected (probe_layered)
    pend: Vec<bool>,
    next: Vec<Lit>,
    /// counted work after loading, the work limit, and whether it was passed
    work: u64,
    budget: u64,
    over: bool,
    /// the clauses of three literals or more, by their place in the store, and the sum of
    /// their sizes (one more each for the length)
    long: Vec<u32>,
    long_size: u64,
    /// the compact copy of the long clauses (a length, then the literals), once
    /// drop_satisfied has run; `long` then points into it
    olong: Vec<Lit>,
    compact: bool,
    /// after classify: the long clauses with two or more open literals and fewer than are
    /// read, by their place in the store (they only give the implications of
    /// reduced_pairs), and the sum of their stored sizes (one more each for the length)
    short: Vec<u32>,
    short_size: u64,
    /// the counted work of loading (the watches and the propagation at the root), which
    /// a solver has done already; not counted against the limit
    load: u64,
    /// the counted work of the first look at the long clauses after the root (classify and
    /// the first reduced_pairs): one pass over the clauses, not counted against the limit
    scan: u64,
}

impl Prop {
    fn new(f: Formula, mut clock: Clock, budget: u64) -> Prop {
        let n = 2 * f.nv + 2;
        let mut count = vec![0u32; n];
        let mut bcount = vec![0u32; n];
        let mut occ = vec![0u32; n];
        let mut i = 0;
        while i < f.store.len() && !clock.tick(4) {
            let len = f.store[i] as usize;
            if len == 2 {
                bcount[f.store[i + 1] as usize] += 1;
                bcount[f.store[i + 2] as usize] += 1;
            } else {
                count[f.store[i + 1] as usize] += 1;
                count[f.store[i + 2] as usize] += 1;
            }
            for &x in &f.store[i + 1..i + 1 + len] {
                occ[x as usize] += 1;
            }
            i += len + 1;
        }
        let mut watch: Vec<Vec<u32>> =
            if clock.out { Vec::new() } else { count.iter().map(|&c| Vec::with_capacity(c as usize)).collect() };
        let mut bstart: Vec<u32> = Vec::new();
        let mut blist: Vec<Lit> = Vec::new();
        if !clock.out {
            bstart = vec![0u32; n + 1];
            for x in 0..n {
                bstart[x + 1] = bstart[x] + bcount[x];
            }
            blist = vec![0; bstart[n] as usize];
        }
        let mut bfill: Vec<u32> = if clock.out { Vec::new() } else { bstart[..n].to_vec() };
        drop(count);
        drop(bcount);
        let mut i = 0;
        let mut long: Vec<u32> = Vec::new();
        let mut long_size = 0u64;
        while i < f.store.len() && !clock.tick(4) {
            let len = f.store[i] as usize;
            let (a, b) = (f.store[i + 1], f.store[i + 2]);
            if len == 2 {
                blist[bfill[a as usize] as usize] = b;
                bfill[a as usize] += 1;
                blist[bfill[b as usize] as usize] = a;
                bfill[b as usize] += 1;
            } else {
                watch[a as usize].push(i as u32);
                watch[b as usize].push(i as u32);
                long.push(i as u32);
                long_size += len as u64 + 1;
            }
            i += len + 1;
        }
        drop(bfill);
        let loaded = !clock.out;
        let mut p = Prop {
            nv: f.nv,
            val: vec![0; n],
            watch,
            bstart,
            blist,
            store: f.store,
            trail: Vec::new(),
            reason: vec![AT_ROOT; f.nv + 1],
            pos: vec![0; f.nv + 1],
            qhead: 0,
            ok: !f.empty,
            loaded,
            root: 0,
            visits: 0,
            clock,
            occ,
            pend: vec![false; n],
            next: Vec::new(),
            work: 0,
            budget,
            over: false,
            long,
            long_size,
            olong: Vec::new(),
            compact: false,
            short: Vec::new(),
            short_size: 0,
            load: 0,
            scan: 0,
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
        // loading: the store, and the root's propagation (every literal set, and the clauses
        // its negation is in)
        let cost: u64 = p.trail.iter().map(|&x| 1 + p.occ[(x ^ 1) as usize] as u64).sum();
        p.load = cost + p.store.len() as u64;
        p
    }

    /// The open literals of the clause at `at` into `out`; false when one of its literals
    /// is true.
    #[inline]
    fn open_of(&self, at: usize, out: &mut Vec<Lit>) -> bool {
        if self.compact {
            out.clear();
            let len = self.olong[at] as usize;
            for &x in &self.olong[at + 1..at + 1 + len] {
                match self.val[x as usize] {
                    1 => return false,
                    0 => out.push(x),
                    _ => {}
                }
            }
            return true;
        }
        self.open_of_inner(at, out)
    }

    /// The stored length of long clause `at` (an entry of `long`): in the compact copy
    /// its open literals when the copy was made.
    #[inline]
    fn len_of(&self, at: usize) -> usize {
        if self.compact { self.olong[at] as usize } else { self.store[at] as usize }
    }

    /// Drop from the list of long clauses every clause with a literal true at the root:
    /// the later scans see only the clauses that can still matter.  Charged one scan of
    /// the list as it was.  The clauses stay in the store and their watches stay.
    fn drop_satisfied(&mut self) -> bool {
        let before = self.long_size + self.long.len() as u64 + self.short_size + self.short.len() as u64;
        let mut keep: Vec<u32> = Vec::with_capacity(self.long.len());
        let mut olong: Vec<Lit> = Vec::new();
        let mut open: Vec<Lit> = Vec::new();
        for i in 0..self.long.len() {
            let at = self.long[i] as usize;
            if !self.open_of(at, &mut open) || open.len() < 2 {
                continue; // satisfied at the root (one open literal and none true cannot be at a fixpoint)
            }
            keep.push(olong.len() as u32);
            olong.push(open.len() as u32);
            olong.extend_from_slice(&open);
        }
        let mut short: Vec<u32> = Vec::with_capacity(self.short.len());
        let mut short_size = 0u64;
        for i in 0..self.short.len() {
            let at = self.short[i] as usize;
            if !self.open_of_inner(at, &mut open) || open.len() < 2 {
                continue;
            }
            short.push(at as u32);
            short_size += self.store[at] as u64 + 1;
        }
        self.long_size = olong.len() as u64;
        self.long = keep;
        self.olong = olong;
        self.compact = true;
        self.short = short;
        self.short_size = short_size;
        self.charge(before)
    }

    /// The first look at the long clauses after the root's propagation.  A clause with a
    /// true literal is dropped; one with at least m open literals is a clause that is read
    /// (kept in `long`, copied with its open literals); one with two or more open literals
    /// and fewer than m is kept in `short` by its place in the store (it can only give an
    /// implication of reduced_pairs).  With no literal set at the root no clause is
    /// satisfied and no literal false: the clauses are told apart by their length alone,
    /// charged one unit a clause, and nothing is copied.
    fn classify(&mut self, m: usize) -> bool {
        if self.trail.is_empty() {
            let before = self.long.len() as u64;
            let mut long: Vec<u32> = Vec::new();
            let mut short: Vec<u32> = Vec::new();
            let (mut ls, mut ss) = (0u64, 0u64);
            for &at in &self.long {
                let len = self.store[at as usize] as u64;
                if len as usize >= m {
                    long.push(at);
                    ls += len + 1;
                } else {
                    short.push(at);
                    ss += len + 1;
                }
            }
            self.long = long;
            self.long_size = ls;
            self.short = short;
            self.short_size = ss;
            self.scan += before;
            return false;
        }
        let before = self.long_size + self.long.len() as u64;
        let mut keep: Vec<u32> = Vec::new();
        let mut olong: Vec<Lit> = Vec::new();
        let mut short: Vec<u32> = Vec::new();
        let mut short_size = 0u64;
        let mut open: Vec<Lit> = Vec::new();
        for i in 0..self.long.len() {
            let at = self.long[i] as usize;
            if !self.open_of_inner(at, &mut open) || open.len() < 2 {
                continue;
            }
            if open.len() >= m {
                keep.push(olong.len() as u32);
                olong.push(open.len() as u32);
                olong.extend_from_slice(&open);
            } else {
                short.push(at as u32);
                short_size += self.store[at] as u64 + 1;
            }
        }
        self.long_size = olong.len() as u64;
        self.long = keep;
        self.olong = olong;
        self.compact = true;
        self.short = short;
        self.short_size = short_size;
        self.scan += before;
        false
    }

    #[inline]
    fn open_of_inner(&self, at: usize, out: &mut Vec<Lit>) -> bool {
        out.clear();
        let len = self.store[at] as usize;
        for &x in &self.store[at + 1..at + 1 + len] {
            match self.val[x as usize] {
                1 => return false,
                0 => out.push(x),
                _ => {}
            }
        }
        true
    }

    /// Every open literal o with u -> o by a clause of two open literals (not u or o): the
    /// two-literal clauses of the formula, read off the watches, and the longer clauses
    /// with exactly two open literals at the root (`extra`, see reduced_pairs).  A clause
    /// written twice gives o twice.
    #[inline]
    fn adj(&self, extra: &Csr, u: Lit, mut f: impl FnMut(Lit)) {
        for &o in self.bin(u ^ 1) {
            if self.val[o as usize] == 0 {
                f(o);
            }
        }
        for &o in extra.of(u) {
            if self.val[o as usize] == 0 {
                f(o);
            }
        }
    }

    /// The counted cost of looking at u's implications: 1 + the two-literal clauses its
    /// negation is in + its implications from longer clauses (what Prop::adj looks at).
    #[inline]
    fn adj_cost(&self, extra: &Csr, u: Lit) -> u64 {
        1 + self.bin(u ^ 1).len() as u64 + extra.of(u).len() as u64
    }

    /// The other literals of the two-literal clauses that hold x.
    #[inline]
    fn bin(&self, x: Lit) -> &[Lit] {
        &self.blist[self.bstart[x as usize] as usize..self.bstart[x as usize + 1] as usize]
    }

    /// Count work in units that do not depend on the numbering of variables or on the
    /// order of clauses and literals (sizes of sets the method defines, numbers of
    /// occurrences).  True once the total is over the limit; the limit is passed or not
    /// passed in every renamed copy alike, because the sum of the counts is the same.
    #[inline]
    fn charge(&mut self, n: u64) -> bool {
        self.work = self.work.saturating_add(n);
        if self.budget > 0 && self.work > self.budget {
            self.over = true;
        }
        self.over
    }

    /// Unit propagation from x at the root, one generation at a time: generation g + 1
    /// is the set of literals that clauses make unit once generations 0 to g are set, and
    /// its literals are set only when it is complete.  So every generation, and the
    /// generation at which a conflict appears, are sets that do not depend on the order
    /// of clauses or literals.  The probe costs 1 + occ(not l) for every literal l it
    /// sets, and stops after the first generation that takes the cost over `cap` (0: no
    /// cap).  Returns (conflict, cost, base): the literals set are trail[base..], x first,
    /// until back(base).
    fn probe_layered(&mut self, x: Lit, cap: u64) -> (bool, u64, usize) {
        let base = self.trail.len();
        self.set(x, ASSUMED);
        let mut cost = 1 + self.occ[(x ^ 1) as usize] as u64;
        let mut from = base;
        let mut next = std::mem::take(&mut self.next);
        next.clear();
        let mut conflict = false;
        loop {
            if cap > 0 && cost > cap {
                break;
            }
            let to = self.trail.len();
            next.clear();
            'gen: for i in from..to {
                let fl = self.trail[i] ^ 1;
                // two-literal clauses (fl or o): o follows
                let (bs, be) = (self.bstart[fl as usize] as usize, self.bstart[fl as usize + 1] as usize);
                self.visits += (be - bs) as u64;
                for k in bs..be {
                    let o = self.blist[k];
                    match self.val[o as usize] {
                        1 => continue,
                        -1 => {
                            conflict = true;
                            break;
                        }
                        _ => {}
                    }
                    if !self.pend[o as usize] {
                        if self.pend[(o ^ 1) as usize] {
                            conflict = true;
                            break;
                        }
                        self.pend[o as usize] = true;
                        next.push(o);
                    }
                }
                if conflict {
                    break 'gen;
                }
                let mut ws = std::mem::take(&mut self.watch[fl as usize]);
                let n = ws.len();
                self.visits += n as u64;
                let (mut a, mut b) = (0, 0);
                while a < n {
                    let e = ws[a];
                    a += 1;
                    let o;
                    {
                        let at = e as usize;
                        let len = self.store[at] as usize;
                        let c = &mut self.store[at + 1..at + 1 + len];
                        if c[0] == fl {
                            c.swap(0, 1);
                        }
                        let w = c[0];
                        if self.val[w as usize] == 1 {
                            ws[b] = e;
                            b += 1;
                            continue;
                        }
                        let mut moved = false;
                        for k in 2..len {
                            if self.val[c[k] as usize] != -1 {
                                c.swap(1, k);
                                let nw = c[1];
                                self.watch[nw as usize].push(e);
                                moved = true;
                                break;
                            }
                        }
                        if moved {
                            continue;
                        }
                        ws[b] = e;
                        b += 1;
                        o = w;
                    }
                    if self.val[o as usize] == -1 {
                        conflict = true; // every literal of the clause is false
                        break;
                    }
                    if !self.pend[o as usize] {
                        if self.pend[(o ^ 1) as usize] {
                            conflict = true; // o and not o in the same generation
                            break;
                        }
                        self.pend[o as usize] = true;
                        next.push(o);
                    }
                }
                while a < n {
                    ws[b] = ws[a];
                    b += 1;
                    a += 1;
                }
                ws.truncate(b);
                self.watch[fl as usize] = ws;
                if conflict {
                    break 'gen;
                }
            }
            if conflict || next.is_empty() {
                break;
            }
            for k in 0..next.len() {
                let o = next[k];
                self.pend[o as usize] = false;
                self.set(o, BIN);
                cost += 1 + self.occ[(o ^ 1) as usize] as u64;
            }
            next.clear();
            from = to;
        }
        for &o in &next {
            self.pend[o as usize] = false;
        }
        next.clear();
        self.next = next;
        (conflict, cost, base)
    }

    #[inline(always)]
    fn set(&mut self, x: Lit, why: u32) {
        self.val[x as usize] = 1;
        self.val[(x ^ 1) as usize] = -1;
        self.pos[(x >> 1) as usize] = self.trail.len() as u32;
        self.reason[(x >> 1) as usize] = why;
        self.trail.push(x);
    }

    fn propagate(&mut self) -> Hit {
        while self.qhead < self.trail.len() {
            let fl = self.trail[self.qhead] ^ 1;
            let (bs, be) = (self.bstart[fl as usize] as usize, self.bstart[fl as usize + 1] as usize);
            let nb = be - bs;
            if self.clock.tick(nb as u64 + self.watch[fl as usize].len() as u64 + 1) {
                return Hit::Time;
            }
            self.qhead += 1;
            self.visits += nb as u64;
            for k in bs..be {
                let o = self.blist[k];
                match self.val[o as usize] {
                    1 => {}
                    0 => self.set(o, BIN | fl),
                    _ => return Hit::Pair,
                }
            }
            let mut ws = std::mem::take(&mut self.watch[fl as usize]);
            let n = ws.len();
            self.visits += n as u64;
            let mut scanned = 0u64;
            let (mut i, mut j) = (0, 0);
            let mut hit = Hit::Quiet;
            while i < n {
                let e = ws[i];
                i += 1;
                let at = e as usize;
                let len = self.store[at] as usize;
                let c = &mut self.store[at + 1..at + 1 + len];
                if c[0] == fl {
                    c.swap(0, 1);
                }
                let o = c[0];
                if self.val[o as usize] == 1 {
                    ws[j] = e;
                    j += 1;
                    continue;
                }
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
                    hit = Hit::Long;
                    break;
                }
                self.set(o, e);
            }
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

    fn back(&mut self, size: usize) {
        while self.trail.len() > size {
            let x = self.trail.pop().unwrap();
            self.val[x as usize] = 0;
            self.val[(x ^ 1) as usize] = 0;
        }
        self.qhead = size;
    }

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

    /// Does setting every literal of `g` false make propagation fail (or set
    /// one of them true)?  Then OR(g) holds in every model.  None: the time ran out.
    fn all_false_fails(&mut self, g: &[Lit]) -> Option<bool> {
        let base = self.trail.len();
        let mut fails = false;
        for &x in g {
            match self.val[x as usize] {
                1 => {
                    fails = true;
                    break;
                }
                -1 => continue,
                _ => {}
            }
            self.set(x ^ 1, ASSUMED);
            match self.propagate() {
                Hit::Quiet => {}
                Hit::Time => {
                    self.back(base);
                    return None;
                }
                _ => {
                    fails = true;
                    break;
                }
            }
        }
        self.back(base);
        Some(fails)
    }
}

// ------------------------------------------------------------------ tables

/// Lists by literal, one after the other (compressed rows); every list sorted.
struct Csr {
    start: Vec<u32>,
    list: Vec<u32>,
}

impl Csr {
    #[inline]
    fn of(&self, x: Lit) -> &[u32] {
        &self.list[self.start[x as usize] as usize..self.start[x as usize + 1] as usize]
    }

    /// Is y in x's list?  The lists are symmetric, so the shorter one is searched.
    #[inline]
    fn has(&self, x: Lit, y: Lit) -> bool {
        let (a, b) = (self.of(x), self.of(y));
        if a.len() <= b.len() {
            a.binary_search(&y).is_ok()
        } else {
            b.binary_search(&x).is_ok()
        }
    }
}

/// A hash of one literal (splitmix64), summed over a set.
#[inline]
fn mix(x: u32) -> u64 {
    let mut z = (x as u64).wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn hash_lits(s: &[u32]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ (s.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    for &x in s {
        h = (h ^ x as u64).wrapping_mul(0x0000_0100_0000_01b3);
        h ^= h >> 29;
    }
    h
}

#[derive(Default)]
struct Pass(u64);

impl std::hash::Hasher for Pass {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 << 8 | b as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}

type Map = HashMap<u64, u32, std::hash::BuildHasherDefault<Pass>>;

/// Sorted literal sets, each kept once, numbered in the order they came.
struct Sets {
    arena: Vec<u32>,
    start: Vec<u64>,
    map: Map,
    next: Vec<u32>,
}

impl Sets {
    fn new() -> Sets {
        Sets { arena: Vec::new(), start: vec![0], map: Map::default(), next: Vec::new() }
    }
    fn len(&self) -> usize {
        self.start.len() - 1
    }
    fn get(&self, id: u32) -> &[u32] {
        &self.arena[self.start[id as usize] as usize..self.start[id as usize + 1] as usize]
    }
    fn find(&self, s: &[u32]) -> Option<u32> {
        let mut id = *self.map.get(&hash_lits(s))?;
        loop {
            if self.get(id) == s {
                return Some(id);
            }
            id = self.next[id as usize];
            if id == NONE {
                return None;
            }
        }
    }
    fn intern(&mut self, s: &[u32]) -> (u32, bool) {
        if let Some(id) = self.find(s) {
            return (id, false);
        }
        let id = self.len() as u32;
        self.arena.extend_from_slice(s);
        self.start.push(self.arena.len() as u64);
        let prev = self.map.insert(hash_lits(s), id).unwrap_or(NONE);
        self.next.push(prev);
        (id, true)
    }
}

/// A mark by literal that is cleared by moving to the next stamp.
struct Marks {
    at: Vec<u32>,
    stamp: u32,
}

impl Marks {
    fn new(n: usize) -> Marks {
        Marks { at: vec![0; n], stamp: 0 }
    }
    fn next(&mut self) {
        if self.stamp == u32::MAX {
            self.at.iter_mut().for_each(|s| *s = 0);
            self.stamp = 0;
        }
        self.stamp += 1;
    }
    #[inline]
    fn set(&mut self, x: u32) {
        self.at[x as usize] = self.stamp;
    }
    #[inline]
    fn on(&self, x: u32) -> bool {
        self.at[x as usize] == self.stamp
    }
}

// ------------------------------------------------------------------ results

#[derive(Default)]
struct Res {
    status: &'static str,
    place: &'static str,
    vars: Option<usize>,
    clauses: Option<usize>,
    root_units: Option<usize>,
    rounds: Option<usize>,
    failed: Option<usize>,
    exclusions: Option<u64>,
    direct: Option<u64>,
    read_clauses: Option<u64>,
    long_skipped: Option<u64>,
    cliques: Option<usize>,
    guard_split: Option<usize>,
    other_split: Option<usize>,
    trace_split: Option<usize>,
    unsplit: Option<usize>,
    candidates: Option<usize>,
    unions: Option<usize>,
    plus_one: Option<usize>,
    selected: Option<usize>,
    columns: Option<usize>,
    e_literals: Option<usize>,
    groups: Option<usize>,
    components: Option<usize>,
    small: Option<usize>,
    odd: Option<usize>,
    peeled: Option<usize>,
    wide: Option<usize>,
    wide_free: Option<usize>,
    wide_groups: Option<usize>,
    wide_literals: Option<usize>,
    wide_fixed: Option<usize>,
    wide_contradictions: Option<usize>,
    small_literals: Option<usize>,
    odd_literals: Option<usize>,
    largest: Option<String>,
    comp: Option<String>,
    read_work: Option<u64>,
    load_work: Option<u64>,
    long_clauses: Option<usize>,
    long_slots: Option<u64>,
    read_slots: Option<u64>,
    probe_seconds: Option<f64>,
    load_seconds: Option<f64>,
    probe_work: Option<u64>,
    group_work: Option<u64>,
    written_components: Option<usize>,
    written_vars: Option<usize>,
    written_clauses: Option<usize>,
    write_skipped: Option<usize>,
    relation: Option<&'static str>,
    probes: Option<u64>,
    tied_splits: Option<usize>,
    classes: Option<usize>,
    tied: Option<usize>,
    left_out: Option<usize>,
    work: Option<u64>,
    budget: Option<u64>,
    visits: Option<u64>,
    gate: Option<String>,
    depth: Option<usize>,
    min_len: Option<usize>,
    no_pair: Option<u64>,
    max_probe: Option<u64>,
    capped: Option<u64>,
    scan_work: Option<u64>,
    scan_seconds: Option<f64>,
}

impl Res {
    fn limit(&mut self, place: &'static str) {
        self.status = "limit";
        self.place = place;
    }

    /// The counts of a reading that ended early with nothing found: zero where unset.
    fn zero_counts(&mut self) {
        for v in [
            &mut self.wide,
            &mut self.wide_free,
            &mut self.wide_groups,
            &mut self.wide_literals,
            &mut self.wide_fixed,
            &mut self.wide_contradictions,
            &mut self.components,
            &mut self.groups,
            &mut self.e_literals,
            &mut self.peeled,
            &mut self.small,
            &mut self.small_literals,
            &mut self.odd,
            &mut self.odd_literals,
        ] {
            v.get_or_insert(0);
        }
    }
}

/// A component: its groups on the two sides (group numbers into `groups`).
struct Comp {
    a: Vec<u32>,
    b: Vec<u32>,
    e: usize,
    fixed_a: usize,
    fixed_b: usize,
    contradiction: bool,
    /// On average at least three literals a group (2 e >= 3 (p + q)).  A component
    /// whose groups have one or two literals is a path or a cycle of groups, where
    /// the identity is a chain of two-literal implications.
    wide: bool,
}

/// What --write and --dump need.
struct Found {
    groups: Vec<Vec<Lit>>,
    fixed: Vec<bool>,
    comps: Vec<Comp>,
    /// The literals true at the root after the failed-literal rounds.
    root: Vec<Lit>,
}

fn say(clock: &Clock, text: &str) {
    eprintln!("c {text}, {:.1} s", clock.start.elapsed().as_secs_f64());
}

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

// ------------------------------------------------------------------ step 1

/// Which "not both" relation the analysis uses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    /// two-literal clauses at the root only
    Direct,
    /// paths of two-literal clauses at the root (the binary implication graph)
    Big,
    /// unit propagation over every clause
    Up,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Mode::Direct => "direct",
            Mode::Big => "big",
            Mode::Up => "up",
        }
    }
}

/// How the exclusions are found.
#[derive(Clone, Copy)]
struct Opts {
    mode: Mode,
    /// the work limit of one probe (0: none)
    cap: u64,
    /// rounds of failed literals (0: until none is found)
    rounds: usize,
    colour_rounds: usize,
    /// the fewest open literals of a clause that is read (its literals probed, the clause
    /// read as a clique in step 2); 3 reads every long clause
    min_len: usize,
    /// units of work allowed for every literal of the clauses that are read, on top of the
    /// budget (0: the budget alone)
    per_slot: u64,
    /// the most units the work limit may grow to with per_slot (0: no cap)
    max_budget: u64,
    /// the most steps of a search in the binary implication graph (Big mode; 0: no limit).
    /// x reaches y in d steps exactly when not-y reaches not-x in d steps, so the lists
    /// stay symmetric
    depth: usize,
}

/// By literal: a member of a clause that is read (three or more open literals, at most
/// MAX_CLAUSE_READ, no true literal).  Only these literals are probed, and only "not
/// both" between two of them is kept.  Looks at the long clauses only.
fn member_literals(p: &mut Prop, min_len: usize) -> Vec<bool> {
    let n = 2 * p.nv + 2;
    let m = min_len.max(3);
    let mut mem = vec![false; n];
    let mut open: Vec<Lit> = Vec::new();
    let mut cost = 0u64;
    for i in 0..p.long.len() {
        let at = p.long[i] as usize;
        cost += 1;
        if p.len_of(at) < m {
            continue; // fewer literals than are read, open or not
        }
        cost += p.len_of(at) as u64;
        if !p.open_of(at, &mut open) || open.len() < m || open.len() > MAX_CLAUSE_READ {
            continue;
        }
        for &x in &open {
            mem[x as usize] = true;
        }
    }
    p.charge(cost);
    mem
}

/// The long clauses (three literals or more in the formula) that have exactly two open
/// literals a and b and no true literal at the root: the implications (not a -> b) and
/// (not b -> a), by literal, sorted, each once.  With the two-literal clauses of the
/// formula (read off the watches) they are the binary implication graph at the root.
fn reduced_pairs(p: &mut Prop, first: bool) -> Csr {
    let n = 2 * p.nv + 2;
    let mut start: Vec<u32> = vec![0; n + 1];
    let mut pairs: Vec<(Lit, Lit)> = Vec::new();
    if p.trail.is_empty() {
        // no literal is false at the root: no clause of three literals or more has two open
        if first {
            p.scan += 1;
        } else {
            p.charge(1);
        }
        return Csr { start, list: Vec::new() };
    }
    let mut open: Vec<Lit> = Vec::new();
    for i in 0..p.long.len() {
        let at = p.long[i] as usize;
        if p.open_of(at, &mut open) && open.len() == 2 {
            let (a, b) = (open[0], open[1]);
            pairs.push((a ^ 1, b));
            pairs.push((b ^ 1, a));
        }
    }
    for i in 0..p.short.len() {
        let at = p.short[i] as usize;
        if p.open_of_inner(at, &mut open) && open.len() == 2 {
            let (a, b) = (open[0], open[1]);
            pairs.push((a ^ 1, b));
            pairs.push((b ^ 1, a));
        }
    }
    for &(u, _) in &pairs {
        start[u as usize + 1] += 1;
    }
    for x in 0..n {
        start[x + 1] += start[x];
    }
    let mut list = vec![0u32; pairs.len()];
    let mut fill: Vec<u32> = start[..n].to_vec();
    for &(u, v) in &pairs {
        list[fill[u as usize] as usize] = v;
        fill[u as usize] += 1;
    }
    let np = pairs.len();
    drop(pairs);
    let mut w = 0usize;
    for x in 0..n {
        let (s, e) = (start[x] as usize, start[x + 1] as usize);
        list[s..e].sort_unstable();
        start[x] = w as u32;
        let mut last = u32::MAX;
        for k in s..e {
            if list[k] != last {
                last = list[k];
                list[w] = last;
                w += 1;
            }
        }
    }
    start[n] = w as u32;
    list.truncate(w);
    let cost = p.long_size + p.short_size + 2 * np as u64;
    if first {
        p.scan += cost; // part of the first look at the clauses
    } else {
        p.charge(cost);
    }
    Csr { start, list }
}

/// Breadth-first search from x in the binary implication graph at the root (Prop::adj),
/// one generation at a time.  A literal reached costs Prop::adj_cost; the search stops
/// after the first generation that takes the cost over `cap` (0: no cap).  The literals
/// reached are left in `out`, x first.  Returns (conflict: x reaches a literal and its
/// negation, cost).  The sets of literals reached, generation by generation, do not
/// depend on the order of clauses or literals, and neither does the cost.
fn probe_big(p: &Prop, extra: &Csr, x: Lit, cap: u64, depth: usize, seen: &mut Marks, out: &mut Vec<Lit>) -> (bool, u64) {
    out.clear();
    seen.next();
    seen.set(x);
    out.push(x);
    let mut cost = p.adj_cost(extra, x);
    let mut from = 0usize;
    let mut conflict = false;
    let mut generation = 0usize;
    loop {
        if cap > 0 && cost > cap {
            break;
        }
        if depth > 0 && generation >= depth {
            break;
        }
        generation += 1;
        let to = out.len();
        for i in from..to {
            let u = out[i];
            p.adj(extra, u, |v| {
                if !seen.on(v) {
                    seen.set(v);
                    out.push(v);
                }
            });
        }
        if out.len() == to {
            break;
        }
        for i in to..out.len() {
            let v = out[i];
            cost += p.adj_cost(extra, v);
            if seen.on(v ^ 1) {
                conflict = true;
            }
        }
        if conflict {
            break;
        }
        from = to;
    }
    (conflict, cost)
}

/// Step 1: the "not both" lists between member literals, and the failed literals.
/// Every member literal is probed (in Up mode by probe_layered, in Big mode by
/// probe_big) against the same root; a probe that ends in a conflict names a failed
/// literal.  After a round the failed literals are set false at the root, and the
/// round is done again under the new root while it finds failed literals (at most
/// `rounds` rounds when that is not 0).  The result does not depend on the order in
/// which literals are probed.  Returns the lists and the implications of the longer
/// clauses with two open literals at the final root (reduced_pairs).  None when the
/// work limit is passed or the root fails; `res` says which.
fn exclusions(p: &mut Prop, opt: &Opts, res: &mut Res) -> Option<(Csr, Csr)> {
    res.status = "none";
    if !p.loaded {
        res.limit("reading");
        return None;
    }
    res.root_units = Some(p.root);
    if p.clock.out {
        res.limit("probing");
        return None;
    }
    if !p.ok {
        res.status = "root-conflict";
        return None;
    }
    let n = 2 * p.nv + 2;
    if opt.mode == Mode::Direct {
        res.rounds = Some(0);
        res.failed = Some(0);
        let extra = reduced_pairs(p, true);
        return match direct_exclusions(p) {
            Some(d) => {
                res.exclusions = Some(d.list.len() as u64 / 2);
                if p.charge(p.store.len() as u64 + d.list.len() as u64) {
                    res.limit("exclusions");
                    return None;
                }
                Some((d, extra))
            }
            None => {
                res.limit("exclusions");
                None
            }
        };
    }
    if p.classify(opt.min_len.max(3)) {
        res.limit("probing");
        return None;
    }
    if p.long.is_empty() {
        // no clause is read: no literal is probed, no group can be formed
        res.scan_seconds = Some(p.clock.start.elapsed().as_secs_f64());
        res.read_slots = Some(0);
        res.rounds = Some(0);
        res.failed = Some(0);
        res.probes = Some(0);
        res.exclusions = Some(0);
        return None;
    }
    {
        // the literals of the clauses that are read, at the first root: the work limit
        // grows by per_slot units for each of them
        let m = opt.min_len.max(3);
        let slots: u64 = p.long.iter().map(|&at| p.len_of(at as usize)).filter(|&l| l >= m && l <= MAX_CLAUSE_READ).map(|l| l as u64).sum();
        res.read_slots = Some(slots);
        if p.budget > 0 && opt.per_slot > 0 {
            p.budget = p.budget.saturating_add(opt.per_slot.saturating_mul(slots));
        }
        if p.budget > 0 && opt.max_budget > 0 {
            p.budget = p.budget.min(opt.max_budget);
        }
        res.budget = Some(p.budget);
        if p.charge(p.long.len() as u64) {
            res.limit("probing");
            return None;
        }
    }
    let mut facts = 0usize;
    let mut probes = 0u64;
    let mut max_probe = 0u64;
    let mut capped = 0u64;
    let mut seen = Marks::new(n);
    let mut out: Vec<Lit> = Vec::new();
    let mut round = 0usize;
    let (mut imp, mut imp_start, mut extra, changed) = loop {
        round += 1;
        let mem = member_literals(p, opt.min_len);
        let extra = reduced_pairs(p, round == 1);
        if round == 1 {
            res.scan_seconds = Some(p.clock.start.elapsed().as_secs_f64());
        }
        say(&p.clock, &format!("round {round}: members and pairs, work {}", p.work));
        if p.over {
            res.limit("probing");
            return None;
        }
        let mut imp: Vec<u32> = Vec::new();
        let mut imp_start: Vec<u32> = vec![0; n + 1];
        let mut failed: Vec<Lit> = Vec::new();
        for x in 2..n {
            imp_start[x] = imp.len() as u32;
            if !mem[x] || p.val[x] != 0 {
                continue;
            }
            probes += 1;
            let (conflict, cost) = if opt.mode == Mode::Big {
                probe_big(p, &extra, x as Lit, opt.cap, opt.depth, &mut seen, &mut out)
            } else {
                let (c, cost, base) = p.probe_layered(x as Lit, opt.cap);
                out.clear();
                out.extend_from_slice(&p.trail[base..]);
                p.back(base);
                (c, cost)
            };
            max_probe = max_probe.max(cost);
            if opt.cap > 0 && cost > opt.cap {
                capped += 1;
            }
            if p.charge(cost) {
                res.limit("probing");
                return None;
            }
            if p.clock.tick(cost) {
                res.limit("probing");
                return None;
            }
            if conflict {
                failed.push(x as Lit);
                continue;
            }
            for &z in &out[1..] {
                let y = z ^ 1;
                if mem[y as usize] {
                    imp.push(y);
                }
            }
            if imp.len() > MAX_EXCLUSION_ENTRIES {
                res.limit("exclusions");
                return None;
            }
        }
        imp_start[n] = imp.len() as u32;
        res.rounds = Some(round);
        say(&p.clock, &format!("round {round}: {} failed, work {}", failed.len(), p.work));
        let last = failed.is_empty() || (opt.rounds > 0 && round >= opt.rounds);
        // the failed literals are false in every model: set them false at the root
        facts += failed.len();
        let r0 = p.root;
        for &x in &failed {
            p.fact(x ^ 1);
            if !p.ok {
                res.status = "root-conflict";
                res.failed = Some(facts);
                res.probes = Some(probes);
                return None;
            }
        }
        let cost: u64 = p.trail[r0..p.root].iter().map(|&l| 1 + p.occ[(l ^ 1) as usize] as u64).sum();
        p.charge(cost + failed.len() as u64);
        if !failed.is_empty() && p.drop_satisfied() {
            res.limit("probing");
            return None;
        }
        if last {
            break (imp, imp_start, extra, !failed.is_empty());
        }
    };
    if changed {
        // the last round set literals at the root: the pairs of the final root
        extra = reduced_pairs(p, false);
    }
    res.failed = Some(facts);
    res.probes = Some(probes);
    res.max_probe = Some(max_probe);
    res.capped = Some(capped);
    // keep the lists of literals still open, each sorted without repeats
    let mut w = 0usize;
    let mut s = imp_start[2] as usize;
    for x in 2..n {
        let e = imp_start[x + 1] as usize;
        imp_start[x] = w as u32;
        if p.val[x] == 0 {
            let from = w;
            for i in s..e {
                let b = imp[i];
                if p.val[b as usize] == 0 {
                    imp[w] = b;
                    w += 1;
                }
            }
            imp[from..w].sort_unstable();
            let mut k = from;
            let mut last = u32::MAX;
            for i in from..w {
                if imp[i] != last {
                    last = imp[i];
                    imp[k] = last;
                    k += 1;
                }
            }
            w = k;
        }
        s = e;
    }
    imp_start[0] = 0;
    imp_start[1] = 0;
    imp_start[n] = w as u32;
    imp.truncate(w);
    imp.shrink_to_fit();
    if p.charge(2 * w as u64) {
        res.limit("exclusions");
        return None;
    }
    if opt.mode == Mode::Big && (opt.cap == 0 || capped == 0) {
        // In the binary implication graph x reaches not-y exactly when y reaches not-x
        // (the same clauses read backwards), and every open member was probed in the last
        // round against the same graph, to the end (no probe met the cap): the lists are
        // symmetric already.
        res.exclusions = Some(w as u64 / 2);
        say(&p.clock, &format!("probed: {probes} probes, {facts} failed literals, {} exclusions, work {}", w / 2, p.work));
        if w == 0 {
            return None; // no two literals exclude each other: no clique, no group
        }
        return Some((Csr { start: imp_start, list: imp }, extra));
    }
    let mut back_start: Vec<u32> = vec![0; n + 1];
    for &b in &imp {
        back_start[b as usize + 1] += 1;
    }
    for x in 0..n {
        back_start[x + 1] += back_start[x];
    }
    let mut back: Vec<u32> = vec![0; imp.len()];
    {
        let mut fill: Vec<u32> = back_start[..n].to_vec();
        for x in 2..n {
            for &b in &imp[imp_start[x] as usize..imp_start[x + 1] as usize] {
                back[fill[b as usize] as usize] = x as u32;
                fill[b as usize] += 1;
            }
        }
    }
    let mut total = 0usize;
    for x in 2..n {
        let a = &imp[imp_start[x] as usize..imp_start[x + 1] as usize];
        let b = &back[back_start[x] as usize..back_start[x + 1] as usize];
        total += if b.is_empty() { a.len() } else { union_sorted(a, b, None) };
    }
    if total > MAX_EXCLUSION_ENTRIES {
        res.limit("exclusions");
        return None;
    }
    let mut excl: Vec<u32> = Vec::with_capacity(total);
    let mut excl_start: Vec<u32> = vec![0; n + 1];
    for x in 2..n {
        excl_start[x] = excl.len() as u32;
        let a = &imp[imp_start[x] as usize..imp_start[x + 1] as usize];
        let b = &back[back_start[x] as usize..back_start[x + 1] as usize];
        union_sorted(a, b, Some(&mut excl));
    }
    excl_start[n] = excl.len() as u32;
    excl_start[0] = 0;
    excl_start[1] = 0;
    if p.charge(2 * total as u64) {
        res.limit("exclusions");
        return None;
    }
    res.exclusions = Some(total as u64 / 2);
    say(&p.clock, &format!("probed: {probes} probes, {facts} failed literals, {} exclusions", total / 2));
    if total == 0 {
        return None; // no two literals exclude each other: no clique, no group
    }
    Some((Csr { start: excl_start, list: excl }, extra))
}

/// The two-literal clauses at the root, as "x excludes y directly": the clause
/// (-x v -y), both literals open.  Symmetric, sorted, without repeats.
fn direct_exclusions(p: &mut Prop) -> Option<Csr> {
    let n = 2 * p.nv + 2;
    let mut start: Vec<u32> = vec![0; n + 1];
    let mut i = 0;
    let open2 = |p: &Prop, at: usize| -> Option<(Lit, Lit)> {
        let len = p.store[at] as usize;
        let (mut a, mut b, mut k) = (0, 0, 0);
        for &x in &p.store[at + 1..at + 1 + len] {
            match p.val[x as usize] {
                1 => return None,
                0 => {
                    k += 1;
                    if k == 1 {
                        a = x;
                    } else if k == 2 {
                        b = x;
                    } else {
                        return None;
                    }
                }
                _ => {}
            }
        }
        if k == 2 {
            Some((a, b))
        } else {
            None
        }
    };
    while i < p.store.len() {
        let len = p.store[i] as usize;
        if let Some((a, b)) = open2(p, i) {
            start[(a ^ 1) as usize + 1] += 1;
            start[(b ^ 1) as usize + 1] += 1;
        }
        i += len + 1;
        if p.clock.tick(len as u64 + 1) {
            return None;
        }
    }
    for x in 0..n {
        start[x + 1] += start[x];
    }
    let mut list = vec![0u32; start[n] as usize];
    let mut fill: Vec<u32> = start[..n].to_vec();
    let mut i = 0;
    while i < p.store.len() {
        let len = p.store[i] as usize;
        if let Some((a, b)) = open2(p, i) {
            list[fill[(a ^ 1) as usize] as usize] = b ^ 1;
            fill[(a ^ 1) as usize] += 1;
            list[fill[(b ^ 1) as usize] as usize] = a ^ 1;
            fill[(b ^ 1) as usize] += 1;
        }
        i += len + 1;
        if p.clock.tick(len as u64 + 1) {
            return None;
        }
    }
    // sort and drop repeats in place
    let mut w = 0usize;
    for x in 0..n {
        let (s, e) = (start[x] as usize, start[x + 1] as usize);
        list[s..e].sort_unstable();
        start[x] = w as u32;
        let mut last = u32::MAX;
        for k in s..e {
            if list[k] != last {
                last = list[k];
                list[w] = last;
                w += 1;
            }
        }
        if p.clock.tick((e - s) as u64 + 1) {
            return None;
        }
    }
    start[n] = w as u32;
    list.truncate(w);
    Some(Csr { start, list })
}

// ------------------------------------------------------------------ steps 2 to 7

/// The cliques found so far, and for every set tested, whether it is one.
struct Cliques {
    sets: Sets,
    is_clique: Vec<bool>,
    scratch: Vec<u32>,
}

impl Cliques {
    /// Is r (any order) a clique of the exclusion graph?  A quick look at a
    /// few pairs first; a set that passes is looked up, and checked in full
    /// the first time.  Returns the set's number when it is a clique.
    fn test(&mut self, r: &[Lit], ex: &Csr, clock: &mut Clock) -> Option<u32> {
        let k = r.len();
        if k < 2 {
            return None;
        }
        // quick: the first literal against all, then neighbours in the clause's order
        clock.tick(2 * k as u64);
        for j in 1..k {
            if !ex.has(r[0], r[j]) {
                return None;
            }
        }
        for j in 2..k {
            if !ex.has(r[j - 1], r[j]) {
                return None;
            }
        }
        self.scratch.clear();
        self.scratch.extend_from_slice(r);
        self.scratch.sort_unstable();
        if let Some(id) = self.sets.find(&self.scratch) {
            return if self.is_clique[id as usize] { Some(id) } else { None };
        }
        let mut ok = true;
        let s = &self.scratch;
        'all: for i in 0..k {
            for j in i + 1..k {
                if !ex.has(s[i], s[j]) {
                    ok = false;
                    break 'all;
                }
            }
            if clock.tick((k - i) as u64) {
                break;
            }
        }
        let scratch = std::mem::take(&mut self.scratch);
        let (id, _) = self.sets.intern(&scratch);
        self.scratch = scratch;
        self.is_clique.push(ok);
        if ok {
            Some(id)
        } else {
            None
        }
    }
}

/// A pair of literals of `s` that do not exclude each other, or None.
fn bad_pair(s: &[Lit], ex: &Csr, clock: &mut Clock) -> Option<(Lit, Lit)> {
    let k = s.len();
    for j in 1..k {
        if !ex.has(s[0], s[j]) {
            return Some((s[0], s[j]));
        }
    }
    for i in 1..k {
        for j in i + 1..k {
            if !ex.has(s[i], s[j]) {
                return Some((s[i], s[j]));
            }
        }
        if clock.tick((k - i) as u64) {
            return None;
        }
    }
    None
}

fn without(s: &[Lit], a: Lit, b: Lit) -> Vec<Lit> {
    s.iter().copied().filter(|&x| x != a && x != b).collect()
}

/// Step 2 for one clause's open literals: the smallest guard sets (none, one
/// or two literals) that leave a clique of two or more.  (guards, clique number)
fn decompose(o: &[Lit], cl: &mut Cliques, ex: &Csr, clock: &mut Clock, out: &mut Vec<(Lit, Lit, u32)>) {
    out.clear();
    if let Some(id) = cl.test(o, ex, clock) {
        out.push((NONE, NONE, id));
        return;
    }
    let Some((a, b)) = bad_pair(o, ex, clock) else { return };
    let mut single = false;
    for g in [a, b] {
        let r = without(o, g, NONE);
        if let Some(id) = cl.test(&r, ex, clock) {
            out.push((g, NONE, id));
            single = true;
        }
    }
    if single {
        return;
    }
    let mut pairs: Vec<(Lit, Lit, u32)> = Vec::new();
    for g1 in [a, b] {
        let r = without(o, g1, NONE);
        let Some((c, d)) = bad_pair(&r, ex, clock) else { continue };
        for g2 in [c, d] {
            let r2 = without(&r, g2, NONE);
            if let Some(id) = cl.test(&r2, ex, clock) {
                let (x, y) = if g1 < g2 { (g1, g2) } else { (g2, g1) };
                if !pairs.iter().any(|&(u, v, _)| (u, v) == (x, y)) {
                    pairs.push((x, y, id));
                }
            }
        }
    }
    out.extend(pairs);
}

/// Colours of the literals, by a few rounds of colour refinement (as in the
/// Weisfeiler-Leman test) over the open long clauses at the root (three or more open
/// literals): a literal starts from its numbers of occurrences in the formula, of it and of
/// its negation (two-literal clauses included), and every round adds, for each open long
/// clause that holds it, a hash of the colours of the clause's other literals.  Two
/// literals that a renaming of variables, a change of signs or a reordering of clauses and
/// literals maps onto each other get the same colour.
fn colours(p: &mut Prop, rounds: usize, min_len: usize) -> Vec<u64> {
    let n = 2 * p.nv + 2;
    let m = min_len.max(3);
    let mut clauses: Vec<u32> = Vec::new(); // open literals of the open long clauses, each ended by NONE
    let mut open: Vec<Lit> = Vec::new();
    let mut scan = 0u64;
    for li in 0..p.long.len() {
        let at = p.long[li] as usize;
        scan += 1;
        if p.len_of(at) < m {
            continue;
        }
        scan += p.len_of(at) as u64;
        if !p.open_of(at, &mut open) || open.len() < m {
            continue;
        }
        clauses.extend_from_slice(&open);
        clauses.push(NONE);
    }
    let mut col: Vec<u64> = (0..n).map(|x| mix64(((p.occ[x] as u64) << 32) | p.occ[x ^ 1] as u64)).collect();
    // the literals that are refined: those of the clauses and their negations
    let mut lits: Vec<Lit> = Vec::new();
    {
        let mut on = vec![false; n];
        for &x in &clauses {
            if x != NONE {
                for y in [x, x ^ 1] {
                    if !on[y as usize] {
                        on[y as usize] = true;
                        lits.push(y);
                    }
                }
            }
        }
    }
    let mut acc = vec![0u64; n];
    for _ in 0..rounds {
        for &x in &lits {
            acc[x as usize] = 0;
        }
        let mut from = 0usize;
        for i in 0..clauses.len() {
            if clauses[i] != NONE {
                continue;
            }
            let c = &clauses[from..i];
            let mut h = mix64(0x51ed_270b_27d7_fa73 ^ c.len() as u64);
            for &x in c {
                h = h.wrapping_add(mix64(col[x as usize] ^ 0x2545_f491_4f6c_dd1d));
            }
            for &x in c {
                let own = mix64(col[x as usize] ^ 0x2545_f491_4f6c_dd1d);
                acc[x as usize] = acc[x as usize].wrapping_add(mix64(h.wrapping_sub(own) ^ 0x9e37_79b9_7f4a_7c15));
            }
            from = i + 1;
        }
        let new: Vec<u64> = lits
            .iter()
            .map(|&x| mix64(col[x as usize] ^ mix64(col[(x ^ 1) as usize] ^ 0xd6e8_feb8_6659_fd93)).wrapping_add(acc[x as usize]))
            .collect();
        for (i, &x) in lits.iter().enumerate() {
            col[x as usize] = new[i];
        }
    }
    p.charge(scan + (rounds as u64 + 1) * (clauses.len() as u64 + lits.len() as u64));
    col
}

fn mix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The key of a set of literals: a sum of a hash of their colours (the same for sets that
/// a renaming maps onto each other).
fn set_key(s: &[Lit], col: &[u64]) -> u64 {
    s.iter().fold(0u64, |h, &x| h.wrapping_add(mix64(col[x as usize] ^ 0x8cb9_2ba7_2f3d_8dd7)))
}

/// One class of candidates that the order cannot tell apart (the same size, support and
/// key): every candidate is taken that can be taken beside the groups taken so far (no
/// literal of it in two taken groups, at most one literal shared with every taken group)
/// and that conflicts with no other candidate of the class that could be taken; the
/// candidates that conflict are all left out.  Two candidates conflict when they share two
/// literals, or when a literal of both would be in three taken groups.  The result does
/// not depend on the order of the class.  Returns how many were taken.
fn take_class(
    class: &[Vec<Lit>],
    slot: &mut [[u32; 2]],
    taken: &mut Vec<Vec<Lit>>,
    over: &mut Vec<u32>,
    over_stamp: &mut Vec<u32>,
    stamp: &mut u32,
    cnt: &mut HashMap<Lit, (u32, u32)>,
) -> usize {
    let can = |g: &[Lit], slot: &[[u32; 2]], over: &mut Vec<u32>, over_stamp: &mut Vec<u32>, stamp: &mut u32| -> bool {
        *stamp += 1;
        for &x in g {
            let s = slot[x as usize];
            if s[1] != NONE {
                return false;
            }
            let h = s[0];
            if h != NONE {
                let h = h as usize;
                if over_stamp[h] != *stamp {
                    over_stamp[h] = *stamp;
                    over[h] = 0;
                }
                over[h] += 1;
                if over[h] >= 2 {
                    return false;
                }
            }
        }
        true
    };
    let acc: Vec<usize> = (0..class.len()).filter(|&i| can(&class[i], slot, over, over_stamp, stamp)).collect();
    let mut ok = vec![true; acc.len()];
    if acc.len() > 1 {
        // literal -> (members of acc that hold it, the first of them)
        cnt.clear();
        for (j, &i) in acc.iter().enumerate() {
            for &x in &class[i] {
                let e = cnt.entry(x).or_insert((0, j as u32));
                e.0 += 1;
            }
        }
        let mut pairs: HashMap<(u32, u32), u32> = HashMap::new();
        for (j, &i) in acc.iter().enumerate() {
            for &x in &class[i] {
                let (c, first) = cnt[&x];
                let in_taken = (slot[x as usize][0] != NONE) as u32;
                if c + in_taken > 2 {
                    ok[j] = false; // the literal would be in three groups
                } else if c == 2 && first as usize != j {
                    *pairs.entry((first, j as u32)).or_insert(0) += 1;
                }
            }
        }
        for (&(a, b), &shared) in &pairs {
            if shared >= 2 {
                ok[a as usize] = false;
                ok[b as usize] = false;
            }
        }
    }
    let mut took = 0;
    for (j, &i) in acc.iter().enumerate() {
        if !ok[j] {
            continue;
        }
        let g = &class[i];
        let id = taken.len() as u32;
        for &x in g {
            let s = &mut slot[x as usize];
            if s[0] == NONE {
                s[0] = id;
            } else {
                s[1] = id;
            }
        }
        taken.push(g.clone());
        over.push(0);
        over_stamp.push(0);
        took += 1;
    }
    took
}

fn groups_and_components(p: &mut Prop, ex: &Csr, extra: &Csr, res: &mut Res, opt: &Opts) -> Option<Found> {
    let n = 2 * p.nv + 2;
    let work0 = p.work;

    // 2: clauses read as cliques; for every clique the readers its guards give
    let mut cl = Cliques { sets: Sets::new(), is_clique: Vec::new(), scratch: Vec::new() };
    let mut guard_readers: Vec<(u32, Lit)> = Vec::new(); // (clique, reader)
    let mut clause_support: Vec<u32> = Vec::new(); // by set number: clauses that gave it as a clique
    let mut is_k: Vec<bool> = Vec::new();
    let mut open: Vec<Lit> = Vec::new();
    let mut dec: Vec<(Lit, Lit, u32)> = Vec::new();
    let (mut read, mut long, mut unread) = (0u64, 0u64, 0u64);
    let m = opt.min_len.max(3);
    {
        // scanning the long clauses: one unit a clause, and its literals when it is not
        // shorter than the reading length
        let cost: u64 = p.long.iter().map(|&at| 1 + if p.len_of(at as usize) < m { 0 } else { p.len_of(at as usize) as u64 }).sum();
        if p.charge(cost) {
            res.limit("cliques");
            return None;
        }
    }
    for li in 0..p.long.len() {
        let at = p.long[li] as usize;
        if p.len_of(at) < m {
            continue;
        }
        if p.clock.tick(p.len_of(at) as u64 + 1) {
            res.limit("cliques");
            return None;
        }
        if !p.open_of(at, &mut open) || open.len() < m {
            continue;
        }
        if open.len() > MAX_CLAUSE_READ {
            long += 1;
            continue;
        }
        read += 1;
        // With at most two guards left out, a clause of l open literals gives a clique of
        // s >= max(2, l - 2) literals, and each of them excludes the s - 1 others: so at
        // least s0 = max(2, l - 2) of its literals exclude s0 - 1 literals or more.  A
        // clause that fails this gives no clique, and decompose is not asked.  The test
        // reads list sizes only, so it is the same in every renamed copy.
        let s0 = open.len().saturating_sub(2).max(2);
        if open.iter().filter(|&&x| ex.of(x).len() + 1 < s0).take(open.len() - s0 + 1).count() > open.len() - s0 {
            #[cfg(test)]
            {
                // the tests check that a clause passed over gives no clique
                let mut probe_cl = Cliques { sets: Sets::new(), is_clique: Vec::new(), scratch: Vec::new() };
                let mut probe_dec: Vec<(Lit, Lit, u32)> = Vec::new();
                let mut quiet = Clock::new(Instant::now(), 1e12);
                decompose(&open, &mut probe_cl, ex, &mut quiet, &mut probe_dec);
                assert!(probe_dec.is_empty(), "the size test passed over a clause that gives a clique");
                SKIPPED_IN_TESTS.with(|c| c.set(c.get() + 1));
            }
            unread += 1;
            continue;
        }
        decompose(&open, &mut cl, ex, &mut p.clock, &mut dec);
        if p.clock.out || p.charge(4 * open.len() as u64) {
            res.limit("cliques");
            return None;
        }
        for &(g1, g2, id) in &dec {
            let id = id as usize;
            if is_k.len() < cl.sets.len() {
                is_k.resize(cl.sets.len(), false);
                clause_support.resize(cl.sets.len(), 0);
            }
            is_k[id] = true;
            clause_support[id] += 1;
            for g in [g1, g2] {
                if g != NONE {
                    guard_readers.push((id as u32, g ^ 1));
                }
            }
        }
    }
    is_k.resize(cl.sets.len(), false);
    clause_support.resize(cl.sets.len(), 0);
    res.read_clauses = Some(read);
    res.long_skipped = Some(long);
    res.no_pair = Some(unread);
    let kids: Vec<u32> = (0..cl.sets.len() as u32).filter(|&i| is_k[i as usize]).collect();
    res.cliques = Some(kids.len());
    let kc: u64 = kids.iter().map(|&k| (cl.sets.get(k).len() as u64).pow(2) / 2 + 1).sum();
    if p.charge(kc) {
        res.limit("cliques");
        return None;
    }
    say(&p.clock, &format!("cliques: {} from {} clauses, work {}", kids.len(), read, p.work));
    if kids.is_empty() {
        return None; // no clause is a clique: no candidate, no group
    }
    guard_readers.sort_unstable();
    guard_readers.dedup();

    // which cliques hold a literal
    let mut mstart: Vec<u32> = vec![0; n + 1];
    for &k in &kids {
        for &x in cl.sets.get(k) {
            mstart[x as usize + 1] += 1;
        }
    }
    for x in 0..n {
        mstart[x + 1] += mstart[x];
    }
    let mut mlist = vec![0u32; mstart[n] as usize];
    {
        let mut fill: Vec<u32> = mstart[..n].to_vec();
        for &k in &kids {
            for &x in cl.sets.get(k) {
                mlist[fill[x as usize] as usize] = k;
                fill[x as usize] += 1;
            }
        }
    }
    let member = |x: Lit| &mlist[mstart[x as usize] as usize..mstart[x as usize + 1] as usize];

    // 3: splits
    let mut cands = Sets::new();
    let mut support: Vec<u64> = Vec::new();
    let add_cand = |cands: &mut Sets, support: &mut Vec<u64>, s: &[Lit], w: u64| {
        let (id, new) = cands.intern(s);
        if new {
            support.push(0);
        }
        support[id as usize] += w;
    };
    let mut in_k = Marks::new(n);
    let mut hit = Marks::new(n);
    let mut near = Marks::new(n);
    let mut votes: HashMap<Vec<Lit>, u64> = HashMap::new();
    let mut hits: HashMap<Lit, Vec<Lit>> = HashMap::new();
    // by reader: the literals of cliques that it excludes by a two-literal clause or
    // through one literal between, sorted; None when that takes more than MAX_TWO_STEP
    // entries.  Worked out once a reader and charged once (the readers are a set).
    let mut reach2: HashMap<Lit, Option<Vec<Lit>>> = HashMap::new();
    let mut d1: Vec<Lit> = Vec::new();
    let mut d2: Vec<Lit> = Vec::new();
    let (mut gsplit, mut osplit, mut unsplit, mut tsplit_count) = (0usize, 0usize, 0usize, 0usize);
    let mut tied_splits = 0usize;
    let mut gr = 0usize; // place in guard_readers
    for &k in &kids {
        let kset: Vec<Lit> = cl.sets.get(k).to_vec();
        in_k.next();
        for &x in &kset {
            in_k.set(x);
        }
        while gr < guard_readers.len() && guard_readers[gr].0 < k {
            gr += 1;
        }
        let g0 = gr;
        while gr < guard_readers.len() && guard_readers[gr].0 == k {
            gr += 1;
        }
        let readers: Vec<Lit> = guard_readers[g0..gr].iter().map(|&(_, t)| t).collect();
        // a split as the part that holds K's smallest literal
        let canon = |p1: &Vec<Lit>| -> Vec<Lit> {
            if p1.binary_search(&kset[0]).is_ok() {
                p1.clone()
            } else {
                kset.iter().copied().filter(|x| p1.binary_search(x).is_err()).collect()
            }
        };
        votes.clear();
        let mut cost = 0u64;
        for &t in &readers {
            // the members t excludes by a two-literal clause (-t v -x), or through
            // one literal z between: (-t v z) and (-z v -x); in implications, t -> -x
            // or t -> z -> -x
            if !reach2.contains_key(&t) {
                d1.clear();
                p.adj(extra, t, |o| d1.push(o));
                cost += d1.len() as u64 + 1;
                hit.next();
                let mut set: Vec<Lit> = Vec::new();
                for &o in &d1 {
                    let x = o ^ 1;
                    if member(x).len() > 0 && !hit.on(x) {
                        hit.set(x);
                        set.push(x);
                    }
                }
                let mut steps = 0u64;
                for &z in &d1 {
                    d2.clear();
                    p.adj(extra, z, |o| d2.push(o));
                    steps += d2.len() as u64 + 1;
                    if steps > MAX_TWO_STEP {
                        break;
                    }
                    for &o in &d2 {
                        let x = o ^ 1;
                        if member(x).len() > 0 && !hit.on(x) {
                            hit.set(x);
                            set.push(x);
                        }
                    }
                }
                cost += steps;
                set.sort_unstable();
                reach2.insert(t, if steps > MAX_TWO_STEP { None } else { Some(set) });
            }
            cost += kset.len() as u64 + 1;
            let Some(set) = &reach2[&t] else { continue };
            let p1: Vec<Lit> = kset.iter().copied().filter(|x| set.binary_search(x).is_ok()).collect();
            if p1.is_empty() || p1.len() == kset.len() {
                continue;
            }
            *votes.entry(canon(&p1)).or_insert(0) += 1;
        }
        // 0: split by guard readers, 1: by two traces, 2: by readers outside
        let mut by = 0u8;
        let mut traces: Vec<Vec<Lit>> = Vec::new();
        if votes.is_empty() {
            near.next();
            for &x in &kset {
                for &k2 in member(x) {
                    if k2 == k {
                        continue;
                    }
                    let s2 = cl.sets.get(k2);
                    cost += s2.len() as u64;
                    let mut tr = Vec::new();
                    for &y in s2 {
                        near.set(y);
                        if in_k.on(y) {
                            tr.push(y);
                        }
                    }
                    traces.push(tr);
                }
            }
            for &x in &kset {
                near.set(x);
            }
            traces.sort_unstable();
            traces.dedup();
            // K the union of its meets with two other cliques (in the 112-ball file
            // the clause "not X_R, or a pair of b's right port" is such a clique)
            // the most even such splits, all of them when several are as even (a choice
            // between them by literal number would differ between renamed copies)
            let mut tsplit: Vec<Vec<Lit>> = Vec::new();
            let mut best_ev = i64::MAX;
            for tr in &traces {
                cost += kset.len() as u64;
                if tr.len() < 2 || kset.len() < tr.len() + 2 {
                    continue;
                }
                let rest: Vec<Lit> = kset.iter().copied().filter(|x| tr.binary_search(x).is_err()).collect();
                if rest.len() + tr.len() != kset.len() || traces.binary_search(&rest).is_err() {
                    continue;
                }
                let c = canon(tr);
                let ev = (2 * c.len() as i64 - kset.len() as i64).abs();
                if ev < best_ev {
                    best_ev = ev;
                    tsplit.clear();
                }
                if ev == best_ev {
                    tsplit.push(c);
                }
            }
            if !tsplit.is_empty() {
                for c in tsplit {
                    votes.insert(c, 2);
                }
                by = 1;
            }
        }
        if votes.is_empty() {
            // readers outside: literals that exclude members, not near K
            hits.clear();
            // t excludes x by a two-literal clause (through a literal between, as
            // for the guard readers, this takes pairs of the other port in the
            // files with ordered rows)
            let mut steps = 0u64;
            'members: for &x in &kset {
                d1.clear();
                p.adj(extra, x, |o| d1.push(o ^ 1)); // x excludes t directly
                steps += d1.len() as u64;
                for &t in &d1 {
                    if near.on(t) || near.on(t ^ 1) || readers.binary_search(&t).is_ok() {
                        continue;
                    }
                    hits.entry(t).or_default().push(x);
                }
                if steps > MAX_FALLBACK_STEPS {
                    break 'members;
                }
            }
            cost += steps;
            if steps > MAX_FALLBACK_STEPS {
                hits.clear(); // too much to look at: the clique stays whole
            }
            for (_, p1) in hits.iter_mut() {
                p1.sort_unstable();
                p1.dedup();
                if p1.len() < 2 || kset.len() - p1.len() < 2 {
                    continue;
                }
                let c = canon(p1);
                let rest: Vec<Lit> = kset.iter().copied().filter(|x| c.binary_search(x).is_err()).collect();
                if traces.binary_search(&c).is_ok() || traces.binary_search(&rest).is_ok() {
                    continue;
                }
                *votes.entry(c).or_insert(0) += 1;
            }
            votes.retain(|_, n| *n >= 2); // one reader alone is not enough here
            by = 2;
        }
        if p.clock.tick(cost) || p.charge(cost) {
            res.limit("splits");
            return None;
        }
        if votes.is_empty() {
            unsplit += 1;
            add_cand(&mut cands, &mut support, &kset, clause_support[k as usize] as u64);
            continue;
        }
        // the most readers; then the more even split; every split that is as good when
        // several are (no choice by literal number)
        let ev = |s: &Vec<Lit>| (2 * s.len() as i64 - kset.len() as i64).abs();
        let top = votes.iter().map(|(c, &cnt)| (cnt, -ev(c))).max().unwrap();
        let mut best: Vec<(Vec<Lit>, u64)> =
            votes.iter().filter(|(c, &cnt)| (cnt, -ev(c)) == top).map(|(c, &cnt)| (c.clone(), cnt)).collect();
        best.sort_unstable();
        match by {
            0 => gsplit += 1,
            1 => tsplit_count += 1,
            _ => osplit += 1,
        }
        if best.len() > 1 {
            tied_splits += 1;
        }
        for (c, cnt) in best {
            let rest: Vec<Lit> = kset.iter().copied().filter(|x| c.binary_search(x).is_err()).collect();
            add_cand(&mut cands, &mut support, &c, cnt);
            add_cand(&mut cands, &mut support, &rest, cnt);
        }
    }
    drop(votes);
    drop(hits);
    drop(reach2);
    res.guard_split = Some(gsplit);
    res.other_split = Some(osplit);
    res.trace_split = Some(tsplit_count);
    res.unsplit = Some(unsplit);
    res.tied_splits = Some(tied_splits);
    res.candidates = Some(cands.len());
    say(&p.clock, &format!("splits: {} candidates, work {}", cands.len(), p.work));
    if cands.len() == 0 {
        return None;
    }

    // 4: drop a candidate that is the union of two others
    let nc = cands.len();
    let mut cstart: Vec<u32> = vec![0; n + 1];
    for id in 0..nc as u32 {
        for &x in cands.get(id) {
            cstart[x as usize + 1] += 1;
        }
    }
    for x in 0..n {
        cstart[x + 1] += cstart[x];
    }
    let mut clist = vec![0u32; cstart[n] as usize];
    {
        let mut fill: Vec<u32> = cstart[..n].to_vec();
        for id in 0..nc as u32 {
            for &x in cands.get(id) {
                clist[fill[x as usize] as usize] = id;
                fill[x as usize] += 1;
            }
        }
    }
    // the sets of step 2's cliques and the candidates by a sum of a hash of their
    // literals, so that "this set without one literal" is one look-up
    let mut sums: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
    for &k in &kids {
        let ks = cl.sets.get(k);
        sums.entry(ks.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)))).or_default().push((0, k));
        if p.clock.tick(ks.len() as u64 + 1) {
            res.limit("selection");
            return None;
        }
    }
    for id in 0..nc as u32 {
        let cs = cands.get(id);
        sums.entry(cs.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)))).or_default().push((1, id));
    }
    let mut dropped = vec![false; nc];
    let mut unions = 0usize;
    let mut plus_one = 0usize;
    let mut gm = Marks::new(n);
    for id in 0..nc as u32 {
        let g = cands.get(id);
        if g.len() < 2 {
            continue;
        }
        gm.next();
        for &x in g {
            gm.set(x);
        }
        let m = g[0];
        let mut cost = 0u64;
        for &h in &clist[cstart[m as usize] as usize..cstart[m as usize + 1] as usize] {
            let hs = cands.get(h);
            if h == id || hs.len() >= g.len() {
                continue;
            }
            cost += hs.len() as u64;
            if !hs.iter().all(|&x| gm.on(x)) {
                continue;
            }
            let rest: Vec<Lit> = g.iter().copied().filter(|x| hs.binary_search(x).is_err()).collect();
            cost += g.len() as u64;
            if cands.find(&rest).is_some() {
                dropped[id as usize] = true;
                unions += 1;
                break;
            }
        }
        // a clique read in step 2, or another candidate, and one literal more (a
        // definition "not X, or one of these" beside the set itself; X "the ball
        // is on the scale" or "on the right pan"): the set without it is kept
        if !dropped[id as usize] && g.len() >= 3 {
            let hg: u64 = g.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)));
            'plus: for &m in g {
                cost += 1;
                let Some(list) = sums.get(&hg.wrapping_sub(mix(m))) else { continue };
                for &(kind, j) in list {
                    let hs = if kind == 0 { cl.sets.get(j) } else { cands.get(j) };
                    if hs.len() + 1 != g.len() || (kind == 1 && j == id) {
                        continue;
                    }
                    cost += hs.len() as u64;
                    if hs.iter().all(|&x| gm.on(x)) && hs.binary_search(&m).is_err() {
                        dropped[id as usize] = true;
                        plus_one += 1;
                        break 'plus;
                    }
                }
            }
        }
        if p.clock.tick(cost + 1) {
            res.limit("selection");
            return None;
        }
    }
    res.unions = Some(unions);
    res.plus_one = Some(plus_one);
    let csize: u64 = (0..nc as u32).map(|i| cands.get(i).len() as u64 + 1).sum();
    if p.charge(4 * csize) {
        res.limit("selection");
        return None;
    }

    // 5: selection, by size (largest first), then support (most first), then a key of
    // the literals' colours; candidates that none of the three tells apart form a class,
    // and a class is taken by take_class (conflicting candidates of a class all left out)
    say(&p.clock, &format!("unions: work {}", p.work));
    let col = colours(p, opt.colour_rounds, opt.min_len);
    say(&p.clock, &format!("colours: work {}", p.work));
    let mut order: Vec<u32> = (0..nc as u32).filter(|&i| !dropped[i as usize]).collect();
    let ckey: Vec<u64> = (0..nc as u32).map(|i| set_key(cands.get(i), &col)).collect();
    order.sort_unstable_by(|&x, &y| {
        let (gx, gy) = (cands.get(x), cands.get(y));
        gy.len()
            .cmp(&gx.len())
            .then(support[y as usize].cmp(&support[x as usize]))
            .then(ckey[x as usize].cmp(&ckey[y as usize]))
            .then(gx.cmp(gy))
    });
    let mut slot: Vec<[u32; 2]> = vec![[NONE, NONE]; n]; // by literal: the taken groups that hold it
    let mut taken: Vec<Vec<Lit>> = Vec::new();
    let mut over: Vec<u32> = Vec::new(); // by taken group: shared literals with the group at hand
    let mut over_stamp: Vec<u32> = Vec::new();
    let mut stamp = 0u32;
    let mut cnt: HashMap<Lit, (u32, u32)> = HashMap::new();
    let (mut classes, mut tied, mut left_out) = (0usize, 0usize, 0usize);
    let mut i = 0usize;
    while i < order.len() {
        let id = order[i];
        let same = |j: u32| {
            cands.get(j).len() == cands.get(id).len()
                && support[j as usize] == support[id as usize]
                && ckey[j as usize] == ckey[id as usize]
        };
        let mut j = i + 1;
        while j < order.len() && same(order[j]) {
            j += 1;
        }
        let class: Vec<Vec<Lit>> = order[i..j].iter().map(|&c| cands.get(c).to_vec()).collect();
        let size: u64 = class.iter().map(|g| g.len() as u64 + 1).sum();
        if p.clock.tick(size) || p.charge(2 * size) {
            res.limit("selection");
            return None;
        }
        let before = taken.len();
        let took = take_class(&class, &mut slot, &mut taken, &mut over, &mut over_stamp, &mut stamp, &mut cnt);
        classes += 1;
        if class.len() > 1 {
            tied += class.len();
        }
        let _ = before;
        left_out += class.len() - took;
        i = j;
    }
    res.classes = Some(classes);
    res.tied = Some(tied);
    res.left_out = Some(left_out);
    say(&p.clock, &format!("selection: {} taken, work {}", taken.len(), p.work));
    drop(order);
    drop(cands);
    // columns: a literal in one taken group with its neighbours in one other
    let mut cols = Sets::new();
    let mut col_support: Vec<u64> = Vec::new();
    {
        let mut m: Vec<Lit> = Vec::new();
        for x in 2..n as Lit {
            let s = slot[x as usize];
            if s[0] == NONE || s[1] != NONE {
                continue;
            }
            let own = &taken[s[0] as usize];
            m.clear();
            m.push(x);
            let nb = ex.of(x);
            for &y in nb {
                let sy = slot[y as usize];
                if sy[0] != NONE && sy[1] == NONE && own.binary_search(&y).is_err() {
                    m.push(y);
                }
            }
            if p.clock.tick(nb.len() as u64 + 1) || p.charge(nb.len() as u64 + 1) {
                res.limit("selection");
                return None;
            }
            if m.len() < 2 || m.len() > MAX_CLAUSE_READ {
                continue;
            }
            m.sort_unstable();
            if let Some(&c) = cols.find(&m).as_ref() {
                col_support[c as usize] += 1;
                continue;
            }
            if cl.test(&m, ex, &mut p.clock).is_some() {
                let (c, new) = cols.intern(&m);
                if new {
                    col_support.push(0);
                    p.charge((m.len() as u64).pow(2) / 2 + 1);
                }
                col_support[c as usize] += 1;
            }
            if p.clock.out {
                res.limit("selection");
                return None;
            }
        }
    }
    let kcol: Vec<u64> = (0..cols.len() as u32).map(|i| set_key(cols.get(i), &col)).collect();
    let mut corder: Vec<u32> = (0..cols.len() as u32).collect();
    corder.sort_unstable_by(|&x, &y| {
        let (gx, gy) = (cols.get(x), cols.get(y));
        gy.len()
            .cmp(&gx.len())
            .then(col_support[y as usize].cmp(&col_support[x as usize]))
            .then(kcol[x as usize].cmp(&kcol[y as usize]))
            .then(gx.cmp(gy))
    });
    let mut ncols = 0usize;
    let mut i = 0usize;
    while i < corder.len() {
        let id = corder[i];
        let same = |j: u32| {
            cols.get(j).len() == cols.get(id).len()
                && col_support[j as usize] == col_support[id as usize]
                && kcol[j as usize] == kcol[id as usize]
        };
        let mut j = i + 1;
        while j < corder.len() && same(corder[j]) {
            j += 1;
        }
        let class: Vec<Vec<Lit>> = corder[i..j].iter().map(|&c| cols.get(c).to_vec()).collect();
        let size: u64 = class.iter().map(|g| g.len() as u64 + 1).sum();
        if p.charge(2 * size) {
            res.limit("selection");
            return None;
        }
        let took = take_class(&class, &mut slot, &mut taken, &mut over, &mut over_stamp, &mut stamp, &mut cnt);
        ncols += took;
        if class.len() > 1 {
            tied += class.len();
        }
        left_out += class.len() - took;
        i = j;
    }
    res.tied = Some(tied);
    res.left_out = Some(left_out);
    drop(cols);
    drop(cl);
    res.selected = Some(taken.len());
    res.columns = Some(ncols);
    say(&p.clock, &format!("columns: {ncols}, work {}", p.work));

    // 6: E, the groups cut down to E, components and their two colours
    let mut groups: Vec<Vec<Lit>> = taken.iter().map(|_| Vec::new()).collect();
    for x in 2..n {
        let s = slot[x];
        if s[1] != NONE {
            groups[s[0] as usize].push(x as Lit);
            groups[s[1] as usize].push(x as Lit);
        }
    }
    drop(taken);
    // a group with one literal left only passes that literal on: the identity
    // without the group and without the literal (taken out of its other group
    // too) says the same, given the other group's at-most-one.  Peel such
    // groups until none is left (the 2-core of the graph of groups).
    let ng = groups.len();
    let mut in_e = vec![false; n];
    for g in &groups {
        for &x in g {
            in_e[x as usize] = true;
        }
    }
    let mut left: Vec<u32> = groups.iter().map(|g| g.len() as u32).collect();
    let mut queue: Vec<u32> = (0..ng as u32).filter(|&g| left[g as usize] == 1).collect();
    let mut peeled = 0usize;
    while let Some(g) = queue.pop() {
        let g = g as usize;
        if left[g] != 1 {
            continue;
        }
        let x = *groups[g].iter().find(|&&x| in_e[x as usize]).unwrap();
        in_e[x as usize] = false;
        peeled += 1;
        left[g] = 0;
        let s = slot[x as usize];
        let other = if s[0] as usize == g { s[1] } else { s[0] } as usize;
        left[other] -= 1;
        if left[other] == 1 {
            queue.push(other as u32);
        }
        if p.clock.tick(groups[g].len() as u64 + 1) || p.charge(groups[g].len() as u64 + 1) {
            res.limit("components");
            return None;
        }
    }
    for g in groups.iter_mut() {
        g.retain(|&x| in_e[x as usize]);
    }
    drop(in_e);
    drop(left);
    res.peeled = Some(peeled);
    let mut colour: Vec<i8> = vec![-1; ng];
    let mut comps: Vec<Comp> = Vec::new();
    let (mut small, mut odd, mut small_lits, mut odd_lits) = (0usize, 0usize, 0usize, 0usize);
    let mut stack: Vec<u32> = Vec::new();
    for s0 in 0..ng {
        if groups[s0].is_empty() || colour[s0] != -1 {
            continue;
        }
        colour[s0] = 0;
        stack.clear();
        stack.push(s0 as u32);
        let mut members: Vec<u32> = vec![s0 as u32];
        let mut is_odd = false;
        while let Some(i) = stack.pop() {
            let i = i as usize;
            for &x in &groups[i] {
                let s = slot[x as usize];
                let j = if s[0] as usize == i { s[1] } else { s[0] } as usize;
                if colour[j] == -1 {
                    colour[j] = 1 - colour[i];
                    stack.push(j as u32);
                    members.push(j as u32);
                } else if colour[j] == colour[i] {
                    is_odd = true;
                }
            }
            if p.clock.tick(groups[i].len() as u64 + 1) || p.charge(groups[i].len() as u64 + 1) {
                res.limit("components");
                return None;
            }
        }
        let lits: usize = members.iter().map(|&g| groups[g as usize].len()).sum::<usize>() / 2;
        if is_odd {
            odd += 1;
            odd_lits += lits;
            continue;
        }
        let mut a: Vec<u32> = members.iter().copied().filter(|&g| colour[g as usize] == 0).collect();
        let mut b: Vec<u32> = members.iter().copied().filter(|&g| colour[g as usize] == 1).collect();
        if a.len() < 2 || b.len() < 2 {
            small += 1;
            small_lits += lits;
            continue;
        }
        // A is the side with more groups; on a tie, the side whose groups, by size and key,
        // come first; when the two sides look alike that way, the side of the group with the
        // smallest literal (the labels A and B then mean nothing: the identity is the same)
        let gkey = |g: u32| (groups[g as usize].len(), set_key(&groups[g as usize], &col));
        let profile = |side: &Vec<u32>| {
            let mut v: Vec<(usize, u64)> = side.iter().map(|&g| gkey(g)).collect();
            v.sort_unstable();
            v
        };
        let first = |side: &Vec<u32>| side.iter().map(|&g| groups[g as usize][0]).min().unwrap();
        let (pa, pb) = (profile(&a), profile(&b));
        if b.len() > a.len() || (b.len() == a.len() && (pb > pa || (pb == pa && first(&b) < first(&a)))) {
            std::mem::swap(&mut a, &mut b);
        }
        a.sort_unstable_by_key(|&g| (gkey(g), groups[g as usize][0]));
        b.sort_unstable_by_key(|&g| (gkey(g), groups[g as usize][0]));
        let e: usize = a.iter().map(|&g| groups[g as usize].len()).sum();
        let wide = 2 * e >= 3 * (a.len() + b.len());
        comps.push(Comp { a, b, e, fixed_a: 0, fixed_b: 0, contradiction: false, wide });
    }
    res.small = Some(small);
    res.odd = Some(odd);
    res.small_literals = Some(small_lits);
    res.odd_literals = Some(odd_lits);
    res.e_literals = Some(comps.iter().map(|c| c.e).sum());
    say(&p.clock, &format!("components: {}, work {}", comps.len(), p.work));

    // 7: every group a clique again, and its indicator at the root
    let mut fixed = vec![false; ng];
    for c in comps.iter_mut() {
        for side in 0..2 {
            let gs = if side == 0 { &c.a } else { &c.b };
            let mut nfixed = 0;
            for &g in gs {
                let gl = &groups[g as usize];
                let mut cost = 0u64;
                for i in 0..gl.len() {
                    for j in i + 1..gl.len() {
                        assert!(ex.has(gl[i], gl[j]), "internal error: a group is not a clique");
                    }
                    cost += (gl.len() - i) as u64;
                }
                if p.clock.tick(cost + 1) || p.charge(cost + 1 + gl.len() as u64) {
                    res.limit("fixed");
                    return None;
                }
                if !c.wide {
                    continue; // only the wide components are tested at the root
                }
                match p.all_false_fails(gl) {
                    None => {
                        res.limit("fixed");
                        return None;
                    }
                    Some(f) => {
                        fixed[g as usize] = f;
                        nfixed += f as usize;
                    }
                }
            }
            if side == 0 {
                c.fixed_a = nfixed;
            } else {
                c.fixed_b = nfixed;
            }
        }
        // the identity against what is fixed: [fa, |A|] and [fb, |B|] must meet
        let (fa, fb) = (c.fixed_a, c.fixed_b);
        c.contradiction = fa.max(fb) > c.a.len().min(c.b.len());
        // every literal of E in one group of each side
        let mut seen_a = 0usize;
        for &g in &c.a {
            for &x in &groups[g as usize] {
                let s = slot[x as usize];
                let other = if s[0] == g { s[1] } else { s[0] };
                assert!(colour[other as usize] != colour[g as usize], "internal error: a literal in two groups of one side");
                seen_a += 1;
            }
        }
        assert_eq!(seen_a, c.e);
        let e_b: usize = c.b.iter().map(|&g| groups[g as usize].len()).sum();
        assert_eq!(e_b, c.e, "internal error: the two sides do not hold the same literals");
    }
    let ckey = |c: &Comp| -> u64 {
        c.a.iter().chain(&c.b).fold(0u64, |h, &g| h.wrapping_add(mix64(set_key(&groups[g as usize], &col))))
    };
    comps.sort_by(|x, y| {
        y.wide
            .cmp(&x.wide)
            .then(y.e.cmp(&x.e))
            .then((y.a.len() + y.b.len()).cmp(&(x.a.len() + x.b.len())))
            .then(ckey(x).cmp(&ckey(y)))
    });
    let is_free = |c: &Comp| c.fixed_a + c.fixed_b < c.a.len() + c.b.len();
    let wide: Vec<&Comp> = comps.iter().filter(|c| c.wide).collect();
    let wide_free = wide.iter().filter(|c| is_free(c)).count();
    res.wide = Some(wide.len());
    res.wide_free = Some(wide_free);
    res.wide_groups = Some(wide.iter().map(|c| c.a.len() + c.b.len()).sum());
    res.wide_literals = Some(wide.iter().map(|c| c.e).sum());
    res.wide_fixed = Some(wide.iter().map(|c| c.fixed_a + c.fixed_b).sum());
    res.wide_contradictions = Some(wide.iter().filter(|c| c.contradiction).count());
    res.components = Some(comps.len());
    res.groups = Some(comps.iter().map(|c| c.a.len() + c.b.len()).sum());
    let sizes = |gs: &Vec<u32>| {
        let lo = gs.iter().map(|&g| groups[g as usize].len()).min().unwrap_or(0);
        let hi = gs.iter().map(|&g| groups[g as usize].len()).max().unwrap_or(0);
        format!("{lo}-{hi}")
    };
    let text: Vec<String> = comps
        .iter()
        .take(MAX_LISTED)
        .map(|c| {
            format!(
                "{}x{}:{}:a={}:b={}:fix={}+{}:{}",
                c.a.len(),
                c.b.len(),
                c.e,
                sizes(&c.a),
                sizes(&c.b),
                c.fixed_a,
                c.fixed_b,
                if c.wide { "wide" } else { "narrow" }
            )
        })
        .collect();
    if !text.is_empty() {
        res.comp = Some(text.join(","));
        res.largest = Some(text[0].clone());
    }
    res.status = if wide_free > 0 {
        "found"
    } else if !wide.is_empty() {
        "fixed"
    } else if !comps.is_empty() {
        "narrow"
    } else {
        "none"
    };
    res.group_work = Some(p.work - work0);
    let root = p.trail[..p.root].to_vec();
    Some(Found { groups, fixed, comps, root })
}

// ------------------------------------------------------------------ output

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

fn result_line(res: &Res, seconds: f64, read_seconds: Option<f64>) -> String {
    let mut s = format!("c twosplits status={}", res.status);
    let mut add = |k: &str, v: Option<String>| {
        if let Some(v) = v {
            s.push_str(&format!(" {k}={v}"));
        }
    };
    let u = |v: Option<usize>| v.map(|v| v.to_string());
    let w = |v: Option<u64>| v.map(|v| v.to_string());
    add("where", (!res.place.is_empty()).then(|| res.place.to_string()));
    add("wide", u(res.wide));
    add("wide_free", u(res.wide_free));
    add("wide_groups", u(res.wide_groups));
    add("wide_literals", u(res.wide_literals));
    add("wide_fixed", u(res.wide_fixed));
    add("wide_contradictions", u(res.wide_contradictions));
    add("components", u(res.components));
    add("groups", u(res.groups));
    add("literals", u(res.e_literals));
    add("peeled", u(res.peeled));
    add("small", u(res.small));
    add("small_literals", u(res.small_literals));
    add("odd", u(res.odd));
    add("odd_literals", u(res.odd_literals));
    add("largest", res.largest.clone());
    add("vars", u(res.vars));
    add("clauses", u(res.clauses));
    add("root_units", u(res.root_units));
    add("rounds", u(res.rounds));
    add("failed", u(res.failed));
    add("exclusions", w(res.exclusions));
    add("direct", w(res.direct));
    add("read_clauses", w(res.read_clauses));
    add("long_skipped", w(res.long_skipped));
    add("no_pair", w(res.no_pair));
    add("cliques", u(res.cliques));
    add("guard_split", u(res.guard_split));
    add("trace_split", u(res.trace_split));
    add("other_split", u(res.other_split));
    add("unsplit", u(res.unsplit));
    add("candidates", u(res.candidates));
    add("unions", u(res.unions));
    add("plus_one", u(res.plus_one));
    add("selected", u(res.selected));
    add("columns", u(res.columns));
    add("written_components", u(res.written_components));
    add("written_vars", u(res.written_vars));
    add("written_clauses", u(res.written_clauses));
    add("write_skipped", u(res.write_skipped));
    add("tied_splits", u(res.tied_splits));
    add("classes", u(res.classes));
    add("tied", u(res.tied));
    add("left_out", u(res.left_out));
    add("relation", res.relation.map(|r| r.to_string()));
    add("gate", res.gate.clone());
    add("depth", u(res.depth));
    add("min_len", u(res.min_len));
    add("probes", w(res.probes));
    add("max_probe", w(res.max_probe));
    add("capped", w(res.capped));
    add("read_work", w(res.read_work));
    add("load_work", w(res.load_work));
    add("scan_work", w(res.scan_work));
    add("long_clauses", u(res.long_clauses));
    add("long_slots", w(res.long_slots));
    add("read_slots", w(res.read_slots));
    add("load_seconds", res.load_seconds.map(|v| format!("{v:.2}")));
    add("scan_seconds", res.scan_seconds.map(|v| format!("{v:.2}")));
    add("probe_seconds", res.probe_seconds.map(|v| format!("{v:.2}")));
    add("probe_work", w(res.probe_work));
    add("group_work", w(res.group_work));
    add("work", w(res.work));
    add("budget", w(res.budget));
    add("visits", w(res.visits));
    add("seconds", Some(format!("{seconds:.1}")));
    add("read_seconds", read_seconds.map(|v| format!("{v:.1}")));
    add("peak_mb", Some(peak_mb().to_string()));
    add("comp", res.comp.clone());
    s
}

fn dump_text(found: &Found) -> String {
    let mut t = String::new();
    for (i, c) in found.comps.iter().enumerate() {
        t.push_str(&format!(
            "component {} p={} q={} literals={} fixed_a={} fixed_b={} contradiction={} wide={}\n",
            i,
            c.a.len(),
            c.b.len(),
            c.e,
            c.fixed_a,
            c.fixed_b,
            c.contradiction as u8,
            c.wide as u8
        ));
        for (side, gs) in [("A", &c.a), ("B", &c.b)] {
            for &g in gs {
                t.push_str(side);
                t.push_str(if found.fixed[g as usize] { " fixed" } else { " free" });
                for &x in &found.groups[g as usize] {
                    t.push_str(&format!(" {}", dimacs(x)));
                }
                t.push('\n');
            }
        }
    }
    // the literals true at the root, so that a check can tell which literals were open
    t.push_str(&format!("root {}", found.root.len()));
    for &x in &found.root {
        t.push_str(&format!(" {}", dimacs(x)));
    }
    t.push('\n');
    t
}

/// Clauses of a totalizer over `lits` (both directions, as
/// log/weighgeneral-2026-12-24/balance.py): out[k-1] is true exactly when at
/// least k of lits are true.  Clauses are appended to `cls`, each ended by 0.
fn totalizer(lits: &[i64], top: &mut i64, cls: &mut Vec<i64>, count: &mut usize) -> Vec<i64> {
    if lits.len() == 1 {
        return vec![lits[0]];
    }
    let mid = lits.len() / 2;
    let a = totalizer(&lits[..mid], top, cls, count);
    let b = totalizer(&lits[mid..], top, cls, count);
    let (p, q) = (a.len(), b.len());
    let out: Vec<i64> = (0..p + q)
        .map(|_| {
            *top += 1;
            *top
        })
        .collect();
    for i in 0..=p {
        for j in 0..=q {
            if i + j >= 1 {
                if i > 0 {
                    cls.push(-a[i - 1]);
                }
                if j > 0 {
                    cls.push(-b[j - 1]);
                }
                cls.push(out[i + j - 1]);
                cls.push(0);
                *count += 1;
            }
            if i + j + 1 <= p + q {
                if i < p {
                    cls.push(a[i]);
                }
                if j < q {
                    cls.push(b[j]);
                }
                cls.push(-out[i + j]);
                cls.push(0);
                *count += 1;
            }
        }
    }
    out
}

/// The clauses --write adds, and the new top variable.  Components whose
/// indicators are all fixed, or with more than MAX_TOTALIZER_INPUTS groups,
/// are left out (the second are counted in `skipped`).
fn added_clauses(found: &Found, nv: usize, res: &mut Res) -> (Vec<i64>, usize, i64) {
    let mut top = nv as i64;
    let mut cls: Vec<i64> = Vec::new();
    let mut count = 0usize;
    let (mut written, mut skipped) = (0usize, 0usize);
    for c in &found.comps {
        if !c.wide || c.fixed_a + c.fixed_b == c.a.len() + c.b.len() {
            continue;
        }
        if c.a.len() + c.b.len() > MAX_TOTALIZER_INPUTS {
            skipped += 1;
            continue;
        }
        written += 1;
        let mut ind = |g: u32, cls: &mut Vec<i64>, count: &mut usize| -> i64 {
            top += 1;
            let a = top;
            cls.push(-a);
            for &x in &found.groups[g as usize] {
                cls.push(dimacs(x));
            }
            cls.push(0);
            *count += 1;
            for &x in &found.groups[g as usize] {
                cls.push(a);
                cls.push(-dimacs(x));
                cls.push(0);
                *count += 1;
            }
            a
        };
        let mut lits: Vec<i64> = Vec::new();
        for &g in &c.a {
            lits.push(ind(g, &mut cls, &mut count));
        }
        for &g in &c.b {
            let a = ind(g, &mut cls, &mut count);
            lits.push(-a);
        }
        let q = c.b.len();
        let out = totalizer(&lits, &mut top, &mut cls, &mut count);
        cls.push(out[q - 1]); // at least q
        cls.push(0);
        count += 1;
        if q < out.len() {
            cls.push(-out[q]); // not q + 1
            cls.push(0);
            count += 1;
        }
    }
    res.written_components = Some(written);
    res.write_skipped = Some(skipped);
    res.written_vars = Some((top as usize).saturating_sub(nv));
    res.written_clauses = Some(count);
    (cls, count, top)
}

fn write_cnf(path: &str, src: &str, n_clauses: usize, cls: &[i64], count: usize, top: i64) -> Result<(), String> {
    let (reader, child) = open_text(src)?;
    let mut rd = BufReader::with_capacity(1 << 20, reader);
    let f = File::create(path).map_err(|e| format!("{path}: {e}"))?;
    let mut w = BufWriter::with_capacity(1 << 20, f);
    let err = |e: std::io::Error| format!("{path}: {e}");
    writeln!(w, "p cnf {} {}", top, n_clauses + count).map_err(err)?;
    let mut line = Vec::new();
    loop {
        line.clear();
        let n = rd.read_until(b'\n', &mut line).map_err(|e| format!("{src}: {e}"))?;
        if n == 0 {
            break;
        }
        let first = line.iter().copied().find(|c| !c.is_ascii_whitespace());
        match first {
            None | Some(b'c') | Some(b'%') | Some(b'p') => continue,
            _ => {}
        }
        w.write_all(&line).map_err(err)?;
        if line.last() != Some(&b'\n') {
            w.write_all(b"\n").map_err(err)?;
        }
    }
    if let Some(mut c) = child {
        let st = c.wait().map_err(|e| format!("xz: {e}"))?;
        if !st.success() {
            return Err(format!("{src}: xz failed ({st})"));
        }
    }
    let mut buf = String::new();
    for &x in cls {
        if x == 0 {
            buf.push_str("0\n");
            w.write_all(buf.as_bytes()).map_err(err)?;
            buf.clear();
        } else {
            buf.push_str(&x.to_string());
            buf.push(' ');
        }
    }
    w.flush().map_err(err)?;
    Ok(())
}

impl Default for Opts {
    fn default() -> Opts {
        Opts {
            mode: Mode::Big,
            cap: DEFAULT_CAP,
            rounds: 1,
            colour_rounds: DEFAULT_COLOUR_ROUNDS,
            min_len: 6,
            per_slot: DEFAULT_PER_SLOT,
            depth: 0,
            max_budget: DEFAULT_MAX_BUDGET,
        }
    }
}

fn run(path: &str, seconds: f64, start: Instant, opt: &Opts, budget: u64) -> Result<(Res, Option<f64>, Option<Found>, usize, usize), String> {
    let mut res = Res::default();
    let mut clock = Clock::new(start, seconds);
    let f = match read_cnf(path, &mut clock) {
        Ok(f) => f,
        Err(NoFormula::Limit) => {
            res.limit("reading");
            return Ok((res, None, None, 0, 0));
        }
        Err(NoFormula::Bad(e)) => return Err(e),
    };
    res.vars = Some(f.nv);
    res.clauses = Some(f.n_clauses);
    res.read_work = Some(clock.ops);
    res.relation = Some(opt.mode.name());
    res.budget = Some(budget);
    res.depth = Some(opt.depth);
    res.min_len = Some(opt.min_len.max(3));
    let (nv, ncl) = (f.nv, f.n_clauses);
    let read_seconds = start.elapsed().as_secs_f64();
    let mut p = Prop::new(f, clock, budget);
    res.load_work = Some(p.load);
    res.load_seconds = Some(start.elapsed().as_secs_f64());
    res.long_clauses = Some(p.long.len());
    res.long_slots = Some(p.long_size);
    let ex = exclusions(&mut p, opt, &mut res);
    res.probe_work = Some(p.work);
    res.scan_work = Some(p.scan);
    res.probe_seconds = Some(start.elapsed().as_secs_f64());
    let found = match ex {
        Some((ex, extra)) => groups_and_components(&mut p, &ex, &extra, &mut res, opt),
        None => None,
    };
    // A reading that ends early with nothing found (no clause read, no exclusion, no
    // clique, no candidate) gives what a reading to the end with nothing found gives:
    // no component, and the root literals (so --dump and --write act alike in both).
    let found = match found {
        None if res.status == "none" => Some(Found { groups: Vec::new(), fixed: Vec::new(), comps: Vec::new(), root: p.trail[..p.root].to_vec() }),
        f => f,
    };
    if res.status == "none" {
        res.zero_counts();
    }
    res.work = Some(p.work);
    res.visits = Some(p.visits);
    Ok((res, Some(read_seconds), found, nv, ncl))
}

fn same_file(a: &str, b: &str) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (std::fs::metadata(a), std::fs::metadata(b)) {
        (Ok(x), Ok(y)) => x.dev() == y.dev() && x.ino() == y.ino(),
        _ => false,
    }
}

fn main() {
    let start = Instant::now();
    let usage = "usage: two-splits2 FILE [--seconds N] [--write OUT.cnf] [--dump OUT.txt] [--relation direct|big|up] [--cap UNITS] [--rounds N] [--budget UNITS] [--colours N] [--min-len N] [--per-slot UNITS] [--max-budget UNITS] [--depth N]";
    let mut opt = Opts::default();
    let mut budget = DEFAULT_BUDGET;
    let mut file: Option<String> = None;
    let mut seconds = 3600.0f64;
    let mut dump: Option<String> = None;
    let mut write: Option<String> = None;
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
            "--write" => write = Some(need("--write")),
            "--relation" => {
                opt.mode = match need("--relation").as_str() {
                    "direct" => Mode::Direct,
                    "big" => Mode::Big,
                    "up" => Mode::Up,
                    other => {
                        eprintln!("--relation {other}: direct, big or up\n{usage}");
                        std::process::exit(2);
                    }
                }
            }
            "--cap" | "--rounds" | "--budget" | "--colours" | "--min-len" | "--per-slot" | "--depth" | "--max-budget" => {
                let v: u64 = need(&key).parse().unwrap_or_else(|_| {
                    eprintln!("{key} needs a whole number\n{usage}");
                    std::process::exit(2);
                });
                match key.as_str() {
                    "--cap" => opt.cap = v,
                    "--rounds" => opt.rounds = v as usize,
                    "--budget" => budget = v,
                    "--min-len" => opt.min_len = v as usize,
                    "--per-slot" => opt.per_slot = v,
                    "--depth" => opt.depth = v as usize,
                    "--max-budget" => opt.max_budget = v,
                    _ => opt.colour_rounds = v as usize,
                }
            }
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
    for out in [&dump, &write].into_iter().flatten() {
        if same_file(out, &file) {
            eprintln!("two-splits: {out} names the formula itself");
            std::process::exit(2);
        }
    }
    let (mut res, read_seconds, found, nv, ncl) = match run(&file, seconds, start, &opt, budget) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("two-splits: {e}");
            std::process::exit(2);
        }
    };
    if let Some(found) = &found {
        if let Some(path) = &dump {
            if let Err(e) = std::fs::write(path, dump_text(found)) {
                eprintln!("two-splits: {path}: {e}");
                std::process::exit(2);
            }
        }
        if let Some(path) = &write {
            let (cls, count, top) = added_clauses(found, nv, &mut res);
            if let Err(e) = write_cnf(path, &file, ncl, &cls, count, top) {
                eprintln!("two-splits: {e}");
                std::process::exit(2);
            }
        }
    }
    println!("{}", result_line(&res, start.elapsed().as_secs_f64(), read_seconds));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn analyse_with(text: &str, opt: &Opts) -> (Res, Option<Found>) {
        let mut clock = Clock::new(Instant::now(), 600.0);
        let f = parse_dimacs(text.as_bytes(), &mut clock).ok().unwrap();
        let mut res = Res::default();
        let mut p = Prop::new(f, clock, 0);
        let ex = exclusions(&mut p, opt, &mut res);
        let found = ex.and_then(|(ex, extra)| groups_and_components(&mut p, &ex, &extra, &mut res, opt));
        (res, found)
    }

    fn analyse_text(text: &str) -> (Res, Option<Found>) {
        analyse_with(text, &Opts::default())
    }

    fn cnf(nv: usize, clauses: &[Vec<i64>]) -> String {
        let mut t = format!("p cnf {nv} {}\n", clauses.len());
        for c in clauses {
            for l in c {
                t.push_str(&format!("{l} "));
            }
            t.push_str("0\n");
        }
        t
    }

    /// A weighing-like toy: k balls, pair (l, r) for l != r ("l on the left
    /// opposite r"), at most one pair a ball (written pairwise), and for every
    /// ball two readers: "b is on the left" and "b is on the right", each with
    /// (-reader v the ball's pairs) and (-reader v -p) for the pairs on the
    /// other pan, and "one of the two readers" for some balls.
    fn weighing_toy(k: usize, forced: usize) -> (usize, Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let pv = |l: usize, r: usize| (l * k + r + 1) as i64;
        let mut cls: Vec<Vec<i64>> = Vec::new();
        for b in 0..k {
            cls.push(vec![-pv(b, b)]);
        }
        for b in 0..k {
            let mut cross: Vec<i64> = Vec::new();
            for o in 0..k {
                if o != b {
                    cross.push(pv(b, o));
                    cross.push(pv(o, b));
                }
            }
            for i in 0..cross.len() {
                for j in i + 1..cross.len() {
                    cls.push(vec![-cross[i], -cross[j]]);
                }
            }
        }
        let base = (k * k) as i64;
        let mut ports: Vec<Vec<i64>> = Vec::new();
        for b in 0..k {
            let left: Vec<i64> = (0..k).filter(|&o| o != b).map(|o| pv(b, o)).collect();
            let right: Vec<i64> = (0..k).filter(|&o| o != b).map(|o| pv(o, b)).collect();
            let (tl, tr) = (base + 2 * b as i64 + 1, base + 2 * b as i64 + 2);
            let mut c: Vec<i64> = vec![-tl];
            c.extend(&left);
            c.extend(&right);
            cls.push(c);
            let mut c: Vec<i64> = vec![-tr];
            c.extend(&left);
            c.extend(&right);
            cls.push(c);
            for &x in &right {
                cls.push(vec![-tl, -x]);
            }
            for &x in &left {
                cls.push(vec![-tr, -x]);
            }
            if b < forced {
                cls.push(vec![tl, tr]);
            }
            ports.push(left);
            ports.push(right);
        }
        (k * k + 2 * k, cls, ports)
    }

    #[test]
    fn the_ports_of_a_weighing_toy() {
        for k in [4usize, 5, 7] {
            let (nv, cls, ports) = weighing_toy(k, k);
            let (res, found) = analyse_text(&cnf(nv, &cls));
            let found = found.expect("a structure");
            assert_eq!(res.status, "found", "k={k}");
            assert_eq!(found.comps.len(), 1, "k={k}");
            let c = &found.comps[0];
            assert_eq!((c.a.len(), c.b.len(), c.e), (k, k, k * (k - 1)), "k={k}");
            let mut got: Vec<Vec<i64>> = c.a.iter().chain(&c.b).map(|&g| found.groups[g as usize].iter().map(|&x| dimacs(x)).collect()).collect();
            let mut want: Vec<Vec<i64>> = ports.iter().map(|p| {
                let mut p = p.clone();
                p.sort_by_key(|&x| lit_of(x));
                p
            }).collect();
            got.sort();
            want.sort();
            assert_eq!(got, want, "k={k}");
            // the sides are the left ports and the right ports
            let side_of = |g: u32| ports.iter().position(|p| {
                let mut p = p.clone();
                p.sort_by_key(|&x| lit_of(x));
                p == found.groups[g as usize].iter().map(|&x| dimacs(x)).collect::<Vec<_>>()
            }).unwrap() % 2;
            let sa: Vec<usize> = c.a.iter().map(|&g| side_of(g)).collect();
            let sb: Vec<usize> = c.b.iter().map(|&g| side_of(g)).collect();
            assert!(sa.iter().all(|&s| s == sa[0]) && sb.iter().all(|&s| s == sb[0]) && sa[0] != sb[0]);
            assert_eq!(c.fixed_a + c.fixed_b, 0);
        }
    }

    #[test]
    fn a_grid_of_rows_and_columns() {
        // rows: exactly one (clause and pairs); columns: at most one (pairs only).
        // 4 rows and 6 columns: the rows' indicators are fixed, the columns' are free.
        let (r, c) = (4usize, 6usize);
        let v = |i: usize, j: usize| (i * c + j + 1) as i64;
        let mut cls: Vec<Vec<i64>> = Vec::new();
        for i in 0..r {
            cls.push((0..c).map(|j| v(i, j)).collect());
            for j in 0..c {
                for k in j + 1..c {
                    cls.push(vec![-v(i, j), -v(i, k)]);
                }
            }
        }
        for j in 0..c {
            for i in 0..r {
                for k in i + 1..r {
                    cls.push(vec![-v(i, j), -v(k, j)]);
                }
            }
        }
        let (res, found) = analyse_text(&cnf(r * c, &cls));
        let found = found.unwrap();
        assert_eq!(res.status, "found");
        assert_eq!(found.comps.len(), 1);
        let comp = &found.comps[0];
        assert_eq!((comp.a.len(), comp.b.len(), comp.e), (c, r, r * c));
        assert_eq!((comp.fixed_a, comp.fixed_b), (0, r));
        assert!(!comp.contradiction);
    }

    #[test]
    fn a_mutilated_board_is_a_contradiction() {
        // perfect matchings of a 4x4 board without two opposite corners: every
        // square in exactly one domino (clause and pairs).  Black and white
        // squares are the two sides: 7 against 7 after removing two of one colour
        // is 6 against 8.
        let (h, w) = (4usize, 4usize);
        let gone = |i: usize, j: usize| (i, j) == (0, 0) || (i, j) == (h - 1, w - 1);
        let mut edges: Vec<((usize, usize), (usize, usize))> = Vec::new();
        for i in 0..h {
            for j in 0..w {
                if gone(i, j) {
                    continue;
                }
                if i + 1 < h && !gone(i + 1, j) {
                    edges.push(((i, j), (i + 1, j)));
                }
                if j + 1 < w && !gone(i, j + 1) {
                    edges.push(((i, j), (i, j + 1)));
                }
            }
        }
        let mut cls: Vec<Vec<i64>> = Vec::new();
        for i in 0..h {
            for j in 0..w {
                if gone(i, j) {
                    continue;
                }
                let star: Vec<i64> = edges.iter().enumerate().filter(|(_, e)| e.0 == (i, j) || e.1 == (i, j)).map(|(k, _)| k as i64 + 1).collect();
                cls.push(star.clone());
                for a in 0..star.len() {
                    for b in a + 1..star.len() {
                        cls.push(vec![-star[a], -star[b]]);
                    }
                }
            }
        }
        // the squares' clauses have at most four literals: under the defaults (clauses of
        // six or more are read) nothing is read
        assert_eq!(analyse_text(&cnf(edges.len(), &cls)).0.status, "none");
        let (res, found) = analyse_with(&cnf(edges.len(), &cls), &Opts { min_len: 3, ..Opts::default() });
        if res.status == "root-conflict" {
            return; // failed literals already refute it: also right
        }
        let found = found.unwrap();
        assert_eq!(res.wide_contradictions, Some(1), "{}", result_line(&res, 0.0, None));
        assert!(found.comps[0].contradiction);
    }

    #[test]
    fn totalizer_counts() {
        // every input assignment of up to 7 literals: with the outputs set by
        // propagation the clauses hold exactly for the right count
        for n in 1..=7usize {
            let lits: Vec<i64> = (1..=n as i64).collect();
            let mut top = n as i64;
            let mut cls = Vec::new();
            let mut count = 0;
            let out = totalizer(&lits, &mut top, &mut cls, &mut count);
            assert_eq!(out.len(), n);
            let clauses: Vec<Vec<i64>> = cls.split(|&x| x == 0).filter(|c| !c.is_empty()).map(|c| c.to_vec()).collect();
            assert_eq!(clauses.len(), count);
            for mask in 0..1u32 << n {
                let k = mask.count_ones() as usize;
                for want in 0..=n {
                    // inputs fixed, "at least want and not want + 1": satisfiable iff k == want
                    let mut text = String::new();
                    for (i, &l) in lits.iter().enumerate() {
                        text.push_str(&format!("{} 0\n", if mask >> i & 1 == 1 { l } else { -l }));
                    }
                    for c in &clauses {
                        for l in c {
                            text.push_str(&format!("{l} "));
                        }
                        text.push_str("0\n");
                    }
                    if want >= 1 {
                        text.push_str(&format!("{} 0\n", out[want - 1]));
                    }
                    if want < n {
                        text.push_str(&format!("{} 0\n", -out[want]));
                    }
                    let mut clock = Clock::new(Instant::now(), 600.0);
                    let f = parse_dimacs(format!("p cnf {top} 1\n{text}").as_bytes(), &mut clock).ok().unwrap();
                    let p = Prop::new(f, clock, 0);
                    // with the inputs fixed the totalizer propagates every output
                    assert_eq!(p.ok, k == want, "n={n} mask={mask} want={want}");
                }
            }
        }
    }

    #[test]
    fn written_clauses_keep_models() {
        // the weighing toy with no forced readers has models; the written
        // formula must keep one (checked by a small search on the toy)
        let (nv, cls, _) = weighing_toy(4, 0);
        let (mut res, found) = analyse_text(&cnf(nv, &cls));
        let found = found.unwrap();
        let (add, count, top) = added_clauses(&found, nv, &mut res);
        assert!(count > 0);
        // a model of the toy: pairs (0,1) and (2,3), readers "0 left", "1 right", "2 left", "3 right"
        let pv = |l: usize, r: usize| (l * 4 + r + 1) as i64;
        let base = 16i64;
        let mut model: Vec<i64> = vec![pv(0, 1), pv(2, 3), base + 1, base + 4, base + 5, base + 8];
        // fill in the new variables by propagation and see that no clause fails
        let mut text = String::new();
        for v in 1..=nv as i64 {
            text.push_str(&format!("{} 0\n", if model.contains(&v) { v } else { -v }));
        }
        model.clear();
        for c in &cls {
            for l in c {
                text.push_str(&format!("{l} "));
            }
            text.push_str("0\n");
        }
        for &x in &add {
            if x == 0 {
                text.push_str("0\n");
            } else {
                text.push_str(&format!("{x} "));
            }
        }
        let mut clock = Clock::new(Instant::now(), 600.0);
        let f = parse_dimacs(format!("p cnf {top} 1\n{text}").as_bytes(), &mut clock).ok().unwrap();
        let p = Prop::new(f, clock, 0);
        assert!(p.ok, "the written clauses refuse a model of the toy");
        // and an unbalanced placement (0 left, 1 right, 2 left, 3 left) with pairs (0,1), (2,3) is refused
    }

    #[test]
    fn units_and_root_conflicts() {
        assert_eq!(analyse_text("p cnf 2 3\n1 0\n-1 2 0\n-2 0\n").0.status, "root-conflict");
        assert_eq!(analyse_text("p cnf 3 2\n1 2 3 0\n-1 -2 0\n").0.status, "none");
    }

    fn big() -> Opts {
        Opts { mode: Mode::Big, ..Opts::default() }
    }

    /// The reading with the work counted, as `run` does it after the file is read.
    fn analyse_counted(text: &str, opt: &Opts, budget: u64) -> (Res, Option<Found>, u64) {
        let mut clock = Clock::new(Instant::now(), 600.0);
        let f = parse_dimacs(text.as_bytes(), &mut clock).ok().unwrap();
        let mut res = Res::default();
        let mut p = Prop::new(f, clock, budget);
        let ex = exclusions(&mut p, opt, &mut res);
        let found = ex.and_then(|(ex, extra)| groups_and_components(&mut p, &ex, &extra, &mut res, opt));
        (res, found, p.work)
    }

    /// A fixed pseudo-random sequence (xorshift).
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
        fn shuffle<T>(&mut self, v: &mut [T]) {
            for i in (1..v.len()).rev() {
                let j = self.below(i + 1);
                v.swap(i, j);
            }
        }
    }

    /// A copy with the variables renumbered, the signs of about half of them exchanged,
    /// and the literals of every clause and the clauses put in another order.  Returns
    /// the copy and, by new variable, the old literal it stands for.
    fn renamed(nv: usize, cls: &[Vec<i64>], seed: u64) -> (Vec<Vec<i64>>, Vec<i64>) {
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut perm: Vec<usize> = (1..=nv).collect();
        r.shuffle(&mut perm);
        let sign: Vec<i64> = (0..=nv).map(|_| if r.next() & 1 == 0 { 1 } else { -1 }).collect();
        let mut out: Vec<Vec<i64>> = cls
            .iter()
            .map(|c| {
                let mut d: Vec<i64> = c
                    .iter()
                    .map(|&l| {
                        let v = l.unsigned_abs() as usize;
                        perm[v - 1] as i64 * sign[v] * l.signum()
                    })
                    .collect();
                r.shuffle(&mut d);
                d
            })
            .collect();
        r.shuffle(&mut out);
        let mut back = vec![0i64; nv + 1];
        for v in 1..=nv {
            back[perm[v - 1]] = v as i64 * sign[v];
        }
        (out, back)
    }

    /// The components as sets of groups in the original's literals (the two sides
    /// unordered), each group with its fixed flag; and the root literals.
    fn canon(found: &Found, back: &[i64]) -> (Vec<Vec<Vec<(bool, Vec<i64>)>>>, Vec<i64>) {
        let map = |l: Lit| {
            let x = dimacs(l);
            back[x.unsigned_abs() as usize] * x.signum()
        };
        let mut comps = Vec::new();
        for c in &found.comps {
            let side = |gs: &Vec<u32>| {
                let mut v: Vec<(bool, Vec<i64>)> = gs
                    .iter()
                    .map(|&g| {
                        let mut x: Vec<i64> = found.groups[g as usize].iter().map(|&l| map(l)).collect();
                        x.sort();
                        (found.fixed[g as usize], x)
                    })
                    .collect();
                v.sort();
                v
            };
            let mut pair = vec![side(&c.a), side(&c.b)];
            pair.sort();
            comps.push(pair);
        }
        comps.sort();
        let mut root: Vec<i64> = found.root.iter().map(|&l| map(l)).collect();
        root.sort();
        (comps, root)
    }

    /// Formulas for the copy tests: the weighing toy, the grid, and the toy with a
    /// random part added beside it (two-literal and three-literal clauses).
    fn copy_cases() -> Vec<(usize, Vec<Vec<i64>>)> {
        let mut cases = Vec::new();
        let (nv, cls, _) = weighing_toy(5, 2);
        cases.push((nv, cls.clone()));
        let (r, c) = (4usize, 6usize);
        let v = |i: usize, j: usize| (i * c + j + 1) as i64;
        let mut grid: Vec<Vec<i64>> = Vec::new();
        for i in 0..r {
            grid.push((0..c).map(|j| v(i, j)).collect());
            for j in 0..c {
                for k in j + 1..c {
                    grid.push(vec![-v(i, j), -v(i, k)]);
                }
            }
        }
        for j in 0..c {
            for i in 0..r {
                for k in i + 1..r {
                    grid.push(vec![-v(i, j), -v(k, j)]);
                }
            }
        }
        cases.push((r * c, grid));
        let mut rng = Rng(77);
        let extra = 30usize;
        let mut mixed = cls;
        for _ in 0..60 {
            let k = 2 + rng.below(2);
            let lits: Vec<i64> = (0..k)
                .map(|_| {
                    let x = (nv + 1 + rng.below(extra)) as i64;
                    if rng.next() & 1 == 0 { x } else { -x }
                })
                .collect();
            mixed.push(lits);
        }
        cases.push((nv + extra, mixed));
        cases
    }

    /// Step 2's size test passes over clauses (it acts) and never one that gives a clique
    /// (in test builds every clause it passes over is decomposed anyway, and a clique
    /// there fails the run): long clauses over the literals of small cliques, random
    /// two-literal clauses among them, and guards.
    #[test]
    fn the_size_test_passes_over_only_clauses_without_a_clique() {
        let mut rng = Rng(4242);
        SKIPPED_IN_TESTS.with(|c| c.set(0));
        let mut found_some = 0usize;
        for case in 0..40 {
            let nv = 40usize;
            let mut cls: Vec<Vec<i64>> = Vec::new();
            // a few cliques written pairwise, of 3 to 7 literals
            for _ in 0..4 {
                let k = 3 + rng.below(5);
                let mut lits: Vec<i64> = Vec::new();
                while lits.len() < k {
                    let x = (1 + rng.below(nv)) as i64;
                    let l = if rng.next() & 1 == 0 { x } else { -x };
                    if !lits.iter().any(|&y| y == l || y == -l) {
                        lits.push(l);
                    }
                }
                for i in 0..k {
                    for j in i + 1..k {
                        if rng.below(10) > 0 || case % 2 == 0 {
                            cls.push(vec![-lits[i], -lits[j]]);
                        }
                    }
                }
                // the clique's clause with 0 to 3 guards
                let mut c = lits.clone();
                for _ in 0..rng.below(4) {
                    c.push((1 + rng.below(nv)) as i64);
                }
                c.sort_unstable();
                c.dedup();
                if !c.iter().any(|&y| c.contains(&-y)) {
                    cls.push(c);
                }
            }
            // random long clauses and random two-literal clauses
            for _ in 0..20 {
                let k = 3 + rng.below(6);
                let mut c: Vec<i64> = Vec::new();
                while c.len() < k {
                    let x = (1 + rng.below(nv)) as i64;
                    let l = if rng.next() & 1 == 0 { x } else { -x };
                    if !c.iter().any(|&y| y == l || y == -l) {
                        c.push(l);
                    }
                }
                cls.push(c);
            }
            for _ in 0..30 {
                let a = (1 + rng.below(nv)) as i64;
                let b = (1 + rng.below(nv)) as i64;
                if a != b {
                    cls.push(vec![if rng.next() & 1 == 0 { a } else { -a }, if rng.next() & 1 == 0 { b } else { -b }]);
                }
            }
            for opt in [Opts::default(), Opts { min_len: 3, ..Opts::default() }, Opts { min_len: 4, ..Opts::default() }] {
                let (res, _) = analyse_with(&cnf(nv, &cls), &opt);
                found_some += res.cliques.unwrap_or(0);
            }
        }
        let skipped = SKIPPED_IN_TESTS.with(|c| c.get());
        eprintln!("size test: {skipped} clauses passed over, {found_some} cliques read");
        assert!(skipped > 0, "the size test never acted");
        assert!(found_some > 0, "no clique was read: the test says nothing");
    }

    /// A formula with no clause long enough to read ends early with status none, and
    /// still gives a Found with no component and its root literals (for --dump).
    #[test]
    fn an_early_none_still_gives_the_root() {
        let dir = std::env::temp_dir().join(format!("two-splits2-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("early.cnf");
        std::fs::write(&path, "p cnf 4 4\n1 0\n-1 2 0\n3 4 0\n-3 -4 0\n").unwrap();
        let (res, _, found, _, _) = run(path.to_str().unwrap(), 60.0, Instant::now(), &Opts::default(), 0).unwrap();
        std::fs::remove_file(&path).ok();
        std::fs::remove_dir(&dir).ok();
        assert_eq!(res.status, "none");
        let found = found.expect("an early none gives a Found");
        assert!(found.comps.is_empty());
        let mut root: Vec<i64> = found.root.iter().map(|&l| dimacs(l)).collect();
        root.sort_unstable();
        assert_eq!(root, vec![1, 2]);
        assert!(dump_text(&found).ends_with("root 2 1 2\n") || dump_text(&found).ends_with("root 2 2 1\n"));
    }

    #[test]
    fn a_renamed_copy_reads_the_same() {
        let up = Opts { mode: Mode::Up, min_len: 3, rounds: 0, ..Opts::default() };
        for opt in [Opts::default(), Opts { min_len: 3, ..Opts::default() }, Opts { rounds: 0, ..Opts::default() }, up] {
            for (case, (nv, cls)) in copy_cases().into_iter().enumerate() {
                let (r0, f0, w0) = analyse_counted(&cnf(nv, &cls), &opt, 0);
                let ident: Vec<i64> = (0..=nv as i64).collect();
                let c0 = f0.as_ref().map(|f| canon(f, &ident));
                for seed in 1..=4u64 {
                    let (copy, back) = renamed(nv, &cls, seed);
                    let (r1, f1, w1) = analyse_counted(&cnf(nv, &copy), &opt, 0);
                    let c1 = f1.as_ref().map(|f| canon(f, &back));
                    assert_eq!(r0.status, r1.status, "case {case} seed {seed} {:?}", opt.mode);
                    assert_eq!(c0, c1, "case {case} seed {seed} {:?}", opt.mode);
                    assert_eq!(w0, w1, "case {case} seed {seed}: the work counted differs");
                    assert_eq!(r0.left_out, r1.left_out, "case {case} seed {seed}");
                }
            }
        }
    }

    #[test]
    fn graph_exclusions_are_symmetric() {
        let mut rng = Rng(12345);
        let (mut capped_some, mut capped_none) = (0usize, 0usize);
        for _ in 0..20 {
            let nv = 30usize;
            let mut cls: Vec<Vec<i64>> = Vec::new();
            for _ in 0..90 {
                let k = 2 + rng.below(3);
                let mut c: Vec<i64> = Vec::new();
                while c.len() < k {
                    let x = (1 + rng.below(nv)) as i64;
                    if c.iter().any(|&y: &i64| y.abs() == x) {
                        continue;
                    }
                    c.push(if rng.next() & 1 == 0 { x } else { -x });
                }
                cls.push(c);
            }
            let text = cnf(nv, &cls);
            // with no cap, with caps that some probes meet (the lists are completed from
            // the other side), and with a cap no probe meets (the lists of no cap)
            let mut plain: Option<Vec<Vec<u32>>> = None;
            for cap in [0u64, 1, 3, 8, 1_000_000] {
                let mut clock = Clock::new(Instant::now(), 600.0);
                let f = parse_dimacs(text.as_bytes(), &mut clock).ok().unwrap();
                let mut res = Res::default();
                let mut p = Prop::new(f, clock, 0);
                let got = exclusions(&mut p, &Opts { min_len: 3, cap, ..big() }, &mut res);
                let lists: Option<Vec<Vec<u32>>> = got.map(|(ex, _)| {
                    for x in 2..(2 * nv + 2) as Lit {
                        for &y in ex.of(x) {
                            assert!(ex.of(y).contains(&x), "cap {cap}: {} excludes {} but not back", dimacs(x), dimacs(y));
                        }
                    }
                    (2..(2 * nv + 2) as Lit).map(|x| ex.of(x).to_vec()).collect()
                });
                if cap == 0 {
                    plain = lists;
                } else if res.capped == Some(0) {
                    assert_eq!(lists, plain, "cap {cap} met by no probe: the lists of no cap");
                    capped_none += 1;
                } else if res.capped.unwrap_or(0) > 0 {
                    capped_some += 1;
                }
            }
        }
        assert!(capped_some > 0 && capped_none > 0, "caps met {capped_some} times, not met {capped_none} times");
    }

    #[test]
    fn the_budget_stops_the_reading() {
        let (nv, cls, _) = weighing_toy(7, 7);
        let text = cnf(nv, &cls);
        let fixed = Opts { per_slot: 0, max_budget: 0, ..big() };
        let (r, f, w) = analyse_counted(&text, &fixed, 0);
        assert_eq!(r.status, "found");
        assert!(f.is_some());
        // the same reading under a limit just above its work, and a limit below it
        let (r2, _, w2) = analyse_counted(&text, &fixed, w);
        assert_eq!((r2.status, w2), ("found", w));
        let (r3, f3, _) = analyse_counted(&text, &fixed, w / 2);
        assert_eq!(r3.status, "limit");
        assert!(f3.is_none());
        // the limit grows by per_slot units a literal of the clauses read, up to max_budget
        let slots = r.read_slots.unwrap();
        let grow = Opts { per_slot: 3, max_budget: 0, ..big() };
        let (r4, _, w4) = analyse_counted(&text, &grow, w / 2);
        assert_eq!(r4.budget, Some(w / 2 + 3 * slots));
        assert_eq!(r4.status, if w / 2 + 3 * slots >= w { "found" } else { "limit" });
        assert!(w4 <= w);
        let capped = Opts { per_slot: 1_000_000, max_budget: w / 2, ..big() };
        let (r5, _, _) = analyse_counted(&text, &capped, 1);
        assert_eq!((r5.budget, r5.status), (Some(w / 2), "limit"));
    }
}
