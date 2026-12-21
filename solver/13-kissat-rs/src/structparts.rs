//! Not in kissat. The parts pass (bead SAT-playground-dhs.1, the owner's
//! request of 2026-12-19; option `structparts`, on by default since 2026-12-20).
//!
//! A cardinality constraint says "at least `need` of these literals are
//! true". Some formulas are one such constraint over literals whose other
//! clauses fall into separate parts: sets of clauses that share no
//! variable. A clause learner has to find through the constraint's
//! auxiliary variables what is plain part by part: each part allows only
//! so many of its counted literals, and the parts' numbers add up.
//!
//! A toy: two triangles {a, b, c} and {d, e, f}, a clause "not both" for
//! every edge, and "at least 3 of the six". Each triangle allows one, so
//! at most 2 in all: no model.
//!
//! What it does:
//! 1. Takes the cardinality constraints the count reader recovered
//!    (src/cardread.rs) with need >= 2 over at least `MIN_LITS` literals,
//!    the one over the most literals first, together with its twin over
//!    the negated literals when there is one ("at most").
//! 2. Splits the formula (`split`). The variables that are not counted
//!    are grouped into blocks: two of them are in one block when they
//!    share a clause. A block whose clauses reach every counted variable,
//!    and that has at most n * n variables for n counted literals, is
//!    taken for the encoding of a constraint over all of them and is left
//!    out (a larger block cannot be such an encoding and stays). The
//!    clauses that are left are grouped by shared variables; a group that
//!    holds a counted variable is a part. With fewer than two parts that
//!    have clauses the pass ends: that is not the shape. Nor is it when
//!    one part holds more than half of the formula's clauses: its question
//!    would be the formula's own.
//! 3. Asks a helper solver about each part alone (`question`): first for
//!    any model, then "can more of your counted literals be true than in
//!    the best model so far?", until the answer is no or the parts' best
//!    models together reach what the constraint needs.
//! 4. Every part answered "no" and the sum is short: the formula is
//!    refuted, and the proof is written (`refute`).
//! 5. Otherwise the parts' models are put together so that the count is
//!    met from both sides (`build`), the variables outside the parts are
//!    left to one more helper run over the whole formula, and a model
//!    that satisfies every clause is answered.
//! In every other case nothing is derived, and the search is the one
//! without the pass with the work clock higher by the pass's work.
//!
//! Soundness of a refutation does not depend on the split. A part's
//! clauses are clauses of the formula, so what they rule out the formula
//! rules out; leaving clauses out can only make a part's number larger.
//! The split decides only whether the numbers are small enough.
//!
//! A part's question for threshold J over its counted literals y_1..y_m
//! (`Counter`): fresh variables s(i,j), "at least j of y_1..y_i are
//! true", for the j that can matter, with clauses both ways
//!
//!     C1  s(i,j) v -s(i-1,j)
//!     C2  s(i,j) v -y_i v -s(i-1,j-1)       (s(i,1) v -y_i for j = 1)
//!     C3  -s(i,j) v s(i-1,j) v y_i          (-s(i,i) v y_i for j = i)
//!     C4  -s(i,j) v s(i-1,j-1)              (j >= 2)
//!
//! and the unit clause s(m,J). The helper runs with no inprocessing, so
//! every line of its captured proof is a clause that unit propagation
//! gives.
//!
//! The proof of a part's bound "at most u of y_1..y_m", u = J - 1
//! (`write_bound`; the checked reference is tools/parts_toy_proof.py):
//!
//!     D1(i,j)  j ~s + y_1 + .. + y_i >= j              red, s -> 0
//!     D2(i,j)  (i-j+1) s + ~y_1 + .. + ~y_i >= i-j+1   red, s -> 1
//!     C1..C4   one `pol` line each: two definitions added (a literal
//!              weakened where one is left over), then a saturation
//!     unit     pbc "~s(m,J) >= 1": the helper's lines as `rup`
//!     bound    pol D2(m,J) + (m-u) * unit:  ~y_1 + .. + ~y_m >= m - u
//!
//! The parts' bounds, the constraint itself (the reader's own proof) and
//! a weakening for every counted literal outside the bounded parts add up
//! to 0 >= a positive number.
//!
//! Work: one limit for the whole pass (`structpartsticks`), in ticks.
//! Every scan and every table is charged before it is made, a helper's
//! work is its own work clock, and the proof is charged before its first
//! line, with a proof file or without one: the parts' bounds term by term
//! (`bound_cost`), the constraint's own proof at the reader's plan
//! (`Reading::terms`, an upper bound that is several times what is
//! written; CONVENTIONS, "The parts pass", (8)). A charge the limit does
//! not cover ends the pass with nothing derived.
//!
//! With `structparts=0` nothing here runs.

use crate::cardread::Reading;
use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::sync::atomic::{AtomicBool, Ordering};

/// A constraint over fewer literals is not looked at.
const MIN_LITS: usize = 8;
/// How many different sets of counted variables are tried, the largest first.
const MAX_SETS: usize = 2;
const NONE: u32 = u32::MAX;
/// The most conflicts of the last helper run, over the whole formula with
/// the parts' variables fixed. What is left for it is the clauses that were
/// left out, the constraint's own encoding among them, and that is a matter
/// of propagation; a run that needs more than this is given up.
const WHOLE_CONFLICTS: u32 = 10_000;

/// The helper: no inprocessing and no variable addition, so that every line
/// of its captured proof is a clause that unit propagation gives; no other
/// pass and no engine.
const HELPER: &[(&str, i32)] = &[
    ("quiet", 1),
    ("simplify", 0),
    ("preprocess", 0),
    ("factor", 0),
    ("preprocessfactor", 0),
    ("structsym", 0),
    ("structsymext", 0),
    ("structpoints", 0),
    ("structparity", 0),
    ("structcount", 0),
    ("structcsp", 0),
    ("structdd", 0),
    ("structnum", 0),
    ("structpair", 0),
    ("structmatch", 0),
    ("structexcl", 0),
    ("structweigh", 0),
    ("structarith", 0),
    ("structsort", 0),
    ("structdiv", 0),
    ("structplanes", 0),
    ("structparts", 0),
    ("structenum", 0),
    ("structenumwide", 0),
    ("gausssubsumed", 0),
    ("gauss", 0),
    ("card", 0),
    ("cuts", 0),
    ("freewalk", 0),
    ("ctlsplit", 0),
];

fn lit_str(l: i32) -> String {
    if l > 0 {
        format!("x{}", l)
    } else {
        format!("~x{}", -l)
    }
}

struct Find {
    p: Vec<u32>,
}

impl Find {
    fn new(n: usize) -> Find {
        Find { p: (0..n as u32).collect() }
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.p[x as usize] != x {
            let up = self.p[self.p[x as usize] as usize];
            self.p[x as usize] = up;
            x = up;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.p[b as usize] = a;
        }
    }
}

/// A part: its counted literals (with the signs of the constraint the split
/// was made for) and its clauses, as indices into the formula.
struct Part {
    lits: Vec<i32>,
    clauses: Vec<u32>,
}

struct Split {
    /// The parts with clauses, the one with the most counted literals first.
    parts: Vec<Part>,
    /// The counted literals in no clause that was kept: each can be true or
    /// false as one likes.
    free: Vec<i32>,
    blocks_out: u64,
    /// The variables of the blocks left out, and their clauses.
    vars_out: u64,
    clauses_out: u64,
    /// Blocks that reach every counted variable and are too large to be an
    /// encoding of a constraint over them: kept as ordinary clauses.
    blocks_large: u64,
}

/// What `split` costs, in ticks and in bytes, known before it runs.
fn split_cost(f: &Formula, n: usize) -> (u64, u64) {
    let nv = f.vars.max(0) as u64 + 2;
    let (lits, clauses) = (f.lits.len() as u64, f.len() as u64);
    // tables: one byte and eight words a variable, a word for every counted
    // variable's place in a clause, and the parts' lists, which grow by
    // doubling: two words a clause, and a part (two lists) and two words for
    // every counted literal at the most
    (6 * lits + 14 * nv + 2 * clauses + 24 * n as u64, 34 * nv + 4 * lits + 8 * clauses + 72 * n as u64)
}

/// The parts of the formula under a constraint over `lits` (module text,
/// step 2). The caller has charged `split_cost` and asked for its room.
fn split(f: &Formula, lits: &[i32]) -> Split {
    let nv = f.vars.max(0) as usize;
    let n = lits.len();
    let mut inx = vec![false; nv + 1];
    for &l in lits {
        inx[l.unsigned_abs() as usize] = true;
    }
    // the blocks of the variables that are not counted
    let mut blocks = Find::new(nv + 1);
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let mut first = 0u32;
        for &l in f.clause(i) {
            let v = l.unsigned_abs();
            if !inx[v as usize] {
                if first != 0 {
                    blocks.union(first, v);
                } else {
                    first = v;
                }
            }
        }
    }
    // for every counted variable the blocks of its clauses, each block once
    let block_of = |blocks: &mut Find, c: &[i32]| -> u32 {
        for &l in c {
            let v = l.unsigned_abs();
            if !inx[v as usize] {
                return blocks.find(v);
            }
        }
        0
    };
    let mut head = vec![0u32; nv + 2];
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if c.iter().any(|&l| !inx[l.unsigned_abs() as usize]) {
            for &l in c {
                let v = l.unsigned_abs() as usize;
                if inx[v] {
                    head[v + 1] += 1;
                }
            }
        }
    }
    for v in 1..nv + 2 {
        head[v] += head[v - 1];
    }
    let mut at: Vec<u32> = head[..nv + 1].to_vec();
    let mut occ = vec![0u32; head[nv + 1] as usize];
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        let b = block_of(&mut blocks, c);
        if b != 0 {
            for &l in c {
                let v = l.unsigned_abs() as usize;
                if inx[v] {
                    occ[at[v] as usize] = b;
                    at[v] += 1;
                }
            }
        }
    }
    let mut touch = vec![0u32; nv + 1];
    let mut stamp = vec![0u32; nv + 1];
    // how many variables each block has
    let mut size = vec![0u32; nv + 1];
    for v in 1..=nv {
        if !inx[v] {
            size[blocks.find(v as u32) as usize] += 1;
        }
    }
    for v in 1..=nv {
        if !inx[v] {
            continue;
        }
        for &b in &occ[head[v] as usize..head[v + 1] as usize] {
            if stamp[b as usize] != v as u32 {
                stamp[b as usize] = v as u32;
                touch[b as usize] += 1;
            }
        }
    }
    drop(occ);
    // A block that reaches every counted variable is left out, when it is
    // of a size the encoding of a constraint over n literals can have: at
    // most n * n variables of its own (a counter or a diagram has at most
    // n times the bound). A larger block is not an encoding of such a
    // constraint, whatever else it is (the whole timetable, on the
    // timetable formulas): it stays, and ties the counted variables into
    // one part.
    let reaches = |b: u32| b != 0 && touch[b as usize] as usize == n;
    let fits = |b: u32| size[b as usize] as u64 <= (n as u64).saturating_mul(n as u64);
    let out = |b: u32| reaches(b) && fits(b);
    let (mut blocks_out, mut vars_out, mut blocks_large) = (0u64, 0u64, 0u64);
    for v in 1..=nv {
        if !inx[v] && blocks.find(v as u32) == v as u32 && reaches(v as u32) {
            if fits(v as u32) {
                blocks_out += 1;
                vars_out += size[v] as u64;
            } else {
                blocks_large += 1;
            }
        }
    }
    let mut groups = Find::new(nv + 1);
    let mut clauses_out = 0u64;
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if out(block_of(&mut blocks, c)) {
            clauses_out += 1;
            continue;
        }
        for &l in c.iter().skip(1) {
            groups.union(c[0].unsigned_abs(), l.unsigned_abs());
        }
    }
    let mut part_of = vec![NONE; nv + 1];
    let mut all: Vec<Part> = Vec::new();
    for &l in lits {
        let r = groups.find(l.unsigned_abs()) as usize;
        if part_of[r] == NONE {
            part_of[r] = all.len() as u32;
            all.push(Part { lits: Vec::new(), clauses: Vec::new() });
        }
        all[part_of[r] as usize].lits.push(l);
    }
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if c.is_empty() || out(block_of(&mut blocks, c)) {
            continue;
        }
        let p = part_of[groups.find(c[0].unsigned_abs()) as usize];
        if p != NONE {
            all[p as usize].clauses.push(i as u32);
        }
    }
    let mut parts = Vec::new();
    let mut free = Vec::new();
    for p in all {
        if p.clauses.is_empty() {
            free.extend_from_slice(&p.lits);
        } else {
            parts.push(p);
        }
    }
    // (a stable sort: parts of one size stay in the order of the constraint's literals)
    parts.sort_by(|a, b| b.lits.len().cmp(&a.lits.len()));
    Split { parts, free, blocks_out, vars_out, clauses_out, blocks_large }
}

/// The fresh variables of "at least J of y_1..y_m": s(i,j) for the j that
/// can matter to s(m,J), numbered from `base + 1` in the order i, then j.
struct Counter {
    m: usize,
    j: usize,
    base: i32,
    /// (m + 1) * (j + 1) cells, 0 where there is no variable.
    s: Vec<i32>,
    top: i32,
}

impl Counter {
    /// How many cells the table has: what `new` allocates.
    fn cells(m: usize, j: usize) -> u64 {
        (m as u64 + 1).saturating_mul(j as u64 + 1)
    }
    fn band(m: usize, j_top: usize, i: usize) -> std::ops::RangeInclusive<usize> {
        ((j_top + i).saturating_sub(m).max(1))..=(i.min(j_top))
    }
    fn new(m: usize, j: usize, base: i32) -> Counter {
        let mut s = vec![0i32; (m + 1) * (j + 1)];
        let mut top = base;
        for i in 1..=m {
            for jj in Counter::band(m, j, i) {
                top += 1;
                s[i * (j + 1) + jj] = top;
            }
        }
        Counter { m, j, base, s, top }
    }
    fn at(&self, i: usize, j: usize) -> i32 {
        if i == 0 || j == 0 || j > self.j {
            0
        } else {
            self.s[i * (self.j + 1) + j]
        }
    }
    /// The clauses C1 to C4 over the literals `ys`, each ended by a 0.
    fn clauses(&self, ys: &[i32], out: &mut Vec<i32>) {
        for i in 1..=self.m {
            let y = ys[i - 1];
            for j in Counter::band(self.m, self.j, i) {
                let v = self.at(i, j);
                let a = self.at(i - 1, j);
                if a != 0 {
                    out.extend_from_slice(&[v, -a, 0, -v, a, y, 0]);
                } else {
                    debug_assert_eq!(j, i);
                    out.extend_from_slice(&[-v, y, 0]);
                }
                if j >= 2 {
                    let b = self.at(i - 1, j - 1);
                    debug_assert_ne!(b, 0);
                    out.extend_from_slice(&[v, -y, -b, 0, -v, b, 0]);
                } else {
                    out.extend_from_slice(&[v, -y, 0]);
                }
            }
        }
    }
}

/// A question that was answered "no": the threshold and the helper's proof
/// lines (its own variable numbers: the part's first, then the counter's).
struct Rec {
    j: usize,
    lines: Vec<Vec<i32>>,
}

/// One direction of a part: its counted literals as they are (0), or
/// negated (1).
#[derive(Default)]
struct Dir {
    /// The most literals of this direction a model of the part has shown.
    low: usize,
    /// That model, by the part's own variable numbers (index 0 unused).
    model: Vec<bool>,
    /// `low` is the most there can be.
    exact: bool,
    rec: Option<Rec>,
}

struct State {
    /// The part's variables: its number k + 1 is the formula's vars[k].
    vars: Vec<i32>,
    /// Its clauses in its own numbers, each ended by a 0.
    base: Vec<i32>,
    /// Its counted literals in its own numbers, with the reference signs.
    ys: Vec<i32>,
    dir: [Dir; 2],
}

impl State {
    fn m(&self) -> usize {
        self.ys.len()
    }
    fn lits(&self, d: usize) -> Vec<i32> {
        if d == 0 {
            self.ys.clone()
        } else {
            self.ys.iter().map(|&y| -y).collect()
        }
    }
    /// How many of the reference literals a model makes true.
    fn count(&self, model: &[bool]) -> usize {
        self.ys.iter().filter(|&&y| model[y.unsigned_abs() as usize] == (y > 0)).count()
    }
    /// The same literals by the formula's variable numbers, in direction d.
    fn global(&self, d: usize) -> Vec<i32> {
        self.ys
            .iter()
            .map(|&y| {
                let g = self.vars[y.unsigned_abs() as usize - 1];
                let g = if y > 0 { g } else { -g };
                if d == 0 {
                    g
                } else {
                    -g
                }
            })
            .collect()
    }
}

struct Ctx<'a> {
    budget: u64,
    work: &'a mut u64,
    stop: &'a AtomicBool,
    questions: u64,
    conflicts: u64,
    no_room: bool,
}

impl Ctx<'_> {
    /// A piece of work of `cost` ticks does not fit, or the run is told to stop.
    fn over(&self, cost: u64) -> bool {
        self.work.saturating_add(cost) > self.budget || self.stop.load(Ordering::Relaxed)
    }
    fn room(&mut self, bytes: u64) -> bool {
        if crate::room::ask(bytes).is_err() {
            self.no_room = true;
            return false;
        }
        true
    }
}

enum Answer {
    Model(Vec<bool>),
    Unsat(Vec<Vec<i32>>),
    Limit,
}

/// One run of the helper over `base` and `extra` (clauses in the part's own
/// numbers, each ended by a 0) with `nv` variables.
fn question(cx: &mut Ctx, nv: usize, base: &[i32], extra: &[i32]) -> Answer {
    let lits = (base.len() + extra.len()) as u64;
    let load = 2 * lits + nv as u64;
    // a model has to be read out and tested against every clause: set aside
    // before the helper is loaded, so that a model that is found can be checked
    let check = lits + nv as u64;
    if cx.over(load.saturating_add(check)) {
        return Answer::Limit;
    }
    if !crate::room::helper(nv as u64, lits) {
        cx.no_room = true;
        return Answer::Limit;
    }
    *cx.work += load;
    let mut sub = Box::new(crate::internal::init());
    for &(name, value) in HELPER {
        crate::internal::set_option(&mut sub, name, value);
    }
    // three quarters of what is left: what comes after (more questions, the
    // proof) has to fit the limit too
    let left = cx.budget.saturating_sub(*cx.work);
    crate::internal::set_ticks_limit(&mut sub, (left / 4 * 3).min(left.saturating_sub(check)));
    crate::proof::init_captured_proof(&mut sub);
    sub.parent_stop = cx.stop as *const AtomicBool as usize;
    sub.parent_ticks_base = *cx.work;
    sub.parent_ticks = &mut *cx.work as *mut u64 as usize;
    for &l in base.iter().chain(extra.iter()) {
        crate::internal::add(&mut sub, l);
    }
    let res = crate::internal::solve(&mut sub);
    *cx.work = sub.parent_ticks_base.saturating_add(sub.statistics.work_clock());
    cx.questions += 1;
    cx.conflicts += sub.statistics.conflicts;
    let answer = match res {
        10 => {
            // (the helper looks at its limit between two propagations, so it
            // can end a little past it: a check that no longer fits is not made)
            if cx.work.saturating_add(check) > cx.budget {
                Answer::Limit
            } else {
                *cx.work += check;
                let mut m = vec![false; nv + 1];
                for (v, slot) in m.iter_mut().enumerate().skip(1) {
                    *slot = crate::internal::value(&mut sub, v as i32) > 0;
                }
                // a model of the helper is a model once it satisfies every clause
                let mut holds = true;
                let mut sat = false;
                for &l in base.iter().chain(extra.iter()) {
                    if l == 0 {
                        holds &= sat;
                        sat = false;
                    } else if m[l.unsigned_abs() as usize] == (l > 0) {
                        sat = true;
                    }
                }
                if holds {
                    Answer::Model(m)
                } else {
                    Answer::Limit
                }
            }
        }
        20 => Answer::Unsat(crate::proof::take_captured_proof(&mut sub)),
        _ => Answer::Limit,
    };
    crate::internal::release(*sub);
    answer
}

/// The most entries `Counter::clauses` writes for one of its variables: C1
/// and C3 are seven, C2 and C4 are seven.
const ENTRIES_A_VARIABLE: u64 = 14;

/// The counter for "at least j of `ys`" over fresh variables from `base +
/// 1`: its clauses and the unit clause on s(m, j), appended to `out`.
/// Returns the last fresh variable; None when the work limit or the memory
/// guard says no. The table is asked for before it is made, and the
/// clauses' room is reserved exactly, after the table has said how many
/// variables there are: `out` never grows by doubling here (review round
/// 2: with 48 bytes a cell asked for, the buffer grew to 112 a cell, and a
/// run under a tight memory limit was ended by the allocator).
fn add_counter(cx: &mut Ctx, ys: &[i32], j: usize, base: i32, out: &mut Vec<i32>) -> Option<i32> {
    let m = ys.len();
    let cells = Counter::cells(m, j);
    if cx.over(cells) || !cx.room(cells.saturating_mul(4)) {
        return None;
    }
    *cx.work += cells;
    let c = Counter::new(m, j, base);
    let entries = ENTRIES_A_VARIABLE * (c.top - c.base) as u64 + 2;
    if cx.over(entries) || !cx.room(entries.saturating_mul(4)) {
        return None;
    }
    *cx.work += entries;
    if out.try_reserve_exact(entries as usize).is_err() {
        cx.no_room = true;
        return None;
    }
    c.clauses(ys, out);
    out.extend_from_slice(&[c.at(m, j), 0]);
    Some(c.top)
}

/// One more question to a part in direction d: can more of its literals be
/// true than in its best model? False when the pass has to end.
fn push(cx: &mut Ctx, st: &mut State, d: usize) -> bool {
    let (m, low) = (st.m(), st.dir[d].low);
    if low == m {
        st.dir[d].exact = true;
        return true;
    }
    let j = low + 1;
    let ys = st.lits(d);
    let mut extra: Vec<i32> = Vec::new();
    let Some(top) = add_counter(cx, &ys, j, st.vars.len() as i32, &mut extra) else {
        return false;
    };
    match question(cx, top as usize, &st.base, &extra) {
        Answer::Model(mut model) => {
            model.truncate(st.vars.len() + 1);
            let t = if d == 0 { st.count(&model) } else { m - st.count(&model) };
            if t < j {
                // (never: the counter's clauses force at least j)
                return false;
            }
            st.dir[d].low = t;
            st.dir[d].model = model;
            true
        }
        Answer::Unsat(lines) => {
            st.dir[d].exact = true;
            st.dir[d].rec = Some(Rec { j, lines });
            true
        }
        Answer::Limit => false,
    }
}

/// What `write_bound` writes for a part, in terms, known before a line is written.
fn bound_cost(m: usize, rec: &Rec) -> u64 {
    let mut cost = 8u64;
    for i in 1..=m {
        let band = Counter::band(m, rec.j, i);
        if band.is_empty() {
            continue;
        }
        let cells = (band.end() - band.start() + 1) as u64;
        // two definitions of i + 3 terms, four sums of at most six, and the
        // literals weakened at the two ends of the band
        cost = cost.saturating_add(cells.saturating_mul(2 * (i as u64 + 3) + 24)).saturating_add(2 * i as u64);
    }
    cost.saturating_add(rec.lines.iter().map(|l| l.len() as u64 + 1).sum::<u64>())
}

/// The proof lines of "at most rec.j - 1 of `ys`" (the formula's literals of
/// one part in one direction): module text. `vars` are the part's variables
/// and the helper's fresh ones follow them; in the proof they are numbered
/// from `next_var + 1`. Returns the id of the bound. The stop flag is looked
/// at as the lines go out: a run that is told to end does not finish a
/// proof first. That is an error; the writer is marked as failed only when
/// the stop comes inside the `pbc` block, which is then left open (outside
/// it, every line written so far is a derivation that stands).
fn write_bound(w: &mut Writer, ys: &[i32], rec: &Rec, vars: &[i32], next_var: &mut i32, stop: &AtomicBool) -> std::io::Result<u64> {
    let (m, jt) = (ys.len(), rec.j);
    let p = vars.len() as i32;
    let c = Counter::new(m, jt, *next_var);
    *next_var = c.top;
    let cell = |i: usize, j: usize| i * (jt + 1) + j;
    let stopped = |w: &mut Writer, in_block: bool| -> std::io::Result<()> {
        if stop.load(Ordering::Relaxed) {
            if in_block {
                w.failed = true;
            }
            return Err(std::io::Error::new(std::io::ErrorKind::Interrupted, "told to stop while a proof was written"));
        }
        Ok(())
    };
    let mut d1 = vec![0u64; (m + 1) * (jt + 1)];
    let mut d2 = vec![0u64; (m + 1) * (jt + 1)];
    // two definitions and four clauses a variable at the most, and the unit
    let mut temps: Vec<u64> = Vec::with_capacity(6 * (c.top - c.base) as usize + 1);
    let mut terms: Vec<(i64, i32)> = Vec::with_capacity(m + 1);
    for i in 1..=m {
        stopped(w, false)?;
        for j in Counter::band(m, jt, i) {
            let s = c.at(i, j);
            terms.clear();
            terms.push((j as i64, -s));
            terms.extend(ys[..i].iter().map(|&y| (1i64, y)));
            d1[cell(i, j)] = w.red_terms(&terms, j as i64, s, false)?;
            terms.clear();
            terms.push(((i - j + 1) as i64, s));
            terms.extend(ys[..i].iter().map(|&y| (1i64, -y)));
            d2[cell(i, j)] = w.red_terms(&terms, (i - j + 1) as i64, s, true)?;
            temps.push(d1[cell(i, j)]);
            temps.push(d2[cell(i, j)]);
        }
    }
    for i in 1..=m {
        stopped(w, false)?;
        let y = ys[i - 1];
        for j in Counter::band(m, jt, i) {
            if c.at(i - 1, j) != 0 {
                // C1, with y_i weakened away, and C3
                temps.push(w.pol(&format!("{} {} + {} + s", d1[cell(i - 1, j)], d2[cell(i, j)], lit_str(y)))?);
                temps.push(w.pol(&format!("{} {} + s", d1[cell(i, j)], d2[cell(i - 1, j)]))?);
            } else {
                // C3 for j = i: every earlier literal weakened away
                let mut e = format!("{}", d1[cell(i, j)]);
                for &t in &ys[..i - 1] {
                    e.push_str(&format!(" {} +", lit_str(-t)));
                }
                e.push_str(" s");
                temps.push(w.pol(&e)?);
            }
            if j >= 2 {
                // C2, and C4 with -y_i weakened away
                temps.push(w.pol(&format!("{} {} + s", d1[cell(i - 1, j - 1)], d2[cell(i, j)]))?);
                temps.push(w.pol(&format!("{} {} + {} + s", d1[cell(i, j)], d2[cell(i - 1, j - 1)], lit_str(-y)))?);
            } else {
                // C2 for j = 1
                let mut e = format!("{}", d2[cell(i, j)]);
                for &t in &ys[..i - 1] {
                    e.push_str(&format!(" {} +", lit_str(t)));
                }
                e.push_str(" s");
                temps.push(w.pol(&e)?);
            }
        }
    }
    // the unit on s(m, J) by contradiction: the helper's lines, by the
    // proof's variable numbers, one at a time
    let name = |l: i32| -> i32 {
        let v = l.abs();
        let g = if v <= p { vars[v as usize - 1] } else { c.base + (v - p) };
        if l > 0 {
            g
        } else {
            -g
        }
    };
    let top = c.at(m, jt);
    w.pbc_begin(&[(1, -top)], 1)?;
    let mut line: Vec<i32> = Vec::new();
    for (k, helper_line) in rec.lines.iter().enumerate() {
        if helper_line.is_empty() {
            break;
        }
        if k % 1024 == 0 {
            stopped(w, true)?;
        }
        line.clear();
        line.extend(helper_line.iter().map(|&l| name(l)));
        w.pbc_rup(&line)?;
    }
    w.pbc_rup(&[])?;
    let unit = w.pbc_end()?;
    let bound = w.pol(&format!("{} {} {} * +", d2[cell(m, jt)], unit, m - jt + 1))?;
    temps.push(unit);
    // (deleted in pieces: one line for all of them would be a buffer of its own)
    for piece in temps.chunks(1024) {
        w.delete(piece)?;
    }
    Ok(bound)
}

/// What the pass found, for its line.
#[derive(Default)]
struct Report {
    sets: usize,
    lits: usize,
    need: [Option<usize>; 2],
    parts: usize,
    free: usize,
    blocks_out: u64,
    vars_out: u64,
    clauses_out: u64,
    blocks_large: u64,
    /// The clauses of the part with the most clauses.
    largest: u64,
    sum: [usize; 2],
    /// The count reader's work where this pass is its only user, and the
    /// work of a second reading made for this pass: both on the clock
    /// before the pass itself starts.
    readers: u64,
    read_again: u64,
}

impl Report {
    fn text(&self, cx: &Ctx, before: u64) -> String {
        let need = |x: Option<usize>| x.map(|v| v.to_string()).unwrap_or_else(|| "-".to_string());
        format!(
            "sets={} lits={} need={} need_negated={} parts={} free={} largest={} blocks_out={} vars_out={} clauses_out={} blocks_large={} sum={} sum_negated={} questions={} conflicts={} readers={} read_again={} ticks={}",
            self.sets,
            self.lits,
            need(self.need[0]),
            need(self.need[1]),
            self.parts,
            self.free,
            self.largest,
            self.blocks_out,
            self.vars_out,
            self.clauses_out,
            self.blocks_large,
            self.sum[0],
            self.sum[1],
            cx.questions,
            cx.conflicts,
            self.readers,
            self.read_again,
            *cx.work - before
        )
    }
}

/// A constraint of the reading and the ones over the same literals or their
/// negations: `idx[d]` is the strongest in direction d.
struct Group {
    lits: Vec<i32>,
    idx: [Option<usize>; 2],
}

/// The pass. `budget` is the work-clock count it may reach, `work` the
/// solver's tick counter, `read` what the readings have cost already that
/// are this pass's alone (for the line): the count reader's own where no
/// engine and no other pass uses it, and a second reading.
#[allow(clippy::too_many_arguments)]
pub fn run(
    f: &Formula,
    reading: &mut Reading,
    derived: &mut Derived,
    read: (u64, u64),
    budget: u64,
    work: &mut u64,
    stop: &AtomicBool,
    short: &dyn Fn() -> bool,
) -> Option<Vec<bool>> {
    let before = *work;
    let mut cx = Ctx { budget, work, stop, questions: 0, conflicts: 0, no_room: false };
    let mut rep = Report { readers: read.0, read_again: read.1, ..Report::default() };
    let ended = |cx: &Ctx, rep: &Report, at: &str| {
        let status = if cx.no_room || short() {
            "no-room"
        } else if stop.load(Ordering::Relaxed) {
            "stopped"
        } else {
            "limit"
        };
        println!("c structparts status={} where={} {}", status, at, rep.text(cx, before));
    };
    // the constraints worth a look: nothing is copied, and with none the
    // pass has done no work at all
    let worth = |c: &crate::cardread::Found| c.need >= 2 && c.lits.len() >= MIN_LITS && c.need as usize <= c.lits.len();
    let candidates = reading.found.iter().filter(|c| worth(c)).count();
    if candidates == 0 {
        println!("c structparts status=none readers={} read_again={} ticks=0", read.0, read.1);
        return None;
    }
    let nv = f.vars.max(0) as usize;
    let scan = reading.found.len() as u64 + 24 * candidates as u64 + nv as u64;
    if cx.over(scan) || !cx.room(16 * candidates as u64 + nv as u64 + 1) {
        ended(&cx, &rep, "start");
        return None;
    }
    *cx.work += scan;
    let mut order: Vec<usize> = (0..reading.found.len()).filter(|&i| worth(&reading.found[i])).collect();
    order.sort_by(|&a, &b| reading.found[b].lits.len().cmp(&reading.found[a].lits.len()).then(a.cmp(&b)));
    let mut used = vec![false; order.len()];
    let mut sign = vec![0i8; nv + 1];
    let mut tried = 0usize;
    for first in 0..order.len() {
        if used[first] {
            continue;
        }
        if tried == MAX_SETS {
            break;
        }
        tried += 1;
        rep.sets = tried;
        // the group of this constraint: the ones over the same literals,
        // and over their negations
        let r = order[first];
        let n = reading.found[r].lits.len();
        let mut compare = n as u64;
        for (k, &i) in order.iter().enumerate() {
            if k != first && !used[k] && reading.found[i].lits.len() == n {
                compare += n as u64;
            }
        }
        if cx.over(compare) || !cx.room(4 * n as u64) {
            ended(&cx, &rep, "groups");
            return None;
        }
        *cx.work += compare;
        for &l in &reading.found[r].lits {
            sign[l.unsigned_abs() as usize] = if l > 0 { 1 } else { -1 };
        }
        let mut group = Group { lits: reading.found[r].lits.clone(), idx: [Some(r), None] };
        used[first] = true;
        for (k, &i) in order.iter().enumerate() {
            if used[k] || reading.found[i].lits.len() != n {
                continue;
            }
            let c = &reading.found[i];
            let same = c.lits.iter().all(|&l| sign[l.unsigned_abs() as usize] == if l > 0 { 1 } else { -1 });
            let negated = c.lits.iter().all(|&l| sign[l.unsigned_abs() as usize] == if l > 0 { -1 } else { 1 });
            // (a constraint over the same variables with other signs is of
            // this set too, and is not used)
            let of_set = c.lits.iter().all(|&l| sign[l.unsigned_abs() as usize] != 0);
            if of_set {
                used[k] = true;
            }
            let d = if same {
                0
            } else if negated {
                1
            } else {
                continue;
            };
            if group.idx[d].map(|j| reading.found[j].need < c.need).unwrap_or(true) {
                group.idx[d] = Some(i);
            }
        }
        for &l in &group.lits {
            sign[l.unsigned_abs() as usize] = 0;
        }
        // the split
        let (ticks, bytes) = split_cost(f, n);
        if cx.over(ticks) || !cx.room(bytes) {
            ended(&cx, &rep, "split");
            return None;
        }
        *cx.work += ticks;
        let sp = split(f, &group.lits);
        // A part that holds more than half of the formula's clauses is the
        // formula, more or less: asking about it alone is asking the
        // formula's own question of a weaker solver, and nothing is gained
        // by adding up. (The summle, tree-decomposition and anbul formulas:
        // two parts, a count over 18 to 3,181 literals, and a first question
        // that ran into the pass's limit after 30 to 40 s.)
        let largest = sp.parts.iter().map(|p| p.clauses.len() as u64).max().unwrap_or(0);
        let shape = sp.parts.len() >= 2 && 2 * largest <= f.len() as u64;
        if tried == 1 || shape {
            rep.lits = n;
            rep.need = [group.idx[0].map(|i| reading.found[i].need as usize), group.idx[1].map(|i| reading.found[i].need as usize)];
            rep.parts = sp.parts.len();
            rep.free = sp.free.len();
            rep.blocks_out = sp.blocks_out;
            rep.vars_out = sp.vars_out;
            rep.clauses_out = sp.clauses_out;
            rep.blocks_large = sp.blocks_large;
            rep.largest = largest;
        }
        if !shape {
            continue;
        }
        return solve(f, reading, derived, &group, sp, &mut cx, &mut rep, before, &ended);
    }
    // not the shape: fewer than two parts with clauses, or one of them is
    // most of the formula
    println!("c structparts status={} {}", if rep.parts >= 2 { "one-large-part" } else { "one-part" }, rep.text(&cx, before));
    None
}

/// Steps 3 to 5 for a group whose split has two or more parts.
#[allow(clippy::too_many_arguments)]
fn solve(
    f: &Formula,
    reading: &mut Reading,
    derived: &mut Derived,
    group: &Group,
    sp: Split,
    cx: &mut Ctx,
    rep: &mut Report,
    before: u64,
    ended: &dyn Fn(&Ctx, &Report, &str),
) -> Option<Vec<bool>> {
    let nv = f.vars.max(0) as usize;
    let n = group.lits.len();
    let free = sp.free.len();
    // the parts in their own variable numbers
    let mut size = 0u64;
    for p in &sp.parts {
        size += p.lits.len() as u64;
        for &i in &p.clauses {
            size += f.clause(i as usize).len() as u64 + 1;
        }
    }
    // the table of the parts' own variable numbers, a record for every part,
    // and the parts' lists and models (lists that grow by doubling: twice
    // their final size)
    if cx.over(3 * size + nv as u64) || !cx.room(4 * (nv as u64 + 1) + 16 * size + 256 * sp.parts.len() as u64) {
        ended(cx, rep, "parts");
        return None;
    }
    *cx.work += 3 * size + nv as u64;
    let mut local = vec![0u32; nv + 1];
    let mut states: Vec<State> = Vec::with_capacity(sp.parts.len());
    for p in &sp.parts {
        let mut st = State { vars: Vec::new(), base: Vec::new(), ys: Vec::new(), dir: [Dir::default(), Dir::default()] };
        let mut number = |v: u32, st: &mut State| -> i32 {
            if local[v as usize] == 0 {
                st.vars.push(v as i32);
                local[v as usize] = st.vars.len() as u32;
            }
            local[v as usize] as i32
        };
        for &i in &p.clauses {
            for &l in f.clause(i as usize) {
                let k = number(l.unsigned_abs(), &mut st);
                st.base.push(if l > 0 { k } else { -k });
            }
            st.base.push(0);
        }
        for &l in &p.lits {
            let k = number(l.unsigned_abs(), &mut st);
            st.ys.push(if l > 0 { k } else { -k });
        }
        states.push(st);
    }
    drop(local);
    // a first model of every part
    for k in 0..states.len() {
        let pv = states[k].vars.len();
        match question(cx, pv, &states[k].base, &[]) {
            Answer::Model(model) => {
                let t = states[k].count(&model);
                let m = states[k].m();
                states[k].dir[0].low = t;
                states[k].dir[1].low = m - t;
                states[k].dir[0].model = model.clone();
                states[k].dir[1].model = model;
            }
            Answer::Unsat(lines) => {
                // the part's clauses have no model at all: the helper's
                // lines are a refutation of the formula as they stand
                return refute_part(derived, &states[k], lines, cx, rep, before);
            }
            Answer::Limit => {
                ended(cx, rep, "first-models");
                return None;
            }
        }
    }
    // each direction: more, part by part, until the sum reaches what the
    // constraint needs or no part has more
    let needs = [group.idx[0].map(|i| reading.found[i].need as usize), group.idx[1].map(|i| reading.found[i].need as usize)];
    // (a running sum and a place among the parts: nothing here walks the
    // parts once a question)
    if cx.over(2 * states.len() as u64) {
        ended(cx, rep, "bounds");
        return None;
    }
    *cx.work += 2 * states.len() as u64;
    for d in 0..2 {
        let Some(need) = needs[d] else { continue };
        let mut sum = free + states.iter().map(|s| s.dir[d].low).sum::<usize>();
        let mut k = 0usize;
        loop {
            rep.sum[d] = sum;
            if sum >= need {
                break;
            }
            while k < states.len() && states[k].dir[d].exact {
                k += 1;
            }
            if k == states.len() {
                return refute(reading, derived, group, &sp, &states, d, cx, rep, before, ended);
            }
            let had = states[k].dir[d].low;
            if !push(cx, &mut states[k], d) {
                ended(cx, rep, if d == 0 { "bounds" } else { "bounds-negated" });
                return None;
            }
            sum += states[k].dir[d].low - had;
        }
    }
    build(f, &sp, &mut states, needs, n, cx, rep, before, ended)
}

/// A part whose own clauses have no model: the helper's lines, by the
/// formula's variable numbers, refute the formula.
fn refute_part(derived: &mut Derived, st: &State, lines: Vec<Vec<i32>>, cx: &mut Ctx, rep: &Report, before: u64) -> Option<Vec<bool>> {
    let cost = lines.iter().map(|l| l.len() as u64 + 1).sum::<u64>() + 1;
    if cx.work.saturating_add(cost) > cx.budget {
        println!("c structparts status=no-budget-for-proof where=part {}", rep.text(cx, before));
        return None;
    }
    *cx.work += cost;
    let Some(mut w) = derived.proof.take() else {
        derived.add(&[], 0);
        derived.notes.push("structparts refuted: a part has no model".to_string());
        println!("c structparts status=refuted where=part proof=none {}", rep.text(cx, before));
        return None;
    };
    let written = (|| -> std::io::Result<u64> {
        for line in &lines {
            if line.is_empty() {
                break;
            }
            let g: Vec<i32> = line.iter().map(|&l| if l > 0 { st.vars[l as usize - 1] } else { -st.vars[(-l) as usize - 1] }).collect();
            w.rup(&g)?;
        }
        let id = w.rup(&[])?;
        w.flush()?;
        Ok(id)
    })();
    derived.proof = Some(w);
    match written {
        Ok(id) => {
            derived.add(&[], id);
            derived.notes.push("structparts refuted: a part has no model".to_string());
            println!("c structparts status=refuted where=part {}", rep.text(cx, before));
        }
        Err(_) => println!("c structparts status=proof-failed where=part {}", rep.text(cx, before)),
    }
    None
}

/// Every part has its largest number in direction d and the sum is short of
/// what the constraint needs: the proof, then the empty clause.
#[allow(clippy::too_many_arguments)]
fn refute(
    reading: &mut Reading,
    derived: &mut Derived,
    group: &Group,
    sp: &Split,
    states: &[State],
    d: usize,
    cx: &mut Ctx,
    rep: &Report,
    before: u64,
    ended: &dyn Fn(&Ctx, &Report, &str),
) -> Option<Vec<bool>> {
    let idx = group.idx[d].expect("a direction without a constraint is never pushed");
    // the proof is work of the pass and has to fit its limit: its terms are
    // counted first, and it is charged with a proof file or without one
    let mut cost = reading.terms(idx).saturating_add(group.lits.len() as u64 + 8);
    for st in states {
        cost = cost.saturating_add(match &st.dir[d].rec {
            Some(rec) => bound_cost(st.m(), rec),
            None => st.m() as u64,
        });
    }
    if cx.work.saturating_add(cost) > cx.budget {
        println!("c structparts status=no-budget-for-proof {}", rep.text(cx, before));
        return None;
    }
    // the tables of the largest part's proof: the counter's variables, two
    // ids a cell, six ids a variable to delete, and a line of terms. (The
    // helper's lines are written one at a time, and the ids are deleted in
    // pieces: neither is a buffer.)
    let bytes = states.iter().filter_map(|st| st.dir[d].rec.as_ref().map(|r| Counter::cells(st.m(), r.j).saturating_mul(72).saturating_add(32 * st.m() as u64 + 64))).max().unwrap_or(0);
    // (and the last line, the sum: a term of at most 24 bytes for every
    // counted literal and every part, in a string that grows by doubling)
    let sum_line = 48 * (group.lits.len() as u64 + states.len() as u64 + 2);
    if !cx.room(bytes.saturating_add(sum_line)) {
        println!("c structparts status=no-room where=proof {}", rep.text(cx, before));
        return None;
    }
    *cx.work += cost;
    // (the memory guard raises the stop flag too, and lowers it again when
    // the pass is over: a proof is not begun with the flag up)
    if cx.stop.load(Ordering::Relaxed) {
        ended(cx, rep, "proof");
        return None;
    }
    let note = format!("structparts refuted: {} parts allow {} of {} literals, the constraint needs {}", states.len(), rep.sum[d], group.lits.len(), reading.found[idx].need);
    let Some(mut w) = derived.proof.take() else {
        // a run without a proof file: the helper's word is the answer
        derived.add(&[], 0);
        derived.notes.push(note);
        println!("c structparts status=refuted proof=none {}", rep.text(cx, before));
        return None;
    };
    let mut next_var = derived.last_var;
    let mut counted = 0u64;
    let written = (|| -> std::io::Result<Option<u64>> {
        let Some(card) = reading.prove(idx, &mut w, &mut next_var, u64::MAX, &mut counted) else {
            return Ok(None);
        };
        let mut expr = format!("{}", card);
        for st in states {
            let ys = st.global(d);
            match &st.dir[d].rec {
                Some(rec) => {
                    let id = write_bound(&mut w, &ys, rec, &st.vars, &mut next_var, cx.stop)?;
                    expr.push_str(&format!(" {} +", id));
                }
                // every literal of the part can be true: each is weakened away
                None => {
                    for &y in &ys {
                        expr.push_str(&format!(" {} +", lit_str(-y)));
                    }
                }
            }
        }
        for &l in &sp.free {
            let y = if d == 0 { l } else { -l };
            expr.push_str(&format!(" {} +", lit_str(-y)));
        }
        w.pol(&expr)?;
        let id = w.rup(&[])?;
        w.flush()?;
        Ok(Some(id))
    })();
    derived.last_var = next_var;
    derived.proof = Some(w);
    match written {
        Ok(Some(id)) => {
            derived.add(&[], id);
            derived.notes.push(note);
            println!("c structparts status=refuted {}", rep.text(cx, before));
        }
        // the proof could not be written (the constraint's own proof, a
        // write that failed, or the run was told to stop): no answer from
        // the pass
        _ if cx.stop.load(Ordering::Relaxed) => ended(cx, rep, "proof"),
        _ => println!("c structparts status=proof-failed {}", rep.text(cx, before)),
    }
    None
}

/// Step 5: the parts' models put together so that the count is met from
/// both sides, the rest of the formula left to one helper run, and the
/// model checked against every clause.
#[allow(clippy::too_many_arguments)]
fn build(
    f: &Formula,
    sp: &Split,
    states: &mut [State],
    needs: [Option<usize>; 2],
    n: usize,
    cx: &mut Ctx,
    rep: &Report,
    before: u64,
    ended: &dyn Fn(&Ctx, &Report, &str),
) -> Option<Vec<bool>> {
    let nv = f.vars.max(0) as usize;
    let free = sp.free.len();
    // the number of true reference literals has to be in lo..=hi
    let lo = needs[0].unwrap_or(0);
    let hi = n - needs[1].unwrap_or(0).min(n);
    let open = |cx: &Ctx, at: &str| {
        println!("c structparts status=open where={} {}", at, rep.text(cx, before));
    };
    // four lists over the parts and the values of the variables
    let p = states.len() as u64;
    if cx.over(nv as u64 + 6 * p) || !cx.room(nv as u64 + 1 + 32 * (p + 1)) {
        ended(cx, rep, "model");
        return None;
    }
    *cx.work += nv as u64 + 6 * p;
    // what each part is known to reach: its best model in each direction
    let most: Vec<usize> = states.iter().map(|s| s.dir[0].low).collect();
    let least: Vec<usize> = states.iter().map(|s| s.m() - s.dir[1].low).collect();
    if lo > hi || most.iter().sum::<usize>() + free < lo || least.iter().sum::<usize>() > hi {
        open(cx, "range");
        return None;
    }
    // what the parts after part k reach together, at the most and at the least
    let mut later_most = vec![free; states.len() + 1];
    let mut later_least = vec![0usize; states.len() + 1];
    for k in (0..states.len()).rev() {
        later_most[k] = later_most[k + 1] + most[k];
        later_least[k] = later_least[k + 1] + least[k];
    }
    // 0 not set, 1 true, -1 false
    let mut value = vec![0i8; nv + 1];
    let mut done = 0usize;
    for k in 0..states.len() {
        let a = least[k].max(lo.saturating_sub(done + later_most[k + 1]));
        let b = most[k].min(hi.saturating_sub(done + later_least[k + 1]));
        if a > b {
            open(cx, "window");
            return None;
        }
        let st = &mut states[k];
        let m = st.m();
        let t0 = st.count(&st.dir[0].model);
        let t1 = st.count(&st.dir[1].model);
        let model: Vec<bool> = if a <= t0 && t0 <= b {
            st.dir[0].model.clone()
        } else if a <= t1 && t1 <= b {
            st.dir[1].model.clone()
        } else {
            // a model with between a and b of the literals true: at least a
            // of them, and at least m - b of their negations
            let mut extra: Vec<i32> = Vec::new();
            let mut top = Some(st.vars.len() as i32);
            if a >= 1 {
                top = add_counter(cx, &st.ys, a, st.vars.len() as i32, &mut extra);
            }
            if let (Some(t), true) = (top, b < m) {
                top = add_counter(cx, &st.lits(1), m - b, t, &mut extra);
            }
            let Some(top) = top else {
                ended(cx, rep, "window");
                return None;
            };
            match question(cx, top as usize, &st.base, &extra) {
                Answer::Model(mut model) => {
                    model.truncate(st.vars.len() + 1);
                    model
                }
                // the part reaches a and b and nothing between them
                Answer::Unsat(_) => {
                    open(cx, "gap");
                    return None;
                }
                Answer::Limit => {
                    ended(cx, rep, "window");
                    return None;
                }
            }
        };
        let t = st.count(&model);
        if t < a || t > b {
            open(cx, "window");
            return None;
        }
        done += t;
        for (i, &v) in st.vars.iter().enumerate() {
            value[v as usize] = if model[i + 1] { 1 } else { -1 };
        }
    }
    // The literals in no clause that was kept are left open: the helper
    // run over the whole formula chooses them, under the clauses that were
    // left out. Enough of them are there to reach lo, and hi is not passed
    // with all of them false.
    if done + free < lo || done > hi {
        open(cx, "range");
        return None;
    }
    // the rest of the formula (the constraint's own auxiliary variables
    // among it): one helper run over every clause, with the values chosen
    // as unit clauses
    let lits = f.lits.len() as u64 + f.len() as u64 + 2 * nv as u64;
    let load = 2 * lits + nv as u64;
    let check = nv as u64 + f.lits.len() as u64;
    if cx.over(load.saturating_add(check)) {
        ended(cx, rep, "whole");
        return None;
    }
    if !crate::room::helper(nv as u64, lits) {
        cx.no_room = true;
        ended(cx, rep, "whole");
        return None;
    }
    *cx.work += load;
    let mut sub = Box::new(crate::internal::init());
    for &(name, value) in HELPER {
        crate::internal::set_option(&mut sub, name, value);
    }
    let left = cx.budget.saturating_sub(*cx.work);
    crate::internal::set_ticks_limit(&mut sub, left.saturating_sub(check));
    crate::internal::set_conflict_limit(&mut sub, WHOLE_CONFLICTS);
    sub.parent_stop = cx.stop as *const AtomicBool as usize;
    sub.parent_ticks_base = *cx.work;
    sub.parent_ticks = &mut *cx.work as *mut u64 as usize;
    for v in 1..=nv {
        if value[v] != 0 {
            crate::internal::add(&mut sub, if value[v] > 0 { v as i32 } else { -(v as i32) });
            crate::internal::add(&mut sub, 0);
        }
    }
    for i in 0..f.len() {
        // a tautology of the input is an empty slot of the formula
        if f.taut[i] {
            continue;
        }
        for &l in f.clause(i) {
            crate::internal::add(&mut sub, l);
        }
        crate::internal::add(&mut sub, 0);
    }
    let res = crate::internal::solve(&mut sub);
    *cx.work = sub.parent_ticks_base.saturating_add(sub.statistics.work_clock());
    cx.questions += 1;
    cx.conflicts += sub.statistics.conflicts;
    let capped = res != 10 && res != 20 && sub.statistics.conflicts >= WHOLE_CONFLICTS as u64;
    let mut model: Option<Vec<bool>> = None;
    let checked = res == 10 && cx.work.saturating_add(check) <= cx.budget;
    if checked {
        *cx.work += check;
        let mut m = vec![false; nv + 1];
        for (v, slot) in m.iter_mut().enumerate().skip(1) {
            *slot = crate::internal::value(&mut sub, v as i32) > 0;
        }
        if (0..f.len()).all(|i| f.taut[i] || f.clause(i).iter().any(|&l| m[l.unsigned_abs() as usize] == (l > 0))) {
            model = Some(m);
        }
    }
    crate::internal::release(*sub);
    match (&model, res) {
        (Some(m), _) => {
            let t = sp.free.iter().filter(|&&l| m[l.unsigned_abs() as usize] == (l > 0)).count();
            println!("c structparts status=model true={} {}", done + t, rep.text(cx, before))
        }
        (None, 10) if checked => println!("c structparts status=model-refused {}", rep.text(cx, before)),
        // (the helper ended a little past its limit: the check no longer fits)
        (None, 10) => println!("c structparts status=no-budget-for-model {}", rep.text(cx, before)),
        // the values chosen for the parts cannot be completed: the clauses
        // left out say more than the two constraints
        (None, 20) => open(cx, "whole"),
        _ if capped => open(cx, "whole-conflicts"),
        _ => ended(cx, rep, "whole"),
    }
    model
}

#[cfg(test)]
mod tests {
    use super::*;

    fn formula(clauses: &[Vec<i32>]) -> Formula {
        let mut f = Formula { lits: Vec::new(), start: vec![0], taut: Vec::new(), dup: Vec::new(), vars: 0 };
        for c in clauses {
            for &l in c {
                f.lits.push(l);
                f.vars = f.vars.max(l.abs());
            }
            f.start.push(f.lits.len() as u32);
            f.taut.push(false);
            f.dup.push(false);
        }
        f
    }

    #[test]
    fn the_counter_means_at_least_j() {
        // for every m up to 7, every threshold and every value of the
        // literals: with the fresh variables at what they mean, every clause
        // holds, and the fresh variables are forced to that by the clauses
        for m in 1..=7usize {
            for j in 1..=m {
                let ys: Vec<i32> = (1..=m as i32).collect();
                let c = Counter::new(m, j, m as i32);
                let mut flat = Vec::new();
                c.clauses(&ys, &mut flat);
                for bits in 0u32..1 << m {
                    let mut val = vec![false; c.top as usize + 1];
                    for i in 1..=m {
                        val[i] = bits >> (i - 1) & 1 == 1;
                    }
                    for i in 1..=m {
                        for jj in Counter::band(m, j, i) {
                            let trues = (1..=i).filter(|&t| val[t]).count();
                            val[c.at(i, jj) as usize] = trues >= jj;
                        }
                    }
                    let mut sat = false;
                    for &l in &flat {
                        if l == 0 {
                            assert!(sat, "m={} j={} bits={:b}: a clause is false under the meant values", m, j, bits);
                            sat = false;
                        } else if val[l.unsigned_abs() as usize] == (l > 0) {
                            sat = true;
                        }
                    }
                    assert_eq!(val[c.at(m, j) as usize], bits.count_ones() as usize >= j);
                    // flipping one fresh variable breaks a clause: the values are forced
                    for v in m + 1..=c.top as usize {
                        val[v] = !val[v];
                        let (mut sat, mut all) = (false, true);
                        for &l in &flat {
                            if l == 0 {
                                all &= sat;
                                sat = false;
                            } else if val[l.unsigned_abs() as usize] == (l > 0) {
                                sat = true;
                            }
                        }
                        assert!(!all, "m={} j={} bits={:b}: variable {} is not forced", m, j, bits, v);
                        val[v] = !val[v];
                    }
                }
            }
        }
    }

    #[test]
    fn the_counters_clauses_fit_the_room_that_was_reserved_for_them() {
        // review round 2: the buffer never grows past what was asked for
        let stop = AtomicBool::new(false);
        for (m, j) in [(1usize, 1usize), (5, 1), (5, 5), (40, 21), (200, 37), (2000, 201)] {
            let mut work = 0u64;
            let mut cx = Ctx { budget: u64::MAX, work: &mut work, stop: &stop, questions: 0, conflicts: 0, no_room: false };
            let ys: Vec<i32> = (1..=m as i32).collect();
            let mut out: Vec<i32> = Vec::new();
            let top = add_counter(&mut cx, &ys, j, m as i32, &mut out).expect("no limit here");
            let live = (top - m as i32) as usize;
            assert!(out.len() <= 14 * live + 2, "m={} j={}: {} entries for {} variables", m, j, out.len(), live);
            assert!(out.capacity() <= 14 * live + 2, "m={} j={}: the buffer grew to {} entries", m, j, out.capacity());
            // a second counter into the same buffer (the window question) reserves its own room
            let before = out.capacity();
            let top2 = add_counter(&mut cx, &ys, j, top, &mut out).expect("no limit here");
            assert!(out.capacity() <= before + 14 * (top2 - top) as usize + 2);
        }
    }

    #[test]
    fn two_triangles_under_a_counter_split_into_two_parts() {
        // vertices 1..6, two triangles; variables 7..9 stand for a
        // constraint's own variables: one block that reaches all six
        let mut clauses = vec![vec![-1, -2], vec![-1, -3], vec![-2, -3], vec![-4, -5], vec![-4, -6], vec![-5, -6]];
        for v in 1..=6 {
            clauses.push(vec![-v, 7 + (v % 3)]);
        }
        clauses.push(vec![7, 8]);
        clauses.push(vec![8, 9]);
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4, 5, 6]);
        assert_eq!(sp.parts.len(), 2);
        assert_eq!((sp.blocks_out, sp.vars_out, sp.clauses_out, sp.blocks_large), (1, 3, 8, 0));
        assert_eq!(sp.parts[0].lits, vec![1, 2, 3]);
        assert_eq!(sp.parts[1].lits, vec![4, 5, 6]);
        assert_eq!(sp.parts[0].clauses, vec![0, 1, 2]);
        assert!(sp.free.is_empty());
    }

    #[test]
    fn a_block_that_reaches_only_some_counted_variables_stays_in_its_part() {
        // variable 7 belongs to the first triangle alone; 8 and 9 reach all
        let mut clauses = vec![vec![-1, -2], vec![-1, -3], vec![-2, -3], vec![-4, -5], vec![-4, -6], vec![-5, -6], vec![-1, 7], vec![-2, 7]];
        for v in 1..=6 {
            clauses.push(vec![-v, 8, 9]);
        }
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4, 5, 6]);
        assert_eq!(sp.parts.len(), 2);
        assert_eq!(sp.parts[0].clauses, vec![0, 1, 2, 6, 7]);
        assert_eq!((sp.blocks_out, sp.clauses_out), (1, 6));
    }

    #[test]
    fn a_counted_literal_in_no_kept_clause_is_free() {
        let mut clauses = vec![vec![-1, -2], vec![-3, -4]];
        for v in 1..=5 {
            clauses.push(vec![-v, 6]);
        }
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4, -5]);
        assert_eq!(sp.parts.len(), 2);
        assert_eq!(sp.free, vec![-5]);
    }

    #[test]
    fn a_block_too_large_for_an_encoding_stays_and_ties_the_parts() {
        // eight counted variables in four pairs, and a block of 65 variables
        // (more than 8 * 8) that reaches all eight: it is no encoding of a
        // constraint over eight literals, so it is kept and there is one part
        let mut clauses = vec![vec![-1, -2], vec![-3, -4], vec![-5, -6], vec![-7, -8]];
        for v in 1..=8 {
            clauses.push(vec![-v, 9]);
        }
        for a in 9..73 {
            clauses.push(vec![-a, a + 1]);
        }
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!((sp.parts.len(), sp.blocks_out, sp.blocks_large), (1, 0, 1));
        // one variable fewer, 64: it is left out, and there are four parts
        clauses.pop();
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!((sp.parts.len(), sp.blocks_out, sp.vars_out, sp.blocks_large), (4, 1, 64, 0));
    }

    #[test]
    fn a_formula_in_one_piece_has_one_part() {
        let mut clauses = vec![vec![-1, -2], vec![-2, -3], vec![-3, -4]];
        for v in 1..=4 {
            clauses.push(vec![-v, 5]);
        }
        let f = formula(&clauses);
        let sp = split(&f, &[1, 2, 3, 4]);
        assert_eq!(sp.parts.len(), 1);
    }
}
