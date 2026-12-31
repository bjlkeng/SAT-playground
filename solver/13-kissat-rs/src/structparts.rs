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
//! The split bound (option `structpartscut`, on by default since
//! 2026-12-23, the owner's call; bead
//! SAT-playground-d96.48). Where every set of counted literals that was
//! tried ends in one part, or in a part that holds most of the formula, the
//! part with the most clauses is cut (`cut_part`): a breadth-first search over
//! its variables (two variables are neighbours when they share a clause),
//! from its first counted variable and then again from the variable found
//! farthest away, puts every variable in a layer. A clause's variables are
//! neighbours of each other, so a clause lies in one layer or in two layers
//! next to each other, and the clauses across each boundary are counted in
//! one pass. The boundary taken is the one with the fewest clauses across
//! for the counted literals on its smaller side, among those that leave a
//! quarter of the counted literals on each side, in the better of the two
//! searches' layers; it is taken when at most an eighth of the part's
//! clauses cross it. The clauses across are left out, and what is left of
//! the part falls into parts as before, none of which may hold more than a
//! quarter of the formula's clauses. Leaving
//! clauses out only adds models, so the bounds of the new parts add up to a
//! bound for the whole formula, and the proof is the one above: soundness
//! does not depend on the cut either. Toy: the path a - b - c - d and "at
//! least 3 of a, b, c, d"; the cut between b and c leaves out (-b v -c),
//! each side allows 1, and 1 + 1 < 3. (The pass itself would not cut this
//! toy: it looks at constraints over 8 literals or more, and one clause
//! across of three is more than an eighth; the tests use paths of 16 to
//! 240.) The questions after a cut aim at what
//! would refute (`solve_cut`, `shares`): what the parts' bounds may add up
//! to, need - 1 - free, is shared out among the parts by their counted
//! literals, never below what a part's best model reaches, and the part
//! with the most room between its share and its best model is asked "at
//! least your share + 1?". A model raises what that part reaches and the
//! shares are made again; "no" is the part's bound. Asking one more than
//! the best model each time, as for separate parts, would end on the
//! hardest question there is, the part's true maximum plus one; a part with
//! no room left is asked only when no other part has any. The cut has
//! a work limit of its own (`structpartscutticks`), from where the pass
//! stood when the cut was taken; it only refutes, and where it does not, the
//! pass ends as `open where=cut` with nothing derived.
//!
//! An input literal counted in place of an equal literal of the encoding
//! (option `structpartsequiv`, off by default; bead SAT-playground-d96.94).
//! A recovered constraint can count a literal l that is a node of its own
//! encoding where the formula has an input literal x equal to it. The 1-ZC
//! files write "exactly K of x1..x512" as a counter whose first two states
//! are x513, "x1 is false", and x514, "x1 is true", and the count reader
//! returns "at least K of x2..x512 and -x513". The split then finds -x513 in
//! no clause that is kept: it counts as true whatever the parts say, and the
//! clauses of x1 (its edges) are left out with the encoding, so the bound is
//! one more than it has to be. With the option, for a set of counted
//! literals that was not the shape, once every set was tried as it is
//! (`equal_inputs`): for a counted literal l in no kept clause (at most
//! `MAX_FREE` of them), a literal x of a variable that is not counted is
//! looked for with
//!   - "l implies x" a clause of two literals, or a chain of two such
//!     clauses through a literal of another variable that is not counted;
//!   - "x implies l" the same way, when the constraint over the negated
//!     literals is used too (then the two are equal);
//!   - a clause that holds x's variable, counted variables that lie in kept
//!     clauses, and nothing else (x's own clause among the inputs: with x
//!     counted that clause is kept, so x lies in a part).
//! x is then counted in l's place, and the split bound goes on with the set
//! as it does with any: the split, the cut, the questions. (The exchange is
//! made for the split bound only, so the option acts with `structpartscut`
//! on. Where a set is the shape the pass answers as it does without the
//! option, with nothing exchanged.) When the set with the literals
//! exchanged gives no cut (none is taken, or the look does not fit what is
//! left of the option's own limit), the exchange is undone and the set as
//! read gets its look, as without the option: x's own clauses can cross a
//! boundary that the set as read is cut along, so the exchange alone could
//! lose a refutation that the pass makes without it.
//! Toy: the path x1 - x2 - .. - x16, "at least 9 of x2..x16 and -x17", and
//! the clauses (x1 v x17), (-x1 v x18), (x17 v x18), (-x17 v -x18). As
//! read, -x17 is free and the path x2..x16 allows 8: 8 + 1 = 9, no
//! refutation. With x1 in the place of -x17 the path of 16 is cut in the
//! middle, each half allows 4, and 4 + 4 < 9.
//! Soundness: a refutation uses "at least need of the exchanged literals",
//! which follows from the constraint as read and the clause "l implies x"
//! (for the negated literals: "x implies l") by one addition, and both are
//! lines of the proof (`write_swaps`): the link by `rup`, the sum by `pol`,
//! and a check that the result is the constraint meant (`e`). The links
//! are read off the formula's own clauses, so without a proof file the
//! exchange is as sound. A model is checked against every clause as before.
//! What the count reader returns is not changed: the exchange is in this
//! pass's own copy of the literals (`Group::lits`, `Group::swaps`).
//! The option has a work limit of its own (`structpartsequivticks`): at most
//! two scans of the formula, and the look for a cut on an exchanged set when
//! that look is undone. What it charges is added to the pass's limit: where
//! no literal stays exchanged the pass then does exactly what it does
//! without the option, with the work clock higher by the option's own work
//! (the line's `equiv_ticks`).
//!
//! With `structparts=0` nothing here runs; with `structpartscut=0` the pass
//! is the pass without the cut, step for step; with `structpartsequiv=0` no
//! literal is looked at or exchanged.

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
/// A cut leaves at least 1 / CUT_SIDE of the part's counted literals on each
/// side (option `structpartscut`).
const CUT_SIDE: usize = 4;
/// A cut is taken when at most 1 / CUT_SHARE of the part's clauses cross it.
const CUT_SHARE: u64 = 8;
/// After a cut no part may hold more than 1 / CUT_PART of the formula's
/// clauses (for separate parts the rule is a half): a side's question is to
/// be much smaller than the formula's own. On `anbul-dated-5-15-u` a cut
/// of 1,690 clauses leaves two sides of 47% each, and the default refutes
/// the formula in 47 s.
const CUT_PART: u64 = 4;

/// The split bound's limit (option `structpartscut`): its own allowance in
/// ticks, and the tick count at which the solver's own work limit is
/// reached, which it never passes (u64::MAX without one).
pub struct CutLimit {
    pub allowance: u64,
    pub ceiling: u64,
}

/// The limit of the option `structpartsequiv`: its own allowance in ticks
/// for the whole pass (the look for equal input literals, and a look for a
/// cut on an exchanged set that is undone), and the solver's own work limit
/// as for the cut.
pub struct EquivLimit {
    pub allowance: u64,
    pub ceiling: u64,
}

/// The most counted literals in no kept clause for which an equal input
/// literal is looked for (option `structpartsequiv`); a set with more of them
/// is not looked at.
const MAX_FREE: usize = 64;
/// The most implications kept for one such literal, in each direction and at
/// each distance (one clause, a chain of two), the first ones in the order of
/// the formula's clauses.
const MAX_LINKS: usize = 8;
/// The most clauses of two literals between a linked variable and a variable
/// with a clause among the inputs that the look's second scan takes up.
const MAX_HITS: u64 = 4096;

/// The helper: no inprocessing and no variable addition, so that every line
/// of its captured proof is a clause that unit propagation gives; no other
/// pass and no engine.
const HELPER: &[(&str, i32)] = &[
    ("quiet", 1),
    ("simplify", 0),
    ("preprocess", 0),
    ("factor", 0),
    ("preprocessfactor", 0),
    ("factortwin", 0),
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
    ("structrelax", 0),
    ("structtensor", 0),
    ("structweigh", 0),
    ("structdouble", 0),
    ("structmatchtight", 0),
    ("structmatchlift", 0),
    ("structcancel", 0),
    ("structexclclique", 0),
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

/// What the look for equal input literals found (option `structpartsequiv`),
/// for the line: the last set looked at, and the work of every look.
#[derive(Clone, Copy, Default)]
struct EquivInfo {
    /// "taken": a literal was exchanged; "none": none was found; "many": more
    /// than `MAX_FREE` literals in no kept clause, not looked at; "limit":
    /// the option's limit did not cover the first scan; "back": literals
    /// were exchanged, the set with them gave no cut, and the exchange was
    /// undone; "cut-limit": literals were exchanged, the look for a cut on
    /// the set with them did not fit what was left of the option's limit
    /// (or the run was told to stop), and the exchange was undone.
    why: &'static str,
    /// The counted literals in no kept clause.
    free: usize,
    /// Of them, those with a clause of two literals to a variable that is not
    /// counted.
    linked: usize,
    /// The exchanges found (with "back" and "cut-limit": found and undone).
    swapped: usize,
    /// The option's own work: the scans, and a look for a cut on an
    /// exchanged set that was undone.
    ticks: u64,
}

/// A few literals, the first `MAX_LINKS` that were pushed.
#[derive(Clone, Copy, Default)]
struct Short {
    n: u8,
    q: [i32; MAX_LINKS],
}

impl Short {
    fn push(&mut self, l: i32) {
        if (self.n as usize) < MAX_LINKS && !self.has(l) {
            self.q[self.n as usize] = l;
            self.n += 1;
        }
    }
    fn has(&self, l: i32) -> bool {
        self.q[..self.n as usize].contains(&l)
    }
    fn iter(&self) -> impl Iterator<Item = i32> + '_ {
        self.q[..self.n as usize].iter().copied()
    }
}

/// The implications found for a counted literal l in no kept clause: `fwd`
/// holds literals q with "l implies q" a clause, `bwd` literals q with "q
/// implies l" a clause; `fwd2` and `bwd2` the same by a chain of two clauses.
#[derive(Clone, Copy, Default)]
struct Links {
    fwd: Short,
    bwd: Short,
    fwd2: Short,
    bwd2: Short,
}

/// What the first scan of `equal_inputs` costs, in ticks and in bytes, known
/// before it runs; the second scan is charged when it is made
/// (`equiv_again`).
fn equiv_cost(f: &Formula, n: usize, free: usize) -> (u64, u64) {
    let nv = f.vars.max(0) as u64 + 2;
    // two bytes a variable, the links of every free literal, and the list of
    // the exchanges; the scan, the tables' fill, and a walk over the counted
    // literals for every exchange
    (f.lits.len() as u64 + f.len() as u64 + 2 * nv + (free as u64 + 1) * (n as u64 + MAX_FREE as u64), 2 * nv + (std::mem::size_of::<Links>() as u64 + 16) * free as u64 + 64)
}

/// The second scan: every clause's length, the clauses of two literals, and
/// at most `MAX_HITS` of them compared with every free literal's links.
fn equiv_again(f: &Formula, free: usize) -> u64 {
    f.lits.len() as u64 + f.len() as u64 + MAX_HITS * 4 * (free as u64 + 1)
}

/// The look for equal input literals (option `structpartsequiv`; module
/// text). `lits` are the counted literals as read, `free` those of them that
/// the split found in no kept clause (at most `MAX_FREE`), `both` says that
/// the constraint over the negated literals is used too. Returns the
/// exchanges (l, x), each l of `free` at most once and each variable of an x
/// once, and how many free literals had a link at all. The caller has
/// charged `equiv_cost` and asked for its room; `left` is what may still be
/// charged, and the second scan is made only when `equiv_again` fits it (the
/// charge is added to `work` here, before the scan).
///
/// Every exchange rests on clauses of the formula alone: "l implies x" is
/// the clause (-l v x), or two clauses (-l v y), (-y v x); "x implies l" is
/// (l v -x), or (-x v y), (-y v l).
fn equal_inputs(f: &Formula, lits: &[i32], free: &[i32], both: bool, work: &mut u64, left: u64) -> (Vec<(i32, i32)>, usize) {
    const ANCHOR: u8 = 1;
    const LINKED: u8 = 2;
    const TAKEN: u8 = 4;
    let nv = f.vars.max(0) as usize;
    // 0: not counted; 1: counted; 2: counted and in no kept clause
    let mut kind = vec![0u8; nv + 1];
    for &l in lits {
        kind[l.unsigned_abs() as usize] = 1;
    }
    // of the variables that are not counted: has a clause with counted
    // variables of kept clauses and nothing else (ANCHOR), is in a clause of
    // two literals with a free literal (LINKED), is counted now (TAKEN); of
    // a free literal's variable: its place in `free` (at most `MAX_FREE`)
    let mut mark = vec![0u8; nv + 1];
    for (k, &l) in free.iter().enumerate() {
        kind[l.unsigned_abs() as usize] = 2;
        mark[l.unsigned_abs() as usize] = k as u8;
    }
    let mut links = vec![Links::default(); free.len()];
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        let (mut un, mut cn, mut fr) = (0usize, 0usize, 0usize);
        let (mut uv, mut fl) = (0i32, 0i32);
        for &l in c {
            match kind[l.unsigned_abs() as usize] {
                0 => {
                    un += 1;
                    uv = l;
                }
                1 => cn += 1,
                _ => {
                    fr += 1;
                    fl = l;
                }
            }
        }
        if un != 1 {
            continue;
        }
        if fr == 0 && cn >= 1 {
            mark[uv.unsigned_abs() as usize] |= ANCHOR;
        }
        if c.len() == 2 && fr == 1 {
            let k = mark[fl.unsigned_abs() as usize] as usize;
            if fl == -free[k] {
                // (-l v q): l implies q
                links[k].fwd.push(uv);
            } else {
                // (l v q): -q implies l
                links[k].bwd.push(-uv);
            }
            mark[uv.unsigned_abs() as usize] |= LINKED;
        }
    }
    // x for the k-th free literal: implied by it, with a clause among the
    // inputs, not counted yet, and implying it where that is needed
    let pick = |k: usize, links: &[Links], mark: &[u8]| -> Option<i32> {
        links[k].fwd.iter().chain(links[k].fwd2.iter()).find(|&q| {
            let m = mark[q.unsigned_abs() as usize];
            m & ANCHOR != 0 && m & TAKEN == 0 && (!both || links[k].bwd.has(q) || links[k].bwd2.has(q))
        })
    };
    let linked = (0..free.len()).filter(|&k| links[k].fwd.n > 0 || links[k].bwd.n > 0).count();
    // the second scan, where a free literal has a link and no x yet: the
    // clauses of two literals between a linked variable and a variable with
    // a clause among the inputs, each read as two implications
    let open = (0..free.len()).any(|k| (links[k].fwd.n > 0 || links[k].bwd.n > 0) && pick(k, &links, &mark).is_none());
    let again = equiv_again(f, free.len());
    if open && again <= left {
        *work += again;
        let mut hits = 0u64;
        for i in 0..f.len() {
            if f.taut[i] {
                continue;
            }
            let c = f.clause(i);
            if c.len() != 2 {
                continue;
            }
            let (a, b) = (c[0], c[1]);
            let (va, vb) = (a.unsigned_abs() as usize, b.unsigned_abs() as usize);
            if kind[va] != 0 || kind[vb] != 0 || va == vb {
                continue;
            }
            let (ma, mb) = (mark[va], mark[vb]);
            if !((ma & ANCHOR != 0 && mb & LINKED != 0) || (mb & ANCHOR != 0 && ma & LINKED != 0)) {
                continue;
            }
            hits += 1;
            if hits > MAX_HITS {
                break;
            }
            // (a v b): -a implies b, and -b implies a
            for (p, r) in [(-a, b), (-b, a)] {
                for link in links.iter_mut() {
                    if link.fwd.has(p) && mark[r.unsigned_abs() as usize] & ANCHOR != 0 {
                        link.fwd2.push(r);
                    }
                    if link.bwd.has(r) && mark[p.unsigned_abs() as usize] & ANCHOR != 0 {
                        link.bwd2.push(p);
                    }
                }
            }
        }
    }
    let mut swaps: Vec<(i32, i32)> = Vec::with_capacity(free.len());
    for k in 0..free.len() {
        if let Some(x) = pick(k, &links, &mark) {
            mark[x.unsigned_abs() as usize] |= TAKEN;
            swaps.push((free[k], x));
        }
    }
    (swaps, linked)
}

/// What the look for a cut found (option `structpartscut`), for the line.
#[derive(Clone, Copy, Default)]
struct CutInfo {
    /// "taken", or why no cut was taken
    why: &'static str,
    /// the clauses and the counted literals of the part that was cut
    clauses: u64,
    lits: usize,
    /// the layers of the second breadth-first search
    layers: usize,
    /// the boundary looked at: layers 0..=at on the first side
    at: usize,
    /// the clauses across it, which a cut leaves out
    across: u64,
    /// the counted literals on the two sides
    sides: [usize; 2],
}

/// Whether a boundary with `across` clauses across and `small` counted
/// literals on its smaller side is better than `best` (boundary, across,
/// smaller side, first side): fewer clauses across for each literal of the
/// smaller side, and of two alike the more even.
fn better(across: u64, small: usize, best: Option<(usize, u64, usize, usize)>) -> bool {
    match best {
        None => true,
        Some((_, a, s, _)) => {
            let (here, there) = ((across as u128) * (s as u128), (a as u128) * (small as u128));
            here < there || (here == there && small > s)
        }
    }
}

/// What `cut_part` costs, in ticks and in bytes, known before it runs: for a part
/// of `lits` literals in `clauses` clauses with `n` counted literals, its
/// occurrence lists, three breadth-first searches (the second start's, and
/// the first again when its boundary is the better), two layerings' clauses
/// across, the sides' components and the new parts' lists (which grow by
/// doubling: twice their final size).
fn cut_cost(f: &Formula, lits: u64, clauses: u64, n: usize) -> (u64, u64) {
    let nv = f.vars.max(0) as u64 + 2;
    let n = n as u64;
    // ticks: the occurrence lists 2 a literal and 2 a variable; a search
    // visits every clause and every literal once, a layering every literal
    // once; the cut and the groups after it twice a literal. Bytes: at the
    // peak four tables over the variables (16 a variable), the queue (4) and
    // two layerings' tables (16), the occurrence lists (4 a literal), the
    // part's clause marks, and the new parts' lists
    (20 * lits + 10 * clauses + 6 * nv + 6 * n + 64, 36 * nv + 8 * lits + 9 * clauses + 48 * n + 1024)
}

/// The cut of part `k` of `sp` (module text): the breadth-first layers of
/// its variables, the boundary with the fewest clauses across for the
/// counted literals on its smaller side, and, when that is small, the split
/// with the clauses across left out (what is left of the part grouped into
/// parts again, a counted literal of it in none of them free). The caller
/// has charged `cut_cost` and asked for its room. Returns the new split and
/// true, or the split given back and false when no cut is taken.
fn cut_part(f: &Formula, sp: Split, k: usize) -> (Split, bool, CutInfo) {
    const NO: u32 = u32::MAX;
    let nv = f.vars.max(0) as usize;
    let p = &sp.parts[k];
    let nc = p.clauses.len();
    let m = p.lits.len();
    let mut info = CutInfo { why: "taken", clauses: nc as u64, lits: m, ..CutInfo::default() };
    // occurrence lists: for every variable the part's clauses it is in, by
    // their place in p.clauses
    let mut head = vec![0u32; nv + 2];
    for &i in &p.clauses {
        for &l in f.clause(i as usize) {
            head[l.unsigned_abs() as usize + 1] += 1;
        }
    }
    for v in 1..nv + 2 {
        head[v] += head[v - 1];
    }
    let mut at: Vec<u32> = head[..nv + 1].to_vec();
    let mut occ = vec![0u32; head[nv + 1] as usize];
    for (c, &i) in p.clauses.iter().enumerate() {
        for &l in f.clause(i as usize) {
            let v = l.unsigned_abs() as usize;
            occ[at[v] as usize] = c as u32;
            at[v] += 1;
        }
    }
    drop(at);
    // two searches: from the part's first counted variable, then from the
    // variable reached last (a variable as far from the first as any)
    let mut layer = vec![NO; nv + 1];
    let mut seen = vec![false; nc];
    // (at its largest size: a search's queue holds every variable of the part once)
    let mut queue: Vec<u32> = Vec::with_capacity((occ.len()).min(nv) + 1);
    let search = |start: u32, layer: &mut Vec<u32>, seen: &mut Vec<bool>, queue: &mut Vec<u32>| {
        queue.clear();
        layer[start as usize] = 0;
        queue.push(start);
        let mut h = 0;
        while h < queue.len() {
            let v = queue[h] as usize;
            h += 1;
            let next = layer[v] + 1;
            for &c in &occ[head[v] as usize..head[v + 1] as usize] {
                if seen[c as usize] {
                    continue;
                }
                seen[c as usize] = true;
                for &l in f.clause(p.clauses[c as usize] as usize) {
                    let u = l.unsigned_abs() as usize;
                    if layer[u] == NO {
                        layer[u] = next;
                        queue.push(u as u32);
                    }
                }
            }
        }
    };
    // A layering's best boundary: the counted literals a layer and the
    // clauses across each boundary (a clause's variables are neighbours, so
    // it spans one layer or two), and the boundary with the fewest clauses
    // across for the counted literals on its smaller side, among those with
    // a quarter of them on each side. Returns the layers and (the boundary,
    // its clauses across, the smaller side, the first side).
    let least = m.div_ceil(CUT_SIDE).max(1);
    let span = |layer: &[u32], c: &[i32]| -> (u32, u32) {
        let (mut lo, mut hi) = (NO, 0u32);
        for &l in c {
            let t = layer[l.unsigned_abs() as usize];
            lo = lo.min(t);
            hi = hi.max(t);
        }
        (lo, hi)
    };
    let boundary = |layer: &[u32], queue: &[u32]| -> (usize, Option<(usize, u64, usize, usize)>) {
        let layers = layer[*queue.last().expect("the search starts with one variable") as usize] as usize + 1;
        let mut count = vec![0usize; layers];
        for &l in &p.lits {
            count[layer[l.unsigned_abs() as usize] as usize] += 1;
        }
        let mut across = vec![0u64; layers];
        for &i in &p.clauses {
            let (lo, hi) = span(layer, f.clause(i as usize));
            debug_assert!(hi <= lo + 1, "a clause spans layers {} to {}", lo, hi);
            if hi > lo {
                across[lo as usize] += 1;
            }
        }
        let mut best: Option<(usize, u64, usize, usize)> = None;
        let mut below = 0usize;
        for t in 0..layers.saturating_sub(1) {
            below += count[t];
            let small = below.min(m - below);
            if small >= least && better(across[t], small, best) {
                best = Some((t, across[t], small, below));
            }
        }
        (layers, best)
    };
    let clear = |layer: &mut Vec<u32>, seen: &mut Vec<bool>, queue: &[u32]| {
        for &v in queue {
            layer[v as usize] = NO;
        }
        seen.iter_mut().for_each(|s| *s = false);
    };
    // two searches, from the part's first counted variable and from the
    // variable the first reached last (a variable as far from it as any);
    // the better of their boundaries is taken (on 1-ZC-512 the first one
    // follows the words' weights and the second does not: its start is a
    // word of weight 1, as the word 0 is left out with the counter's block)
    let start = p.lits[0].unsigned_abs();
    search(start, &mut layer, &mut seen, &mut queue);
    let far = *queue.last().expect("the search starts with one variable");
    let (layers1, best1) = boundary(&layer, &queue);
    clear(&mut layer, &mut seen, &queue);
    search(far, &mut layer, &mut seen, &mut queue);
    let (mut layers, mut best) = boundary(&layer, &queue);
    if let Some((_, a, s, _)) = best1 {
        if better(a, s, best) {
            clear(&mut layer, &mut seen, &queue);
            search(start, &mut layer, &mut seen, &mut queue);
            (layers, best) = (layers1, best1);
        }
    }
    drop(occ);
    drop(head);
    info.layers = layers;
    let Some((t, a, _, first)) = best else {
        info.why = "uneven";
        return (sp, false, info);
    };
    info.at = t;
    info.across = a;
    info.sides = [first, m - first];
    if a.saturating_mul(CUT_SHARE) > nc as u64 {
        info.why = "large";
        return (sp, false, info);
    }
    // the clauses across are left out; what is left of the part, grouped
    // by shared variables
    let crosses = |c: &[i32]| -> bool {
        let (lo, hi) = span(&layer, c);
        lo as usize == t && hi as usize == t + 1
    };
    let mut groups = Find::new(nv + 1);
    for &i in &p.clauses {
        let c = f.clause(i as usize);
        if crosses(c) {
            continue;
        }
        for &l in c.iter().skip(1) {
            groups.union(c[0].unsigned_abs(), l.unsigned_abs());
        }
    }
    let mut part_of = vec![NONE; nv + 1];
    let mut fresh: Vec<Part> = Vec::new();
    for &l in &p.lits {
        let r = groups.find(l.unsigned_abs()) as usize;
        if part_of[r] == NONE {
            part_of[r] = fresh.len() as u32;
            fresh.push(Part { lits: Vec::new(), clauses: Vec::new() });
        }
        fresh[part_of[r] as usize].lits.push(l);
    }
    for &i in &p.clauses {
        let c = f.clause(i as usize);
        if c.is_empty() || crosses(c) {
            continue;
        }
        // (a group of the part with no counted literal is left out too: it
        // says nothing about them)
        let q = part_of[groups.find(c[0].unsigned_abs()) as usize];
        if q != NONE {
            fresh[q as usize].clauses.push(i);
        }
    }
    drop(layer);
    let Split { parts, mut free, blocks_out, vars_out, clauses_out, blocks_large } = sp;
    let mut kept: Vec<Part> = Vec::with_capacity(parts.len() + fresh.len());
    for (j, q) in parts.into_iter().enumerate() {
        if j != k {
            kept.push(q);
        }
    }
    for q in fresh {
        if q.clauses.is_empty() {
            free.extend_from_slice(&q.lits);
        } else {
            kept.push(q);
        }
    }
    kept.sort_by(|a, b| b.lits.len().cmp(&a.lits.len()));
    (Split { parts: kept, free, blocks_out, vars_out, clauses_out, blocks_large }, true, info)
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
/// After a cut the proof is kept with its deletions (`steps`) and `lines`
/// is empty.
struct Rec {
    j: usize,
    lines: Vec<Vec<i32>>,
    steps: Vec<crate::proof::Step>,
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
    /// After a cut: the most there can be, as shown by `rec` (the part's
    /// literal count before any "no").
    up: usize,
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
    /// The helper's proof with its deletions, for the split bound's DRAT
    /// lines (`question` with `steps`).
    UnsatSteps(Vec<crate::proof::Step>),
    Limit,
}

/// One run of the helper over `base` and `extra` (clauses in the part's own
/// numbers, each ended by a 0) with `nv` variables. With `steps` its proof
/// is kept with its deletions (the split bound writes it into the DRAT
/// proof), otherwise its added lines alone.
fn question(cx: &mut Ctx, nv: usize, base: &[i32], extra: &[i32], steps: bool) -> Answer {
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
    if steps {
        crate::proof::init_captured_steps(&mut sub);
    } else {
        crate::proof::init_captured_proof(&mut sub);
    }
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
        20 if steps => Answer::UnsatSteps(crate::proof::drain_captured_steps(&mut sub)),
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
    match question(cx, top as usize, &st.base, &extra, false) {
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
            st.dir[d].rec = Some(Rec { j, lines, steps: Vec::new() });
            true
        }
        // (asked without steps: never)
        Answer::UnsatSteps(_) | Answer::Limit => false,
    }
}

/// After a cut, one question to a part in direction d: can at least j of its
/// literals be true (`low < j <= up`)? A model raises what the part is known
/// to reach; "no" is the bound j - 1, with the helper's proof and its
/// deletions for the DRAT proof. False when the pass has to end.
fn ask_at(cx: &mut Ctx, st: &mut State, d: usize, j: usize) -> bool {
    debug_assert!(st.dir[d].low < j && j <= st.dir[d].up);
    let m = st.m();
    let ys = st.lits(d);
    let mut extra: Vec<i32> = Vec::new();
    let Some(top) = add_counter(cx, &ys, j, st.vars.len() as i32, &mut extra) else {
        return false;
    };
    match question(cx, top as usize, &st.base, &extra, true) {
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
        Answer::UnsatSteps(steps) => {
            st.dir[d].up = j - 1;
            st.dir[d].rec = Some(Rec { j, lines: Vec::new(), steps });
            true
        }
        // (asked with steps: never)
        Answer::Unsat(_) | Answer::Limit => false,
    }
}

/// The shares of `cap` among the parts in direction d, for the questions
/// after a cut: as near to the parts' counted literals as what is known
/// allows, each at least what the part's best model reaches and at most its
/// bound, adding up to at most `cap`. The caller has the lows adding up to
/// at most cap and the bounds to more. A share is the part's literals times
/// p / (all the parts' literals), rounded down, for the largest p that
/// fits; what is left of cap goes one at a time to the parts in order.
fn shares(states: &[State], d: usize, cap: usize) -> Vec<usize> {
    let total: u128 = states.iter().map(|s| s.m() as u128).sum::<u128>().max(1);
    let at = |p: u128| -> (Vec<usize>, usize) {
        let v: Vec<usize> = states
            .iter()
            .map(|s| {
                let x = (p.saturating_mul(s.m() as u128) / total).min(usize::MAX as u128) as usize;
                x.clamp(s.dir[d].low, s.dir[d].up)
            })
            .collect();
        let sum = v.iter().sum();
        (v, sum)
    };
    // at(0) is the lows (at most cap); at(hi) has every share at its bound
    // or past cap, so more than cap
    let (mut lo, mut hi) = (0u128, (cap as u128 + 1).saturating_mul(total).saturating_add(1));
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if at(mid).1 <= cap {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let (mut v, mut sum) = at(lo);
    for (k, s) in states.iter().enumerate() {
        if sum >= cap {
            break;
        }
        if v[k] < s.dir[d].up {
            v[k] += 1;
            sum += 1;
        }
    }
    v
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
    /// The look for a cut, with `structpartscut` on and a set tried that
    /// was not the shape (the last one looked at).
    cut: Option<CutInfo>,
    /// The look for equal input literals, with `structpartsequiv` on and a
    /// set that was not the shape and has a counted literal in no kept
    /// clause.
    equiv: Option<EquivInfo>,
}

impl Report {
    fn text(&self, cx: &Ctx, before: u64) -> String {
        let need = |x: Option<usize>| x.map(|v| v.to_string()).unwrap_or_else(|| "-".to_string());
        let cut = match &self.cut {
            None => String::new(),
            Some(c) => format!(
                " cut={} cut_part_clauses={} cut_part_lits={} cut_layers={} cut_at={} cut_across={} cut_sides={}/{}",
                c.why, c.clauses, c.lits, c.layers, c.at, c.across, c.sides[0], c.sides[1]
            ),
        };
        let equiv = match &self.equiv {
            None => String::new(),
            Some(e) => format!(" equiv={} equiv_free={} equiv_linked={} equiv_swapped={} equiv_ticks={}", e.why, e.free, e.linked, e.swapped, e.ticks),
        };
        format!(
            "sets={} lits={} need={} need_negated={} parts={} free={} largest={} blocks_out={} vars_out={} clauses_out={} blocks_large={} sum={} sum_negated={} questions={} conflicts={} readers={} read_again={} ticks={}{}{}",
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
            *cx.work - before,
            cut,
            equiv
        )
    }
}

/// A constraint of the reading and the ones over the same literals or their
/// negations: `idx[d]` is the strongest in direction d.
struct Group {
    /// The counted literals: the constraint's as read, and with
    /// `structpartsequiv` each l of `swaps` replaced by its x, in l's place.
    lits: Vec<i32>,
    idx: [Option<usize>; 2],
    /// (`structpartsequiv`.) The literals the first split found in no kept
    /// clause, when the set was not the shape and they are at most
    /// `MAX_FREE`; when they are more, `many` is their number.
    free: Vec<i32>,
    many: usize,
    /// The exchanges made: (l, x), l a literal of the constraint as read and
    /// x the literal counted in its place (`equal_inputs`).
    swaps: Vec<(i32, i32)>,
}

/// The pass. `budget` is the work-clock count it may reach, `work` the
/// solver's tick counter, `read` what the readings have cost already that
/// are this pass's alone (for the line): the count reader's own where no
/// engine and no other pass uses it, and a second reading. `cut` is the
/// split bound's limit with `structpartscut` on (None with it off); a
/// refutation after a cut with a proof file leaves its DRAT lines in
/// `lifted`, for the stage to write once its own files are complete. `equiv`
/// is the limit of the look for equal input literals with `structpartsequiv`
/// on (None with it off).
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
    cut: Option<CutLimit>,
    equiv: Option<EquivLimit>,
    lifted: &mut Vec<Lifted>,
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
    let mut not_shaped: Vec<Group> = Vec::new();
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
        let mut group = Group { lits: reading.found[r].lits.clone(), idx: [Some(r), None], free: Vec::new(), many: 0, swaps: Vec::new() };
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
            // (the set is kept for the split bound, which is tried only once
            // every set was tried without it: where the pass answers today,
            // the option changes nothing. Its split is not kept: the next
            // set's split asks for its room as without the option, and the
            // cut splits again, charged; review of 2026-12-21). A set with no
            // part that has clauses has nothing to cut, and is not kept.
            // With `structpartsequiv` the set's counted literals in no kept
            // clause are kept with it when they are few (a list of at most
            // `MAX_FREE` literals, taken out of the split).
            if cut.is_some() && !sp.parts.is_empty() {
                if equiv.is_some() {
                    if sp.free.len() <= MAX_FREE {
                        group.free = sp.free;
                    } else {
                        group.many = sp.free.len();
                    }
                }
                not_shaped.push(group);
            }
            continue;
        }
        return solve(f, reading, derived, &group, sp, &mut cx, &mut rep, before, &ended);
    }
    // the split bound (option `structpartscut`): the sets in the order tried,
    // each with an input literal counted in place of an equal literal of the
    // encoding first where there is one (option `structpartsequiv`)
    if let Some(limit) = &cut {
        let mut equiv_ticks = 0u64;
        for mut group in not_shaped {
            if let (Some(own), true) = (&equiv, group.many != 0 || !group.free.is_empty()) {
                let mut info = EquivInfo { why: "none", free: group.free.len().max(group.many), ..EquivInfo::default() };
                let (ticks, bytes) = equiv_cost(f, group.lits.len(), group.free.len());
                // what the option may still charge: its own allowance, and
                // never past the solver's own limit
                let left = own.allowance.saturating_sub(equiv_ticks).min(own.ceiling.saturating_sub(*cx.work));
                if group.many != 0 {
                    info.why = "many";
                } else if cx.stop.load(Ordering::Relaxed) {
                    rep.equiv = Some(EquivInfo { ticks: equiv_ticks, ..info });
                    ended(&cx, &rep, "equiv");
                    return None;
                } else if ticks > left {
                    info.why = "limit";
                } else if !cx.room(bytes) {
                    rep.equiv = Some(EquivInfo { ticks: equiv_ticks, ..info });
                    ended(&cx, &rep, "equiv");
                    return None;
                } else {
                    let at = *cx.work;
                    *cx.work += ticks;
                    let (swaps, linked) = equal_inputs(f, &group.lits, &group.free, group.idx[1].is_some(), cx.work, left - ticks);
                    info.linked = linked;
                    info.swapped = swaps.len();
                    for &(l, x) in &swaps {
                        if let Some(at) = group.lits.iter().position(|&y| y == l) {
                            group.lits[at] = x;
                        }
                    }
                    if !swaps.is_empty() {
                        info.why = "taken";
                    }
                    group.swaps = swaps;
                    // the look's work is its own: the pass's limit moves
                    // with it, so that what follows has what it has
                    // without the option
                    let spent = *cx.work - at;
                    equiv_ticks += spent;
                    cx.budget = own.ceiling.min(cx.budget.saturating_add(spent));
                }
                rep.equiv = Some(EquivInfo { ticks: equiv_ticks, ..info });
            }
            // the look for a cut. A set with literals exchanged is tried
            // first, inside what is left of the option's own limit; when
            // that gives no cut the exchange is undone and the set as read
            // is tried, with the limit it has without the option
            loop {
                let exchanged = !group.swaps.is_empty();
                let (at, whole) = (*cx.work, cx.budget);
                if let (Some(own), true) = (&equiv, exchanged) {
                    cx.budget = whole.min(at.saturating_add(own.allowance.saturating_sub(equiv_ticks)));
                }
                let look = cut_look(f, &group.lits, &mut cx);
                cx.budget = whole;
                if let (Some(own), true) = (&equiv, exchanged && !cx.no_room && !matches!(look, CutLook::Taken(..))) {
                    for &(l, x) in &group.swaps {
                        if let Some(p) = group.lits.iter().position(|&y| y == x) {
                            group.lits[p] = l;
                        }
                    }
                    group.swaps.clear();
                    let spent = *cx.work - at;
                    equiv_ticks += spent;
                    cx.budget = own.ceiling.min(whole.saturating_add(spent));
                    if let Some(info) = &mut rep.equiv {
                        info.why = if matches!(look, CutLook::Short) { "cut-limit" } else { "back" };
                        info.ticks = equiv_ticks;
                    }
                    continue;
                }
                match look {
                    CutLook::Short => {
                        ended(&cx, &rep, "cut");
                        return None;
                    }
                    CutLook::NoPart => break,
                    CutLook::No(info) => {
                        rep.cut = Some(info);
                        break;
                    }
                    CutLook::Taken(sp, info, largest) => {
                        rep.cut = Some(info);
                        // the line's numbers are this set's, after the cut
                        rep.lits = group.lits.len();
                        rep.need = [group.idx[0].map(|i| reading.found[i].need as usize), group.idx[1].map(|i| reading.found[i].need as usize)];
                        rep.parts = sp.parts.len();
                        rep.free = sp.free.len();
                        rep.blocks_out = sp.blocks_out;
                        rep.vars_out = sp.vars_out;
                        rep.clauses_out = sp.clauses_out;
                        rep.blocks_large = sp.blocks_large;
                        rep.largest = largest;
                        // the cut's own limit, from here, never past the solver's
                        cx.budget = limit.ceiling.min(cx.work.saturating_add(limit.allowance));
                        return solve_cut(f, reading, derived, &group, sp, &mut cx, &mut rep, before, &ended, lifted);
                    }
                }
            }
        }
    }
    // not the shape: fewer than two parts with clauses, or one of them is
    // most of the formula
    println!("c structparts status={} {}", if rep.parts >= 2 { "one-large-part" } else { "one-part" }, rep.text(&cx, before));
    None
}

/// What the look for a cut on one set of counted literals gave (`cut_look`).
enum CutLook {
    /// A piece of the look does not fit the limit, the run is told to stop,
    /// or there is no room for its tables.
    Short,
    /// The split has no part with clauses.
    NoPart,
    /// A cut was looked at and is not taken (`CutInfo::why` says why).
    No(CutInfo),
    /// A cut is taken: the split after it, and the clauses of its largest
    /// part.
    Taken(Split, CutInfo, u64),
}

/// The split of a set of counted literals and the look for a cut in its part
/// with the most clauses (option `structpartscut`). Each piece is charged
/// before it is made: the split, the part's literals counted (a step a
/// clause), and the cut in one piece.
fn cut_look(f: &Formula, lits: &[i32], cx: &mut Ctx) -> CutLook {
    let (ticks, bytes) = split_cost(f, lits.len());
    if cx.over(ticks) || !cx.room(bytes) {
        return CutLook::Short;
    }
    *cx.work += ticks;
    let sp = split(f, lits);
    let Some(k) = (0..sp.parts.len()).rev().max_by_key(|&k| sp.parts[k].clauses.len()) else {
        return CutLook::NoPart;
    };
    let count = sp.parts[k].clauses.len() as u64;
    if cx.over(count) {
        return CutLook::Short;
    }
    *cx.work += count;
    let part_lits: u64 = sp.parts[k].clauses.iter().map(|&i| f.clause(i as usize).len() as u64).sum();
    let (ticks, bytes) = cut_cost(f, part_lits, count, sp.parts[k].lits.len());
    if cx.over(ticks) || !cx.room(bytes) {
        return CutLook::Short;
    }
    *cx.work += ticks;
    let (sp, taken, mut info) = cut_part(f, sp, k);
    let largest = sp.parts.iter().map(|p| p.clauses.len() as u64).max().unwrap_or(0);
    if taken && !(sp.parts.len() >= 2 && CUT_PART * largest <= f.len() as u64) {
        info.why = "unshaped";
    }
    if info.why != "taken" {
        return CutLook::No(info);
    }
    CutLook::Taken(sp, info, largest)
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
    let n = group.lits.len();
    let free = sp.free.len();
    let mut states = match prepare(f, derived, &sp, cx, rep, before, ended) {
        Ok(states) => states,
        Err(answer) => return answer,
    };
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

/// The parts in their own variable numbers and a first model of each: the
/// start of steps 3 to 5, for separate parts and after a cut. Err holds what
/// the caller returns: the pass ended (its line written), or a part without
/// a model refuted the formula.
fn prepare(f: &Formula, derived: &mut Derived, sp: &Split, cx: &mut Ctx, rep: &Report, before: u64, ended: &dyn Fn(&Ctx, &Report, &str)) -> Result<Vec<State>, Option<Vec<bool>>> {
    let nv = f.vars.max(0) as usize;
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
        return Err(None);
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
        match question(cx, pv, &states[k].base, &[], false) {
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
                return Err(refute_part(derived, &states[k], lines, cx, rep, before));
            }
            // (asked without steps: never)
            Answer::UnsatSteps(_) | Answer::Limit => {
                ended(cx, rep, "first-models");
                return Err(None);
            }
        }
    }
    Ok(states)
}

/// What `write_swaps` writes, in terms and in bytes (option
/// `structpartsequiv`): nothing where no literal was exchanged.
fn swaps_cost(group: &Group) -> (u64, u64) {
    if group.swaps.is_empty() {
        return (0, 0);
    }
    let (n, k) = (group.lits.len() as u64, group.swaps.len() as u64);
    // a link of three terms and its place in the sum for every exchange, the
    // sum's own line, and the check's line over every counted literal; the
    // bytes: the list of the literals, and the two lines, a term of at most
    // 24 bytes in a string that grows by doubling
    (5 * k + n + 4, 48 * (k + n + 4) + 8 * n)
}

/// The constraint of direction d over the exchanged literals (module text,
/// "An input literal counted in place of an equal literal of the encoding";
/// the checked reference is tools/parts_toy_proof.py, `prove_swap`). For
/// every exchange (l, x) the clause "l implies x" (for the negated literals:
/// "x implies l") is a `rup` line, which unit propagation over the formula's
/// clauses gives; the constraint as read (`card`) and the links are added up
/// in one `pol` line, in which l and its negation cancel; and an `e` line
/// checks that the sum is "at least `need` of the group's literals", the
/// constraint every later line is written for. Returns the id of that
/// constraint; without an exchange that is `card`, and nothing is written.
fn write_swaps(w: &mut Writer, card: u64, group: &Group, d: usize, need: i64) -> std::io::Result<u64> {
    if group.swaps.is_empty() {
        return Ok(card);
    }
    let mut expr = format!("{}", card);
    for &(l, x) in &group.swaps {
        let id = if d == 0 { w.rup(&[-l, x])? } else { w.rup(&[l, -x])? };
        expr.push_str(&format!(" {} +", id));
    }
    let id = w.pol(&expr)?;
    let lits: Vec<i32> = group.lits.iter().map(|&l| if d == 0 { l } else { -l }).collect();
    w.equals_card(&lits, need, id)?;
    Ok(id)
}

/// A part whose own clauses have no model: the helper's lines, by the
/// formula's variable numbers, refute the formula.
fn refute_part(derived: &mut Derived, st: &State, lines: Vec<Vec<i32>>, cx: &mut Ctx, rep: &Report, before: u64) -> Option<Vec<bool>> {
    let cost = lines.iter().map(|l| l.len() as u64 + 1).sum::<u64>() + 1;
    if cx.work.saturating_add(cost) > cx.budget {
        println!("c structparts status=no-budget-for-proof where=part {}", rep.text(cx, before));
        return None;
    }
    // the room for the empty clause and, with a proof, its kept line,
    // before the first line of the refutation (bead 8e2)
    if !derived.room_for(1) {
        cx.no_room = true;
        println!("c structparts status=no-room where=part {}", rep.text(cx, before));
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
    // (a literal is exchanged only for the split bound: `refute_cut`)
    debug_assert!(group.swaps.is_empty());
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
    // and the room for the empty clause and, with a proof, its kept line,
    // before the first line of the refutation (bead 8e2)
    if !derived.room_for(1) {
        cx.no_room = true;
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

/// Steps 3 and 4 after a cut (module text, "The split bound"): the parts'
/// first models, then in each direction the questions aimed at what would
/// refute, until the parts' bounds and the free literals add up to less than
/// the constraint needs (refuted) or their models to as much (no
/// refutation: the pass ends `open where=cut`, nothing derived).
#[allow(clippy::too_many_arguments)]
fn solve_cut(
    f: &Formula,
    reading: &mut Reading,
    derived: &mut Derived,
    group: &Group,
    sp: Split,
    cx: &mut Ctx,
    rep: &mut Report,
    before: u64,
    ended: &dyn Fn(&Ctx, &Report, &str),
    lifted: &mut Vec<Lifted>,
) -> Option<Vec<bool>> {
    let free = sp.free.len();
    let mut states = match prepare(f, derived, &sp, cx, rep, before, ended) {
        Ok(states) => states,
        Err(answer) => return answer,
    };
    let needs = [group.idx[0].map(|i| reading.found[i].need as usize), group.idx[1].map(|i| reading.found[i].need as usize)];
    for d in 0..2 {
        let Some(need) = needs[d] else { continue };
        for st in states.iter_mut() {
            st.dir[d].up = st.m();
        }
        // what the parts' bounds may add up to, every free literal true; with
        // the free literals alone reaching `need` there is nothing to refute
        let Some(cap) = need.checked_sub(free + 1) else { continue };
        loop {
            let up: usize = states.iter().map(|s| s.dir[d].up).sum();
            rep.sum[d] = free + up;
            if up <= cap {
                return refute_cut(reading, derived, group, &sp, &mut states, d, cx, rep, before, ended, lifted);
            }
            if states.iter().map(|s| s.dir[d].low).sum::<usize>() > cap {
                // the parts' models reach what the constraint needs
                rep.sum[d] = free + states.iter().map(|s| s.dir[d].low).sum::<usize>();
                break;
            }
            // the shares: a search over p, a few dozen sums over the parts
            let cost = 128 * states.len() as u64 + 64;
            if cx.over(cost) {
                ended(cx, rep, if d == 0 { "cut-bounds" } else { "cut-bounds-negated" });
                return None;
            }
            *cx.work += cost;
            let share = shares(&states, d, cap);
            // the part with the most room between its share and its best
            // model, of two alike the first: a part whose share is its best
            // model would be asked one more than that, the step-by-step
            // question, which ends on its maximum plus one (on 1-ZC-512-K-60,
            // which has a model, a half was asked so up to "at least 32 of
            // 255" and ran into the limit, while a model of the other half
            // would have shown at once that nothing can be refuted)
            let Some(k) = (0..states.len()).filter(|&k| share[k] < states[k].dir[d].up).max_by_key(|&k| (share[k] - states[k].dir[d].low, std::cmp::Reverse(k))) else {
                // (never: the shares add up to at most cap, the bounds to more)
                ended(cx, rep, "cut-bounds");
                return None;
            };
            if !ask_at(cx, &mut states[k], d, share[k] + 1) {
                ended(cx, rep, if d == 0 { "cut-bounds" } else { "cut-bounds-negated" });
                return None;
            }
        }
    }
    println!("c structparts status=open where=cut {}", rep.text(cx, before));
    None
}

/// A 64-bit hash of a clause with its literals sorted: what tells, among the
/// helper's deletions, the clauses of its input (`Lifted::input`).
fn clause_hash(lits: &mut [i32]) -> u64 {
    lits.sort_unstable();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &l in lits.iter() {
        h ^= l as u32 as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        h ^= h >> 29;
    }
    h ^ (lits.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// A bounded part's lines for the DRAT proof after a cut (CONVENTIONS, "The
/// parts pass", the split bound). The helper's proof with its deletions, in
/// its own numbers (the part's variables 1..p, then its counter's); in the
/// proof the part's variable k is `vars[k - 1]` and the counter's p + t is
/// `base + t`. Every line gets `unit`, "the part does not reach its
/// threshold" (-s(m,J)), and the lines end with `unit` alone. A deletion of
/// a clause of the helper's input (`input`: their hashes, sorted) is left
/// out: lifted, it names a clause the proof never had, unless it holds
/// -s(m,J) (`top`, the helper's number of s(m,J)), and then it is a clause
/// of F' and is written.
pub struct Lifted {
    steps: Vec<crate::proof::Step>,
    vars: Vec<i32>,
    base: i32,
    unit: i32,
    top: i32,
    input: Vec<u64>,
}

/// Not in kissat. The split bound's lines, written into the solver's DRAT
/// proof once the stage's VeriPB file and F' are complete (src/structure.rs,
/// at the end of the stage). Returns the units, for the solver: each is
/// implied by F' and the lines before it, and with the clause "one of the
/// parts reaches its threshold" of F' they are the empty clause. The
/// termination flag is looked at every 4,096 lines (a part can have
/// millions): told to stop, it ends at once and returns the units of the
/// parts whose lines were written whole, so the search starts without the
/// refutation and ends as it was told (review round 2b).
pub fn write_lifted(solver: &mut crate::internal::Solver, lifted: Vec<Lifted>) -> Vec<i32> {
    use crate::proof::Step;
    let mut units = Vec::with_capacity(lifted.len());
    let mut line: Vec<i32> = Vec::new();
    let mut sorted: Vec<i32> = Vec::new();
    let mut n = 0u64;
    for part in lifted {
        let mut whole = true;
        let p = part.vars.len() as i32;
        let name = |l: i32| -> i32 {
            let v = l.abs();
            let g = if v <= p { part.vars[v as usize - 1] } else { part.base + (v - p) };
            if l > 0 {
                g
            } else {
                -g
            }
        };
        for step in part.steps {
            n += 1;
            if n % 4096 == 0 && solver.termination.flagged.load(Ordering::Relaxed) {
                whole = false;
                break;
            }
            let (add, lits) = match step {
                Step::Add(lits) => (true, lits),
                Step::Delete(lits) => (false, lits),
            };
            // (the helper's empty clause is the unit below)
            if lits.is_empty() {
                continue;
            }
            // a clause the unit s(m,J) satisfies: lifted, a tautology
            if lits.contains(&part.top) {
                continue;
            }
            let holds_unit = lits.contains(&-part.top);
            if !add && !holds_unit {
                sorted.clear();
                sorted.extend_from_slice(&lits);
                if part.input.binary_search(&clause_hash(&mut sorted)).is_ok() {
                    continue;
                }
            }
            line.clear();
            line.extend(lits.iter().map(|&l| name(l)));
            if !holds_unit {
                line.push(part.unit);
            }
            if add {
                crate::proof::add_external_lits_to_proof(solver, &line);
            } else {
                crate::proof::delete_external_from_proof(solver, &line);
            }
        }
        // (a part cut short has no unit, and no later part is begun)
        if !whole {
            break;
        }
        crate::proof::add_external_lits_to_proof(solver, &[part.unit]);
        units.push(part.unit);
    }
    units
}

/// The counter of "at least jt of `ys`" (the formula's literals of one part
/// in one direction) in the stage's VeriPB proof, from `next_var + 1`: the
/// definitions D1 and D2 of every variable (`red`) and its clauses C1 to C4
/// (`pol`), the clauses pushed to `kept` with their ids for F'. The same
/// lines as `write_bound`'s first two loops, kept instead of deleted.
/// Returns the id of D2(m, jt) and the proof's number of s(m, jt).
fn write_counter(w: &mut Writer, ys: &[i32], jt: usize, next_var: &mut i32, kept: &mut Vec<(Vec<i32>, u64)>, stop: &AtomicBool) -> std::io::Result<(u64, i32)> {
    let m = ys.len();
    let c = Counter::new(m, jt, *next_var);
    *next_var = c.top;
    let cell = |i: usize, j: usize| i * (jt + 1) + j;
    let stopped = || -> std::io::Result<()> {
        if stop.load(Ordering::Relaxed) {
            return Err(std::io::Error::new(std::io::ErrorKind::Interrupted, "told to stop while a proof was written"));
        }
        Ok(())
    };
    let mut d1 = vec![0u64; (m + 1) * (jt + 1)];
    let mut d2 = vec![0u64; (m + 1) * (jt + 1)];
    let mut terms: Vec<(i64, i32)> = Vec::with_capacity(m + 1);
    for i in 1..=m {
        stopped()?;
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
        }
    }
    for i in 1..=m {
        stopped()?;
        let y = ys[i - 1];
        for j in Counter::band(m, jt, i) {
            let s = c.at(i, j);
            let a = c.at(i - 1, j);
            if a != 0 {
                kept.push((vec![s, -a], w.pol(&format!("{} {} + {} + s", d1[cell(i - 1, j)], d2[cell(i, j)], lit_str(y)))?));
                kept.push((vec![-s, a, y], w.pol(&format!("{} {} + s", d1[cell(i, j)], d2[cell(i - 1, j)]))?));
            } else {
                let mut e = format!("{}", d1[cell(i, j)]);
                for &t in &ys[..i - 1] {
                    e.push_str(&format!(" {} +", lit_str(-t)));
                }
                e.push_str(" s");
                kept.push((vec![-s, y], w.pol(&e)?));
            }
            if j >= 2 {
                let b = c.at(i - 1, j - 1);
                kept.push((vec![s, -y, -b], w.pol(&format!("{} {} + s", d1[cell(i - 1, j - 1)], d2[cell(i, j)]))?));
                kept.push((vec![-s, b], w.pol(&format!("{} {} + {} + s", d1[cell(i, j)], d2[cell(i - 1, j - 1)], lit_str(-y)))?));
            } else {
                let mut e = format!("{}", d2[cell(i, j)]);
                for &t in &ys[..i - 1] {
                    e.push_str(&format!(" {} +", lit_str(t)));
                }
                e.push_str(" s");
                kept.push((vec![s, -y], w.pol(&e)?));
            }
        }
    }
    Ok((d2[cell(m, jt)], c.at(m, jt)))
}

/// After a cut: every bounded part's bound and the free literals add up to
/// less than the constraint needs in direction d. Without a proof file the
/// helper's word is the answer, as for separate parts. With one, the stage's
/// VeriPB file gets the constraint's own proof, each bounded part's counter
/// (`write_counter`: its clauses go into F'), the sum of the constraint and
/// the counters' D2(m, J), and from it the clause "one of the parts reaches
/// its threshold", s_1 v .. v s_k, into F' too; the helper's lines go to the
/// DRAT proof (`Lifted`, handed to the stage in `lifted`), which then ends
/// in the units -s_1 .. -s_k. F' gets no empty clause: the DRAT proof's
/// empty clause comes from the search, at the root. Everything is charged
/// before the first line, with a proof file or without one.
#[allow(clippy::too_many_arguments)]
fn refute_cut(
    reading: &mut Reading,
    derived: &mut Derived,
    group: &Group,
    sp: &Split,
    states: &mut [State],
    d: usize,
    cx: &mut Ctx,
    rep: &Report,
    before: u64,
    ended: &dyn Fn(&Ctx, &Report, &str),
    lifted: &mut Vec<Lifted>,
) -> Option<Vec<bool>> {
    let idx = group.idx[d].expect("a direction without a constraint is never pushed");
    // the constraint's proof at the reader's plan, the counters' lines as
    // `write_bound` counts them, a term for every literal of the helper's
    // steps (and the lifted one and the end), the hashes of the helper's
    // input, and the sum
    let (swap_terms, swap_bytes) = swaps_cost(group);
    let mut cost = reading.terms(idx).saturating_add(group.lits.len() as u64 + 8).saturating_add(swap_terms);
    let mut bytes = (48 * (group.lits.len() as u64 + states.len() as u64 + 2)).saturating_add(swap_bytes);
    for st in states.iter() {
        cost = cost.saturating_add(match &st.dir[d].rec {
            Some(rec) => {
                let steps: u64 = rec.steps.iter().map(|s| match s { crate::proof::Step::Add(l) | crate::proof::Step::Delete(l) => l.len() as u64 + 2 }).sum();
                let input = (st.base.len() as u64).saturating_add(Counter::cells(st.m(), rec.j).saturating_mul(ENTRIES_A_VARIABLE));
                // the two tables of ids a cell, the counter's clauses kept for
                // F' (four a cell, a list of at most three literals each, and
                // its place in F's list), and the input's clauses and hashes
                bytes = bytes.saturating_add(Counter::cells(st.m(), rec.j).saturating_mul(16 + 4 * (64 + 32))).saturating_add(input.saturating_mul(16));
                bound_cost(st.m(), rec).saturating_add(steps).saturating_add(2 * input)
            }
            None => st.m() as u64,
        });
    }
    if cx.work.saturating_add(cost) > cx.budget {
        println!("c structparts status=no-budget-for-proof where=cut {}", rep.text(cx, before));
        return None;
    }
    if !cx.room(bytes) {
        println!("c structparts status=no-room where=proof {}", rep.text(cx, before));
        return None;
    }
    // without a proof file the empty clause is handed over: its room
    // first (bead 8e2; with a proof, the clauses below ask for theirs)
    if derived.proof.is_none() && !derived.room_for(1) {
        cx.no_room = true;
        println!("c structparts status=no-room where=proof {}", rep.text(cx, before));
        return None;
    }
    *cx.work += cost;
    if cx.stop.load(Ordering::Relaxed) {
        ended(cx, rep, "proof");
        return None;
    }
    let note = format!("structparts refuted after a cut: {} parts allow {} of {} literals, the constraint needs {}", states.len(), rep.sum[d], group.lits.len(), reading.found[idx].need);
    let Some(mut w) = derived.proof.take() else {
        // a run without a proof file: the helper's word is the answer
        derived.add(&[], 0);
        derived.notes.push(note);
        println!("c structparts status=refuted where=cut proof=none {}", rep.text(cx, before));
        return None;
    };
    let mut next_var = derived.last_var;
    let mut counted = 0u64;
    let mut kept: Vec<(Vec<i32>, u64)> = Vec::new();
    let mut pending: Vec<Lifted> = Vec::new();
    let written = (|| -> std::io::Result<bool> {
        let Some(card) = reading.prove(idx, &mut w, &mut next_var, u64::MAX, &mut counted) else {
            return Ok(false);
        };
        // (with `structpartsequiv`: the constraint over the exchanged literals)
        let card = write_swaps(&mut w, card, group, d, reading.found[idx].need as i64)?;
        let mut expr = format!("{}", card);
        let mut tops: Vec<i32> = Vec::new();
        for st in states.iter_mut() {
            let ys = st.global(d);
            match st.dir[d].rec.take() {
                Some(rec) => {
                    let base = next_var;
                    let (d2, top) = write_counter(&mut w, &ys, rec.j, &mut next_var, &mut kept, cx.stop)?;
                    expr.push_str(&format!(" {} +", d2));
                    tops.push(top);
                    // the helper's input, by its own numbers: the part's
                    // clauses, the counter's and the unit s(m,J)
                    let c = Counter::new(st.m(), rec.j, st.vars.len() as i32);
                    let mut flat: Vec<i32> = Vec::new();
                    c.clauses(&st.lits(d), &mut flat);
                    let mut input: Vec<u64> = Vec::new();
                    let mut one: Vec<i32> = Vec::new();
                    for &l in st.base.iter().chain(flat.iter()) {
                        if l == 0 {
                            input.push(clause_hash(&mut one));
                            one.clear();
                        } else {
                            one.push(l);
                        }
                    }
                    let helper_top = c.at(st.m(), rec.j);
                    input.push(clause_hash(&mut [helper_top]));
                    input.sort_unstable();
                    pending.push(Lifted { steps: rec.steps, vars: st.vars.clone(), base, unit: -top, top: helper_top, input });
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
        // the sum says sum of (m - J + 1) s >= a positive number: one of the
        // parts reaches its threshold
        let id = w.rup(&tops)?;
        kept.push((tops, id));
        w.flush()?;
        Ok(true)
    })();
    derived.last_var = next_var;
    derived.proof = Some(w);
    match written {
        Ok(true) => {
            // F' gets the counters' clauses and the clause of the sum only now,
            // when every line is written (a stop before leaves the lines in the
            // proof and nothing in F'), and only with the room for every one
            // of them and their kept lines (bead 8e2): without it, the same
            // as a stop
            if !derived.room_for(kept.len()) {
                cx.no_room = true;
                println!("c structparts status=no-room where=proof {}", rep.text(cx, before));
                return None;
            }
            // (moved, not copied as `Derived::add` would: the same steps)
            for (c, id) in kept {
                if let (Some(w), true) = (derived.proof.as_mut(), id != 0) {
                    w.keep(id);
                }
                if c.is_empty() {
                    derived.refuted = true;
                }
                derived.clauses.push(c);
            }
            if !pending.is_empty() {
                derived.refuted = true;
            }
            derived.notes.push(note);
            *lifted = pending;
            println!("c structparts status=refuted where=cut {}", rep.text(cx, before));
        }
        _ if cx.stop.load(Ordering::Relaxed) => ended(cx, rep, "proof"),
        _ => println!("c structparts status=proof-failed where=cut {}", rep.text(cx, before)),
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
            match question(cx, top as usize, &st.base, &extra, false) {
                Answer::Model(mut model) => {
                    model.truncate(st.vars.len() + 1);
                    model
                }
                // the part reaches a and b and nothing between them
                Answer::Unsat(_) => {
                    open(cx, "gap");
                    return None;
                }
                // (asked without steps: never)
                Answer::UnsatSteps(_) | Answer::Limit => {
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

    /// "not both" along the path a..a+n-1
    fn path(a: i32, n: i32) -> Vec<Vec<i32>> {
        (0..n - 1).map(|i| vec![-(a + i), -(a + i + 1)]).collect()
    }

    #[test]
    fn a_path_is_cut_in_the_middle() {
        // the path 1..16: the searches run from 1 to 16 and back, sixteen
        // layers of one vertex, and every boundary is crossed by one clause;
        // the middle one has eight counted literals on each side
        let f = formula(&path(1, 16));
        let lits: Vec<i32> = (1..=16).collect();
        let sp = split(&f, &lits);
        assert_eq!(sp.parts.len(), 1);
        let (sp, taken, info) = cut_part(&f, sp, 0);
        assert!(taken, "{}", info.why);
        assert_eq!((info.layers, info.at, info.across, info.sides), (16, 7, 1, [8, 8]));
        assert_eq!(sp.parts.len(), 2);
        assert!(sp.free.is_empty());
        // the halves: seven clauses each, the clause across left out
        let mut halves: Vec<Vec<i32>> = sp.parts.iter().map(|p| p.lits.clone()).collect();
        halves.sort();
        assert_eq!(halves, vec![(1..=8).collect::<Vec<i32>>(), (9..=16).collect::<Vec<i32>>()]);
        assert!(sp.parts.iter().all(|p| p.clauses.len() == 7));
        assert!(sp.parts.iter().all(|p| !p.clauses.contains(&7)), "the clause (-8 v -9) is the eighth");
    }

    #[test]
    fn a_short_path_and_a_clique_are_not_cut() {
        // eight vertices: one clause of seven across is more than an eighth
        let f = formula(&path(1, 8));
        let sp = split(&f, &(1..=8).collect::<Vec<i32>>());
        let (sp, taken, info) = cut_part(&f, sp, 0);
        assert!(!taken);
        assert_eq!((info.why, info.across, info.sides), ("large", 1, [4, 4]));
        assert_eq!(sp.parts.len(), 1, "the split is given back as it was");
        // a clique of eight: two layers, one vertex and seven
        let mut clique = Vec::new();
        for a in 1..=8 {
            for b in a + 1..=8 {
                clique.push(vec![-a, -b]);
            }
        }
        let f = formula(&clique);
        let sp = split(&f, &(1..=8).collect::<Vec<i32>>());
        let (_, taken, info) = cut_part(&f, sp, 0);
        assert!(!taken);
        assert_eq!((info.why, info.layers), ("uneven", 2));
    }

    #[test]
    fn a_counted_literal_with_all_its_clauses_across_is_free() {
        // two paths of eight joined through vertex 17, which has no other
        // clause: the layers put 17 on one side and its two clauses across
        // the boundary next to it, or the cut elsewhere leaves it in a side
        let mut cl = path(1, 8);
        cl.extend(path(9, 8));
        cl.push(vec![-8, -17]);
        cl.push(vec![-17, -9]);
        let f = formula(&cl);
        let lits: Vec<i32> = (1..=17).collect();
        let sp = split(&f, &lits);
        let (sp, taken, info) = cut_part(&f, sp, 0);
        assert!(taken, "{}", info.why);
        // every counted literal is in exactly one part or free
        let mut seen: Vec<i32> = sp.parts.iter().flat_map(|p| p.lits.iter().copied()).chain(sp.free.iter().copied()).collect();
        seen.sort();
        assert_eq!(seen, lits);
        assert_eq!(info.across, 1);
    }

    fn state(m: usize, low: usize, up: usize) -> State {
        let mut st = State { vars: Vec::new(), base: Vec::new(), ys: (1..=m as i32).collect(), dir: [Dir::default(), Dir::default()] };
        st.dir[0].low = low;
        st.dir[0].up = up;
        st
    }

    #[test]
    fn the_shares_follow_the_parts_sizes_and_what_is_known() {
        // two halves of 256 under a cap of 66 (at least 67 wanted): 33 each,
        // whatever their first models reached
        let s = [state(256, 25, 256), state(256, 28, 256)];
        assert_eq!(shares(&s, 0, 66), vec![33, 33]);
        // a cap of 64: 32 each; of 65: 33 and 32
        assert_eq!(shares(&s, 0, 64), vec![32, 32]);
        assert_eq!(shares(&s, 0, 65), vec![33, 32]);
        // a part that has shown 40 keeps 40, the other gets the rest
        let s = [state(256, 40, 256), state(256, 25, 256)];
        assert_eq!(shares(&s, 0, 66), vec![40, 26]);
        // a part bounded at 30 never gets more
        let s = [state(256, 20, 30), state(256, 25, 256)];
        assert_eq!(shares(&s, 0, 66), vec![30, 36]);
        // by size: a part of 300 and one of 100 under 80
        let s = [state(300, 0, 300), state(100, 0, 100)];
        assert_eq!(shares(&s, 0, 80), vec![60, 20]);
        // the shares add up to at most cap, and some share is below its bound
        for cap in 0..200 {
            let s = [state(100, 0, 100), state(60, 10, 50), state(7, 3, 7)];
            if s.iter().map(|x| x.dir[0].low).sum::<usize>() > cap || s.iter().map(|x| x.dir[0].up).sum::<usize>() <= cap {
                continue;
            }
            let v = shares(&s, 0, cap);
            assert!(v.iter().sum::<usize>() <= cap, "cap {}: {:?}", cap, v);
            assert!(v.iter().zip(s.iter()).all(|(&x, st)| st.dir[0].low <= x && x <= st.dir[0].up), "cap {}: {:?}", cap, v);
            assert!(v.iter().zip(s.iter()).any(|(&x, st)| x < st.dir[0].up), "cap {}: {:?}", cap, v);
        }
    }

    #[test]
    fn the_drat_lines_stop_when_the_run_is_told_to() {
        // review round 2b: a part's lines are millions on the targets; told
        // to stop, the writing ends within 4,096 lines and no unit is handed
        // over for a part cut short
        use crate::proof::Step;
        let part = || Lifted {
            // the part's variables 1 and 2 are the formula's 5 and 6, the
            // counter's 3 is the proof's 101; the unit is -101
            steps: (0..10_000).map(|i| if i % 2 == 0 { Step::Add(vec![1, -3]) } else { Step::Delete(vec![1, -3]) }).collect(),
            vars: vec![5, 6],
            base: 100,
            unit: -101,
            top: 3,
            input: Vec::new(),
        };
        let mut solver = Box::new(crate::internal::init());
        crate::proof::init_captured_proof(&mut solver);
        solver.termination.flagged.store(true, Ordering::Relaxed);
        let units = write_lifted(&mut solver, vec![part()]);
        let lines = crate::proof::take_captured_proof(&mut solver);
        assert!(units.is_empty(), "a unit for a part cut short");
        assert!(lines.len() < 4096, "{} lines written after the stop", lines.len());
        // not told to stop: every added line (the clause holds -s(m,J), so
        // it is written as it is: 5 v -101), then the unit
        let mut solver = Box::new(crate::internal::init());
        crate::proof::init_captured_proof(&mut solver);
        let units = write_lifted(&mut solver, vec![part()]);
        let lines = crate::proof::take_captured_proof(&mut solver);
        assert_eq!(units, vec![-101]);
        assert_eq!(lines.len(), 5_001);
        assert_eq!(lines[0], vec![5, -101]);
        assert_eq!(lines[5_000], vec![-101]);
        crate::internal::release(*solver);
    }

    #[test]
    fn a_clause_hash_does_not_depend_on_the_order() {
        assert_eq!(clause_hash(&mut [3, -1, 2]), clause_hash(&mut [2, 3, -1]));
        assert_ne!(clause_hash(&mut [3, -1, 2]), clause_hash(&mut [3, 1, 2]));
        assert_ne!(clause_hash(&mut [1]), clause_hash(&mut [1, 1]));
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

    /// The path x1 - .. - x16 whose first vertex stands behind the first two
    /// states of a counter, as in the 1-ZC files: x17 is "x1 is false", x18
    /// is "x1 is true", and both go on into the counter's second layer (x19
    /// to x21) with x2. A block that reaches every counted variable stands
    /// for the rest of the counter (x22).
    fn first_state() -> Vec<Vec<i32>> {
        let mut c = path(1, 16);
        c.extend([vec![1, 17], vec![-1, 18], vec![17, 18], vec![-17, -18]]);
        c.extend([vec![-17, -2, 20], vec![-17, 2, 19], vec![-18, -2, 21], vec![-18, 2, 20]]);
        c.push(vec![19, 20, 21]);
        for v in 2..=16 {
            c.push(vec![-v, 19, 22]);
        }
        c.push(vec![17, 22]);
        c
    }

    fn counted() -> Vec<i32> {
        let mut lits: Vec<i32> = (2..=16).collect();
        lits.push(-17);
        lits
    }

    #[test]
    fn the_first_state_of_a_counter_is_free_and_its_input_is_left_out() {
        // what the pass has without the option: -x17 in no kept clause, and
        // x1 with its edge to x2 in the block that is left out
        let f = formula(&first_state());
        let sp = split(&f, &counted());
        assert_eq!(sp.free, vec![-17]);
        assert_eq!(sp.parts.len(), 1);
        assert_eq!(sp.parts[0].lits, (2..=16).collect::<Vec<i32>>());
        // the edge (-x1 v -x2) is left out: 14 edges are kept
        assert_eq!(sp.parts[0].clauses.len(), 14);
    }

    #[test]
    fn an_equal_input_literal_is_found_behind_the_first_state() {
        let f = formula(&first_state());
        let lits = counted();
        // "-x17 implies x1" is the clause (x1 v x17); "x1 implies -x17" is the
        // chain x1 -> x18 -> -x17, which the second scan finds
        let (mut work, left) = (0u64, u64::MAX);
        let (swaps, linked) = equal_inputs(&f, &lits, &[-17], true, &mut work, left);
        assert_eq!((swaps, linked), (vec![(-17, 1)], 1));
        assert_eq!(work, equiv_again(&f, 1), "the second scan was made, and charged");
        // with x1 counted in its place the path of 16 is one part, and no
        // literal is free
        let mut lits = lits;
        lits[15] = 1;
        let sp = split(&f, &lits);
        assert!(sp.free.is_empty());
        assert_eq!(sp.parts.len(), 1);
        assert_eq!(sp.parts[0].clauses.len(), 15);
        let (sp, taken, info) = cut_part(&f, sp, 0);
        assert!(taken, "{}", info.why);
        assert_eq!(info.sides, [8, 8]);
        assert_eq!(sp.parts.len(), 2);
    }

    #[test]
    fn the_constraint_as_read_alone_needs_one_implication() {
        // without (-x1 v x18) the literal x1 does not imply -x17: for the
        // constraint as read "-x17 implies x1" is enough, for its twin over
        // the negated literals it is not
        let clauses: Vec<Vec<i32>> = first_state().into_iter().filter(|c| c != &vec![-1, 18]).collect();
        let f = formula(&clauses);
        let lits = counted();
        let mut work = 0u64;
        assert_eq!(equal_inputs(&f, &lits, &[-17], false, &mut work, u64::MAX).0, vec![(-17, 1)]);
        assert_eq!(work, 0, "found by the first scan");
        assert!(equal_inputs(&f, &lits, &[-17], true, &mut work, u64::MAX).0.is_empty());
    }

    #[test]
    fn a_chain_is_not_followed_when_the_second_scan_does_not_fit() {
        let f = formula(&first_state());
        let lits = counted();
        let mut work = 0u64;
        let (swaps, linked) = equal_inputs(&f, &lits, &[-17], true, &mut work, equiv_again(&f, 1) - 1);
        assert!(swaps.is_empty());
        assert_eq!((linked, work), (1, 0));
    }

    #[test]
    fn a_state_of_the_counter_is_not_taken_for_an_input() {
        // without x1's own clauses x18 is still equal to -x17, by (x17 v x18)
        // and (-x17 v -x18); it has no clause among the inputs, and is left
        let clauses: Vec<Vec<i32>> = first_state().into_iter().filter(|c| !c.contains(&1) && !c.contains(&-1)).collect();
        let f = formula(&clauses);
        let mut work = 0u64;
        let (swaps, linked) = equal_inputs(&f, &counted(), &[-17], true, &mut work, u64::MAX);
        assert!(swaps.is_empty());
        assert_eq!(linked, 1);
    }

    #[test]
    fn an_input_with_no_clause_among_the_kept_inputs_is_left() {
        // x1's edge goes to x23, which is not counted: x1 is equal to -x17
        // and has no clause that would be kept with it counted
        let clauses: Vec<Vec<i32>> = first_state().into_iter().map(|c| if c == vec![-1, -2] { vec![-1, -23] } else { c }).collect();
        let f = formula(&clauses);
        let mut work = 0u64;
        assert!(equal_inputs(&f, &counted(), &[-17], true, &mut work, u64::MAX).0.is_empty());
        // a clause with another free literal is no such clause either
        let clauses: Vec<Vec<i32>> = first_state().into_iter().map(|c| if c == vec![-1, -2] { vec![-1, -24] } else { c }).collect();
        let f = formula(&clauses);
        let mut lits = counted();
        lits.push(24);
        assert!(equal_inputs(&f, &lits, &[-17, 24], true, &mut work, u64::MAX).0.is_empty());
    }

    #[test]
    fn an_input_is_counted_for_one_literal_only() {
        // two free literals, -x17 and -x25, both equal to x1 by clauses of
        // two literals: the first in the constraint's order gets it
        let mut clauses = first_state();
        clauses.extend([vec![1, 25], vec![-1, -25]]);
        let f = formula(&clauses);
        let mut lits = counted();
        lits.push(-25);
        let mut work = 0u64;
        let (swaps, linked) = equal_inputs(&f, &lits, &[-17, -25], true, &mut work, u64::MAX);
        assert_eq!((swaps, linked), (vec![(-17, 1)], 2));
        let (swaps, _) = equal_inputs(&f, &lits, &[-25, -17], true, &mut work, u64::MAX);
        assert_eq!(swaps, vec![(-25, 1)]);
    }

    #[test]
    fn an_input_two_clauses_away_is_found_both_ways() {
        // -x17 -> x18 -> x1 and x1 -> x18 -> -x17: the counter's first layer
        // with the clause (x1 v x17) written as (x1 v -x18)
        let clauses: Vec<Vec<i32>> = first_state().into_iter().map(|c| if c == vec![1, 17] { vec![1, -18] } else { c }).collect();
        let f = formula(&clauses);
        let mut work = 0u64;
        let (swaps, _) = equal_inputs(&f, &counted(), &[-17], true, &mut work, u64::MAX);
        assert_eq!(swaps, vec![(-17, 1)]);
    }

    #[test]
    fn the_exchanged_constraint_is_one_addition_away() {
        // the lines of `write_swaps` for both directions, as the toy proof
        // has them (tools/parts_toy_proof.py, `prove_swap`)
        let dir = std::env::temp_dir().join(format!("structparts-swaps-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("swaps.pbp");
        let mut w = Writer::create(path.to_str().unwrap(), 10).unwrap();
        let group = Group { lits: vec![2, 3, 1], idx: [Some(0), Some(1)], free: vec![-17], many: 0, swaps: vec![(-17, 1)] };
        let same = Group { lits: vec![2, 3, -17], idx: [Some(0), None], free: Vec::new(), many: 0, swaps: Vec::new() };
        assert_eq!(write_swaps(&mut w, 7, &same, 0, 2).unwrap(), 7, "nothing exchanged: the constraint as read");
        let a = write_swaps(&mut w, 7, &group, 0, 2).unwrap();
        let b = write_swaps(&mut w, 8, &group, 1, 1).unwrap();
        w.flush().unwrap();
        drop(w);
        let text = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = text.lines().filter(|l| l.starts_with("rup") || l.starts_with("pol") || l.starts_with("e ")).collect();
        assert_eq!(
            lines,
            vec![
                "rup 1 x17 1 x1 >= 1 ;",
                "pol 7 11 + ;",
                "e 1 x2 1 x3 1 x1 >= 2 : 12 ;",
                "rup 1 ~x17 1 ~x1 >= 1 ;",
                "pol 8 13 + ;",
                "e 1 ~x2 1 ~x3 1 ~x1 >= 1 : 14 ;",
            ]
        );
        assert_eq!((a, b), (12, 14));
        assert_eq!(swaps_cost(&same), (0, 0));
        std::fs::remove_file(&path).ok();
        std::fs::remove_dir(&dir).ok();
    }

    /// "at least k of ys" as a decision diagram, the root asserted
    /// (tests/structparts.rs, `at_least`).
    fn at_least(ys: &[i32], k: usize, top: &mut i32, out: &mut Vec<Vec<i32>>) {
        #[derive(Clone, Copy, PartialEq)]
        enum Kid {
            True,
            False,
            Var(i32),
        }
        fn node(i: usize, c: usize, ys: &[i32], top: &mut i32, out: &mut Vec<Vec<i32>>, memo: &mut crate::fixedhash::HashMap<(usize, usize), i32>) -> Kid {
            if c == 0 {
                return Kid::True;
            }
            if c > ys.len() - i {
                return Kid::False;
            }
            if let Some(&v) = memo.get(&(i, c)) {
                return Kid::Var(v);
            }
            *top += 1;
            let v = *top;
            memo.insert((i, c), v);
            let hi = node(i + 1, c - 1, ys, top, out, memo);
            let lo = node(i + 1, c, ys, top, out, memo);
            let with = |mut base: Vec<i32>, kid: Kid| {
                if let Kid::Var(q) = kid {
                    base.push(q);
                }
                base
            };
            if hi != Kid::True {
                out.push(with(vec![-v, -ys[i]], hi));
            }
            if lo != Kid::True {
                out.push(with(vec![-v, ys[i]], lo));
            }
            if hi != Kid::True && lo != Kid::True && !(hi == Kid::False && lo == Kid::False) {
                out.push(with(with(vec![-v], hi), lo));
            }
            Kid::Var(v)
        }
        match node(0, k, ys, top, out, &mut crate::fixedhash::HashMap::default()) {
            Kid::Var(root) => out.push(vec![root]),
            Kid::False => out.push(vec![]),
            Kid::True => {}
        }
    }

    fn triangle(a: i32) -> Vec<Vec<i32>> {
        vec![vec![-a, -a - 1], vec![-a, -a - 2], vec![-a - 1, -a - 2]]
    }

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        use crate::structure::testing::{assert_no_empty_clause_without_its_room, formula as built};
        // bead 8e2: a part without a model (`refute_part`), three triangles
        // of which 4 are asked for (`refute`), and a path of 16 of which 9
        // are asked for, refuted across its cut (`refute_cut`; with a proof
        // file it hands the counters' clauses and the clause of the sum, and
        // the DRAT lines of the helper, in place of the empty clause)
        let dead = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2], vec![-1, -3]];
        let cases: Vec<(&str, Vec<Vec<Vec<i32>>>, i32, usize, bool)> = vec![
            ("structparts-part", vec![dead, triangle(4), triangle(7)], 9, 2, false),
            ("structparts-sum", vec![triangle(1), triangle(4), triangle(7)], 9, 4, false),
            ("structparts-cut", vec![path(1, 16)], 16, 9, true),
        ];
        for (name, parts, n, k, cut) in cases {
            let mut clauses: Vec<Vec<i32>> = parts.iter().flatten().cloned().collect();
            let ys: Vec<i32> = (1..=n).collect();
            let mut top = n;
            at_least(&ys, k, &mut top, &mut clauses);
            let f = built(&clauses);
            let stop = AtomicBool::new(false);
            let lifted_count = std::cell::Cell::new(0usize);
            let pass = |d: &mut Derived| {
                let mut work = 0u64;
                let mut reading = crate::cardread::read(&f, u64::MAX, &mut work, &stop);
                let mut lifted = Vec::new();
                let limit = cut.then_some(CutLimit { allowance: u64::MAX, ceiling: u64::MAX });
                let model = run(&f, &mut reading, d, (0, 0), u64::MAX, &mut work, &stop, &|| false, limit, None, &mut lifted);
                assert!(model.is_none(), "{}: a model", name);
                // refuted: by an empty clause, or after a cut with a proof by the helper's lines
                assert_eq!(d.refuted, d.clauses.iter().any(|c| c.is_empty()) || !lifted.is_empty(), "{}: {:?}", name, d.notes);
                lifted_count.set(lifted.len());
            };
            assert_no_empty_clause_without_its_room(&f, name, None, &pass);
            if cut {
                // with a proof file and the room there, the cut's refutation is
                // the helper's lines; with the room for its clauses refused,
                // nothing is handed over and nothing is lifted
                let path = std::env::temp_dir().join(format!("sat13-{}-{}-kept.pbp", name, std::process::id()));
                for refused in [false, true] {
                    let w = Writer::create(path.to_str().unwrap(), f.len() as u64).unwrap();
                    let mut d = Derived { clauses: Vec::new(), proof: Some(w), refuted: false, notes: Vec::new(), last_var: f.vars };
                    let refuse = refused.then(|| crate::structure::RefuseRoomFor::from(1));
                    pass(&mut d);
                    let asked = refuse.as_ref().map(|r| r.asked());
                    drop(refuse);
                    if refused {
                        assert_eq!(asked, Some(1), "{}: asked once, for the kept clauses", name);
                        assert!(!d.refuted && d.clauses.is_empty() && lifted_count.get() == 0, "{}: handed over without the room", name);
                        assert!(d.proof.as_ref().unwrap().core.is_empty(), "{}: a line kept", name);
                    } else {
                        assert!(d.refuted && !d.clauses.is_empty() && lifted_count.get() > 0, "{}: not refuted with the room there", name);
                        assert!(d.clauses.iter().all(|c| !c.is_empty()), "{}: an empty clause with a proof file", name);
                    }
                }
                let _ = std::fs::remove_file(&path);
            }
        }
    }
}
