// Not in kissat: complete blocks of clauses read as twin classes of
// literals and written with one new variable each, before kissat's own
// variable addition in preprocessing (option `factortwin`, on by default
// since 2026-12-23, the owner's call; bead SAT-playground-d96.49; solver
// README, "Twin blocks written with new variables").
//
// Terms.  A *short* clause has at most `factortwinsize` literals (3 by
// default).  The *remainders* of a literal l are the short clauses that
// hold l, each with l taken out.  Two literals are *twins* when they have
// the same remainders.  A *twin class* L (at least two literals) with
// remainders R (at least two) is a *block*: the |L| x |R| clauses (l | r)
// for every l in L and r in R.  It is written with one new variable t as
//
//     (t | l)   for every l in L      (|L| binary clauses)
//     (-t | r)  for every r in R      (|R| clauses as long as the old ones)
//
// and the |L| x |R| old clauses are deleted.  Every old clause (l | r) is
// the resolvent of (t | l) and (-t | r) on t, so every model of the new
// formula is a model of the old one on the old variables, and every model
// of the old one extends to t (t = "some l of L is false").  In the DRAT
// proof (kissat's own proof module writes it, through the calls kissat's
// variable addition makes): the (t | l) are RAT on t, which no clause holds
// yet; the (-t | r) are RAT on -t, since every resolvent on t is an old
// clause (l | r), still there; the old clauses are deleted after all of a
// round's new clauses.  The new variable is an extension variable as
// kissat's variable addition makes them (`import::fresh_literal`); the
// model printed is the input's variables only, so nothing has to be
// extended for it.
//
// Example.  A = {a1, a2}, B = {b1, b2, b3} and the six clauses
// (-ai | -bj).  The remainders of -a1 and of -a2 are {-b1, -b2, -b3}: the
// two literals are twins, the class {-a1, -a2} with three remainders is a
// block of six clauses, and it is written as (t | -a1) (t | -a2)
// (-t | -b1) (-t | -b2) (-t | -b3).  A product block (-x | -y | -z) over
// x in X, y in Y, z in Z takes two rounds: in the first the -x are twins
// with the remainders {(-y | -z)}, and after it the -y are twins with the
// remainders {(-t | -z)}.
//
// What the step may do to the run.  Where its screen finds no class whose
// block would remove at least `factortwinmin` clauses it reads and changes
// nothing: the search is the one without it, with `ticks` and `work` of the
// work clock higher by the step's own work (the `work=` of its line).  The
// screen reads the solver in sparse mode, as it is, and writes only its own
// tables, kissat's `marks` (set and cleared again within one watch list)
// and the work clock.  Where a class qualifies the step enters kissat's
// dense mode (the occurrence lists kissat's variable addition uses),
// verifies each block exactly against those lists, rewrites, and resumes
// sparse mode; kissat's own variable addition then runs as always.
//
// Soundness rests on one check, made in dense mode on the lists and not on
// the screen's hashes: every literal of a class has exactly the remainders
// of the class's first literal (`verify`), so every clause (l | r) of the
// block is in the formula.  A block with one clause missing would make the
// new clauses imply a clause the formula does not, and could turn a
// formula with a model into one without (log/twin-2026-12-21/toy/, the
// control `bad`).  Literals of variables that are assigned, inactive,
// frozen for assumptions or held by the parity engine (`gauss.frozen`), and
// every literal that shares a short clause with such a variable, are in no
// class: the step touches no clause over such a variable.
//
// Work: one `Clock` for all of it, paid before the work it pays for, a
// piece the limit (`factortwinticks`, in thousands of ticks) does not cover
// refused whole.  Memory: every table is asked of `src/room.rs` before it is
// made (the step is a `room::Step`, so kissat's stop poll answers "stop"
// after a refused question), the lists of dense mode are connected with
// pushes that may be dropped (a drop ends the step before anything is
// rewritten), and the room for a round's new clauses is taken before the
// first of them.

use crate::internal::Solver;
use crate::literal::{idx, not};
use crate::reference::{Reference, INVALID_REF};
use crate::watch::{watch_is_binary, watch_lit, watch_ref};

/// Units of the step's own clock that make one tick of the solver's.  A
/// unit is a word of a watch list or of the clause store read, a literal
/// hashed, or an entry of a table written or looked up.
const UNITS_PER_TICK: u64 = 8;

/// The longest clause the step reads (the option's upper bound): a
/// remainder then has at most four literals, a key of four words.
const MAX_SIZE: u32 = 5;

/// A remainder as a key: its literals sorted, `NONE` after the last.
type Key = [u32; 4];

const NONE: u32 = u32::MAX;

/// A literal's count of remainders when it is in no class: it is over a
/// variable the step may not touch, or it shares a short clause with one.
const OUT: u32 = u32::MAX;

/// What a solver remembers about the step.
#[derive(Default)]
pub struct State {
    /// The step ran in this solver (it runs once).
    pub ran: bool,
}

/// The step's line, `c factortwin status=...`.
#[derive(Default)]
struct Report {
    status: &'static str,
    at: &'static str,
    /// Short clauses read by the first screen (each once).
    read: u64,
    /// Classes of the first screen whose block would remove at least
    /// `factortwinmin` clauses, the sum of those reductions (a block is seen
    /// from each of its sides, so a block can be counted more than once),
    /// and the largest of them.
    candidates: u64,
    estimate: u64,
    largest: u64,
    rounds: u64,
    blocks: u64,
    removed: u64,
    added: u64,
    work: u64,
    /// The step's own wall time, milliseconds.
    ms: u64,
}

impl Report {
    fn line(&self, size: u32) -> String {
        let mut s = format!("c factortwin status={}", self.status);
        if !self.at.is_empty() {
            s.push_str(&format!(" where={}", self.at));
        }
        s.push_str(&format!(
            " size={} read={} candidates={} estimate={} largest={} rounds={} blocks={} removed={} added={} work={} ms={}",
            size, self.read, self.candidates, self.estimate, self.largest, self.rounds, self.blocks, self.removed, self.added, self.work, self.ms
        ));
        s
    }
}

/// The step's work clock: paid before the work it pays for; the ticks go on
/// the solver's clock (`statistics.ticks`) as they are paid.
struct Clock {
    units: u64,
    limit: u64,
    ticked: u64,
}

impl Clock {
    fn new(limit_ticks: u64) -> Clock {
        Clock {
            units: 0,
            limit: limit_ticks.saturating_mul(UNITS_PER_TICK),
            ticked: 0,
        }
    }

    /// Pays `units` before the work; false, and nothing paid, when the limit
    /// does not cover them.
    fn pay(&mut self, solver: &mut Solver, units: u64) -> bool {
        let total = self.units.saturating_add(units);
        if total > self.limit {
            return false;
        }
        self.units = total;
        let ticks = total / UNITS_PER_TICK;
        solver.statistics.ticks += ticks - self.ticked;
        self.ticked = ticks;
        true
    }

    /// At the end: units that make no whole tick count as one.
    fn settle(&mut self, solver: &mut Solver) -> u64 {
        let ticks = self.units.div_ceil(UNITS_PER_TICK);
        solver.statistics.ticks += ticks - self.ticked;
        self.ticked = ticks;
        ticks
    }
}

#[inline(always)]
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A literal's hash; a clause's is the sum of its literals'.
#[inline(always)]
fn hash_of(lit: u32) -> u64 {
    mix(lit as u64 ^ 0x9e37_79b9_7f4a_7c15)
}

/// What a remainder (a clause's hash less the literal's) adds to the
/// literal's hash of its remainders.
#[inline(always)]
fn term(remainder: u64) -> u64 {
    mix(remainder ^ 0x2545_f491_4f6c_dd1d)
}

/// The screen's tables: for every literal the hash of its remainders and
/// their count (`OUT` when it is in no class), for every variable whether
/// the step may touch it.
struct Tables {
    hash: Vec<u64>,
    count: Vec<u32>,
    ok: Vec<bool>,
}

/// Bytes the tables of a screen and the marks of a round take for `lits`
/// literals.
fn bytes_of_tables(lits: u64) -> u64 {
    lits * (8 + 4 + 1) + lits / 2
}

/// The classes of `classes` for `lits` literals: the items, the members and
/// the classes, 16, 4 and 24 bytes at most a literal with a count of two or
/// more (`n` of them, at most `lits`).
fn bytes_of_classes(lits: u64) -> u64 {
    44 * lits
}

/// The dense mode's occurrence lists for the clauses of at most `size`
/// literals: two words a literal of a large clause and two of a binary
/// clause's two watches, four bytes a word.
fn bytes_of_lists(solver: &Solver, size: u32) -> u64 {
    let s = &solver.statistics;
    4 * 2 * (s.clauses_irredundant * size as u64 + 2 * s.clauses_binary)
}

impl Tables {
    fn new(lits: usize) -> Tables {
        Tables {
            hash: vec![0; lits],
            count: vec![0; lits],
            ok: vec![false; lits / 2],
        }
    }

    /// Back to zero for `lits` literals (more after a round made variables).
    fn reset(&mut self, lits: usize) {
        self.hash.clear();
        self.hash.resize(lits, 0);
        self.count.clear();
        self.count.resize(lits, 0);
        self.ok.clear();
        self.ok.resize(lits / 2, false);
    }

    #[inline(always)]
    fn add(&mut self, lit: u32, remainder: u64) {
        let l = lit as usize;
        if self.count[l] != OUT {
            self.hash[l] = self.hash[l].wrapping_add(term(remainder));
            self.count[l] += 1;
        }
    }
}

/// Whether the step may touch a clause over each variable.
fn fill_ok(solver: &Solver, ok: &mut [bool]) {
    for (v, slot) in ok.iter_mut().enumerate() {
        let f = solver.flags[v];
        *slot = f.active() && !f.frozen() && solver.values[2 * v] == 0 && !solver.gauss.frozen.get(v).copied().unwrap_or(false);
    }
}

/// The clause store's words: what a scan of it pays.
fn arena_units(solver: &Solver) -> u64 {
    solver.arena.size_wards() * crate::arena::WORDS_PER_WARD as u64
}

/// What a scan over every watch list pays: a unit for each list and
/// `per_word` for each word in it.
fn lists_units(solver: &Solver, per_word: u64) -> u64 {
    let mut units = 0u64;
    for lit in 0..solver.lits() as usize {
        units += 1 + per_word * solver.watches[lit].size() as u64;
    }
    units
}

/// The first screen, in sparse mode, reading only.  Binary clauses come
/// from the watch lists (each list holds the other literal of each of its
/// binary clauses; a second copy of a binary clause counts once, as
/// kissat's dense mode keeps one), the longer short clauses from one scan
/// of the clause store.  Returns the number of short clauses read, or None
/// when stopped.
fn screen_sparse(solver: &mut Solver, t: &mut Tables, size: u32) -> Option<u64> {
    let lits = solver.lits();
    fill_ok(solver, &mut t.ok);
    for lit in 0..lits {
        if !t.ok[idx(lit) as usize] {
            t.count[lit as usize] = OUT;
        }
    }
    let mut read = 0u64;
    for lit in 0..lits {
        if lit & 4095 == 4095 && crate::terminated!(solver, factortwin_terminated_1) {
            return None;
        }
        let v = solver.watches[lit as usize];
        let mut i = v.begin;
        while i < v.end {
            let w = solver.vectors.stack[i];
            if !watch_is_binary(w) {
                i += 2; // a large clause's two words in sparse mode
                continue;
            }
            i += 1;
            let other = watch_lit(w);
            if solver.marks[other as usize] != 0 {
                continue;
            }
            solver.marks[other as usize] = 1;
            if lit < other {
                read += 1;
            }
            if !t.ok[idx(other) as usize] {
                t.count[lit as usize] = OUT;
            } else {
                t.add(lit, hash_of(other));
            }
        }
        let mut i = v.begin;
        while i < v.end {
            let w = solver.vectors.stack[i];
            if !watch_is_binary(w) {
                i += 2;
                continue;
            }
            i += 1;
            solver.marks[watch_lit(w) as usize] = 0;
        }
    }
    if size >= 3 {
        read += scan_store(solver, t, size)?;
    }
    Some(read)
}

/// The clause store's irredundant clauses of three to `size` literals: the
/// clauses `connect` puts on the lists.
fn scan_store(solver: &mut Solver, t: &mut Tables, size: u32) -> Option<u64> {
    let last = solver.last_irredundant;
    let mut read = 0u64;
    let mut ref_: Reference = 0;
    let mut polled = 0u32;
    while (ref_ as u64) < solver.arena.size_wards() {
        polled = polled.wrapping_add(1);
        if polled & 65535 == 0 && crate::terminated!(solver, factortwin_terminated_1) {
            return None;
        }
        if last != INVALID_REF && ref_ > last {
            break;
        }
        let next = solver.arena.next_clause_ref(ref_);
        let c = solver.arena.clause(ref_);
        if c.garbage() || c.redundant() || c.size() > size {
            ref_ = next;
            continue;
        }
        read += 1;
        let lits = c.lits();
        let mut sum = 0u64;
        let mut clean = true;
        for &x in lits {
            sum = sum.wrapping_add(hash_of(x));
            clean &= t.ok[idx(x) as usize];
        }
        for &x in lits {
            if clean {
                t.add(x, sum.wrapping_sub(hash_of(x)));
            } else {
                t.count[x as usize] = OUT;
            }
        }
        ref_ = next;
    }
    Some(read)
}

/// A later screen, in dense mode, from the occurrence lists (binary watches
/// and connected short clauses, one word each).
fn screen_dense(solver: &mut Solver, t: &mut Tables) -> Option<()> {
    let lits = solver.lits();
    fill_ok(solver, &mut t.ok);
    for lit in 0..lits {
        if lit & 4095 == 4095 && crate::terminated!(solver, factortwin_terminated_1) {
            return None;
        }
        if !t.ok[idx(lit) as usize] {
            t.count[lit as usize] = OUT;
            continue;
        }
        let v = solver.watches[lit as usize];
        for i in v.begin..v.end {
            let w = solver.vectors.stack[i];
            if watch_is_binary(w) {
                let other = watch_lit(w);
                if t.ok[idx(other) as usize] {
                    t.add(lit, hash_of(other));
                } else {
                    t.count[lit as usize] = OUT;
                }
            } else {
                let c = solver.arena.clause(watch_ref(w));
                let mut sum = 0u64;
                let mut clean = true;
                for &x in c.lits() {
                    sum = sum.wrapping_add(hash_of(x));
                    clean &= t.ok[idx(x) as usize];
                }
                if clean {
                    t.add(lit, sum.wrapping_sub(hash_of(lit)));
                } else {
                    t.count[lit as usize] = OUT;
                }
            }
        }
    }
    Some(())
}

/// A twin class found by a screen: `members[start..start + len]`, with
/// `count` remainders each.
#[derive(Clone, Copy)]
struct Class {
    start: u32,
    len: u32,
    count: u32,
    reduction: u64,
}

/// What a block removes: |L| x |R| clauses become |L| + |R|.
fn reduction(lits: u64, count: u64) -> u64 {
    (lits * count).saturating_sub(lits + count)
}

/// The twin classes of a screen whose block removes at least `min`
/// clauses: literals in a class (count not `OUT`) with two remainders or
/// more, grouped by equal hash and count.  A group with a literal and its
/// negation is dropped (its "block" would make a unit).  `members` gets the
/// literals, `out` the classes, the largest reduction first, ties by the
/// smallest first literal.
fn classes(solver: &mut Solver, clock: &mut Clock, t: &Tables, min: u64, members: &mut Vec<u32>, out: &mut Vec<Class>) -> Result<(), &'static str> {
    members.clear();
    out.clear();
    let lits = solver.lits() as usize;
    let n = (0..lits).filter(|&l| t.count[l] != OUT && t.count[l] >= 2).count();
    if n < 2 {
        return Ok(());
    }
    let log = 64 - (n as u64).leading_zeros() as u64;
    if !clock.pay(solver, lits as u64 + n as u64 * (1 + log)) {
        return Err("limit");
    }
    // the items, the members and the classes, 16, 4 and 24 bytes at most:
    // asked for by the caller (`bytes_of_classes`), in the step's first
    // question for the first round
    let mut items: Vec<(u64, u32, u32)> = Vec::with_capacity(n);
    // reserved at their largest, so that they never grow past the question
    members.reserve_exact(n);
    out.reserve_exact(n / 2);
    for l in 0..lits {
        let c = t.count[l];
        if c != OUT && c >= 2 {
            items.push((t.hash[l], c, l as u32));
        }
    }
    items.sort_unstable();
    let mut found: Vec<(u64, u32, u32, u32)> = Vec::with_capacity(n / 2); // (reduction, first, start, len)
    let mut i = 0usize;
    while i < items.len() {
        let mut j = i + 1;
        while j < items.len() && items[j].0 == items[i].0 && items[j].1 == items[i].1 {
            j += 1;
        }
        let len = (j - i) as u64;
        let count = items[i].1 as u64;
        let red = reduction(len, count);
        // a run is sorted by literal, so a literal and its negation
        // (2v and 2v + 1) are neighbours
        let complementary = (i + 1..j).any(|p| items[p - 1].2 & 1 == 0 && items[p].2 == items[p - 1].2 + 1);
        if len >= 2 && red >= min && !complementary {
            let start = members.len() as u32;
            members.extend(items[i..j].iter().map(|item| item.2));
            found.push((red, items[i].2, start, len as u32));
        }
        i = j;
    }
    found.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    for &(red, _, start, len) in &found {
        let count = t.count[members[start as usize] as usize];
        out.push(Class { start, len, count, reduction: red });
    }
    Ok(())
}

/// The remainder that a watch of `lit`'s list stands for, in dense mode.
/// None when it can be no remainder of a block: a garbage clause, `lit` not
/// exactly once in the clause, or a clause longer than a key holds.
fn key_of(solver: &Solver, lit: u32, w: u32) -> Option<Key> {
    let mut key = [NONE; 4];
    if watch_is_binary(w) {
        key[0] = watch_lit(w);
        return Some(key);
    }
    let c = solver.arena.clause(watch_ref(w));
    if c.garbage() {
        return None;
    }
    let mut n = 0usize;
    let mut found = 0u32;
    for &x in c.lits() {
        if x == lit {
            found += 1;
        } else {
            if n == 4 {
                return None;
            }
            key[n] = x;
            n += 1;
        }
    }
    if found != 1 {
        return None;
    }
    key[..n].sort_unstable();
    Some(key)
}

fn key_hash(key: &Key) -> u64 {
    let mut h = 0u64;
    for &x in key {
        h = mix(h ^ x as u64);
    }
    h
}

/// The first literal's remainders of a class, in a table that is looked up
/// for the other literals: `slots` holds an index into `keys` (or `NONE`),
/// `seen` the member that matched each key last.
#[derive(Default)]
struct KeySet {
    slots: Vec<u32>,
    keys: Vec<Key>,
    seen: Vec<u32>,
    mask: usize,
}

impl KeySet {
    /// Room for `n` keys, emptied.  False when there is no room.
    fn prepare(&mut self, n: usize) -> bool {
        let cap = (2 * n).next_power_of_two().max(4);
        self.keys.clear();
        self.seen.clear();
        if !crate::room::try_make_room(&mut self.keys, n) || !crate::room::try_make_room(&mut self.seen, n) {
            return false;
        }
        let have = self.slots.len();
        if have < cap {
            if !crate::room::try_make_room(&mut self.slots, cap - have) {
                return false;
            }
            self.slots.resize(cap, NONE);
        }
        self.mask = cap - 1;
        for s in &mut self.slots[..cap] {
            *s = NONE;
        }
        true
    }

    /// Adds a key; false when it was there already.
    fn insert(&mut self, key: Key) -> bool {
        let mut p = key_hash(&key) as usize & self.mask;
        loop {
            let s = self.slots[p];
            if s == NONE {
                self.slots[p] = self.keys.len() as u32;
                self.keys.push(key);
                self.seen.push(NONE);
                return true;
            }
            if self.keys[s as usize] == key {
                return false;
            }
            p = (p + 1) & self.mask;
        }
    }

    fn find(&self, key: &Key) -> Option<usize> {
        let mut p = key_hash(key) as usize & self.mask;
        loop {
            let s = self.slots[p];
            if s == NONE {
                return None;
            }
            if &self.keys[s as usize] == key {
                return Some(s as usize);
            }
            p = (p + 1) & self.mask;
        }
    }
}

/// A block that was verified: its literals and its remainders.
struct Block {
    lits: Vec<u32>,
    rems: Vec<Key>,
}

/// Marks of a round, one a literal: the literal is in a class taken this
/// round, or in the class being verified.
const TAKEN: u8 = 1;
const MEMBER: u8 = 2;

/// The exact check on the lists: the first literal's remainders are at
/// least two and all different; no remainder holds a literal of the class,
/// its negation, a literal of a class taken this round (the two blocks
/// would share a clause) or a variable the step may not touch; and every
/// other literal of the class has those remainders and no other, each
/// once.  So every clause (l | r) of the block is in the formula.
fn verify(solver: &Solver, lits: &[u32], marks: &mut [u8], ok: &[bool], set: &mut KeySet) -> Option<Block> {
    if lits.len() < 2 {
        return None;
    }
    for &l in lits {
        if marks[l as usize] != 0 || !ok[idx(l) as usize] {
            return None;
        }
    }
    for &l in lits {
        marks[l as usize] = MEMBER;
    }
    let res = verify_marked(solver, lits, marks, ok, set);
    for &l in lits {
        marks[l as usize] = 0;
    }
    res
}

fn verify_marked(solver: &Solver, lits: &[u32], marks: &[u8], ok: &[bool], set: &mut KeySet) -> Option<Block> {
    let first = solver.watches[lits[0] as usize];
    let n = first.size();
    if n < 2 || !set.prepare(n) {
        return None;
    }
    for i in first.begin..first.end {
        let key = key_of(solver, lits[0], solver.vectors.stack[i])?;
        for &x in key.iter().take_while(|&&x| x != NONE) {
            if marks[x as usize] != 0 || marks[not(x) as usize] == MEMBER || !ok[idx(x) as usize] {
                return None;
            }
        }
        if !set.insert(key) {
            return None;
        }
    }
    for (m, &l) in lits.iter().enumerate().skip(1) {
        let v = solver.watches[l as usize];
        if v.size() != n {
            return None;
        }
        for i in v.begin..v.end {
            let key = key_of(solver, l, solver.vectors.stack[i])?;
            let k = set.find(&key)?;
            if set.seen[k] == m as u32 {
                return None;
            }
            set.seen[k] = m as u32;
        }
    }
    let mut rems = Vec::new();
    if !crate::room::try_make_room(&mut rems, set.keys.len()) {
        return None;
    }
    rems.extend_from_slice(&set.keys);
    rems.sort_unstable();
    Some(Block { lits: lits.to_vec(), rems })
}

/// What verifying a class pays: each member's list read, each remainder
/// made from its clause and looked up.
fn verify_units(solver: &Solver, lits: &[u32], size: u32) -> u64 {
    let mut units = 0u64;
    for &l in lits {
        units += 1 + (size as u64 + 2) * solver.watches[l as usize].size() as u64;
    }
    units
}

/// Kissat's dense mode for the step: the large clause watches flushed (a
/// second copy of a binary clause deleted, as kissat does), and every
/// irredundant clause of three to `size` literals on the list of each of
/// its literals, in the order of the store.  The pushes may be dropped
/// when the watch store finds no memory; false then (not every clause is
/// on its lists: the step must not rewrite).
fn connect(solver: &mut Solver, size: u32) -> bool {
    crate::dense::enter_dense_mode(solver, None);
    if size < 3 {
        return true;
    }
    let last = solver.last_irredundant;
    let mut cur = crate::vector::PushCursor::load(solver);
    let mut capacity = cur.capacity();
    solver.vectors.fallible = true;
    let mut cut = false;
    let mut ref_: Reference = 0;
    while (ref_ as u64) < solver.arena.size_wards() {
        if cur.capacity() != capacity || solver.vectors.failed {
            capacity = cur.capacity();
            if solver.vectors.failed || crate::room::stopping(solver) {
                cut = true;
                break;
            }
        }
        if last != INVALID_REF && ref_ > last {
            break;
        }
        let next = solver.arena.next_clause_ref(ref_);
        let c = solver.arena.clause(ref_);
        if c.garbage() || c.redundant() || c.size() > size {
            ref_ = next;
            continue;
        }
        crate::watch::inlined_connect_clause_cur(&mut cur, solver, ref_);
        ref_ = next;
    }
    cur.store(solver);
    if solver.vectors.failed {
        cut = true;
    }
    solver.vectors.fallible = false;
    solver.vectors.failed = false;
    if cut {
        crate::room::must_stop(solver);
    }
    !cut
}

/// The number of literals of a key.
fn key_len(key: &Key) -> usize {
    key.iter().take_while(|&&x| x != NONE).count()
}

/// A round's blocks, written.  The room for the new clauses and the
/// references of the old ones and the new variables are taken before
/// anything changes (a block that gets no variable is not written, nor are
/// those after it).  Then the old clauses leave the lists (a binary clause
/// with a literal of a block, a large clause marked), every new clause of
/// the round comes (kissat's calls, which write the proof's additions), and
/// then every old clause is deleted (the proof's deletions).  None: no
/// room, nothing changed.
fn rewrite(solver: &mut Solver, blocks: &mut Vec<Block>, fresh: &mut Vec<u32>, marks: &mut Vec<u8>, rep: &mut Report) -> Option<()> {
    let ward = crate::arena::BYTES_PER_WARD;
    let mut wards = 0u64;
    let mut watches = 0u64;
    let mut old_large = 0u64;
    for b in blocks.iter() {
        watches += 2 * b.lits.len() as u64;
        for r in &b.rems {
            let n = key_len(r) as u32;
            watches += n as u64 + 1;
            if n >= 2 {
                wards += (crate::clause::bytes_of_clause(n + 1) / ward) as u64;
                old_large += b.lits.len() as u64;
            }
        }
    }
    if crate::room::ask(8 * watches + 4 * old_large + 12 * blocks.len() as u64 + 8).is_err() {
        return None;
    }
    if wards != 0 && !crate::arena::try_room(solver, wards) {
        return None;
    }
    let mut made: Vec<u32> = Vec::with_capacity(blocks.len());
    for _ in 0..blocks.len() {
        let f = crate::import::fresh_literal(solver);
        if f == crate::literal::INVALID_LIT {
            break;
        }
        made.push(f);
    }
    blocks.truncate(made.len());
    if blocks.is_empty() {
        return None;
    }
    let old_large: u64 = blocks.iter().map(|b| b.lits.len() as u64 * b.rems.iter().filter(|r| key_len(r) >= 2).count() as u64).sum();
    marks.resize(solver.lits() as usize, 0);
    // the old large clauses, marked, from the lists of the blocks' literals
    // (every clause on those lists is in the block), block by block
    let mut large: Vec<Reference> = Vec::with_capacity(old_large as usize);
    let mut starts: Vec<usize> = Vec::with_capacity(blocks.len() + 1);
    for b in blocks.iter() {
        starts.push(large.len());
        for &l in &b.lits {
            marks[l as usize] = TAKEN;
            let v = solver.watches[l as usize];
            for i in v.begin..v.end {
                let w = solver.vectors.stack[i];
                if !watch_is_binary(w) {
                    let r = watch_ref(w);
                    solver.arena.clause_mut(r).set_quotient(true);
                    large.push(r);
                }
            }
        }
    }
    starts.push(large.len());
    debug_assert_eq!(large.len() as u64, old_large);
    // the lists without the old clauses
    for m in 0..solver.lits() {
        let v = solver.watches[m as usize];
        let mut q = v.begin;
        for p in v.begin..v.end {
            let w = solver.vectors.stack[p];
            let keep = if watch_is_binary(w) {
                marks[m as usize] != TAKEN && marks[watch_lit(w) as usize] != TAKEN
            } else {
                !solver.arena.clause(watch_ref(w)).quotient()
            };
            if keep {
                solver.vectors.stack[q] = w;
                q += 1;
            }
        }
        crate::vector::resize_vector(solver, m, q - v.begin);
    }
    // block by block: the new clauses, the proof's additions ((t | l), then
    // (-t | r)), and then the block's old clauses, the proof's deletions
    // (the binary ones are the block's literals with its remainders of one
    // literal).  A RAT step of a block needs only the block's own old
    // clauses; deleting them before the next block keeps the clauses a
    // proof checker scans for each RAT step few (drat-trim scans them all)
    for (k, b) in blocks.iter().enumerate() {
        let f = made[k];
        for &l in &b.lits {
            crate::clause::new_binary_clause(solver, f, l);
        }
        let nf = not(f);
        for r in &b.rems {
            let n = key_len(r);
            if n == 1 {
                crate::clause::new_binary_clause(solver, nf, r[0]);
            } else {
                debug_assert!(solver.clause.is_empty());
                solver.clause.push(nf);
                solver.clause.extend_from_slice(&r[..n]);
                crate::clause::new_irredundant_clause(solver);
                solver.clause.clear();
            }
        }
        rep.added += (b.lits.len() + b.rems.len()) as u64;
        for &l in &b.lits {
            for r in &b.rems {
                if key_len(r) == 1 {
                    crate::clause::delete_binary(solver, l, r[0]);
                    rep.removed += 1;
                }
            }
            marks[l as usize] = 0;
        }
        for &r in &large[starts[k]..starts[k + 1]] {
            solver.arena.clause_mut(r).set_quotient(false);
            crate::clause::mark_clause_as_garbage(solver, r);
            rep.removed += 1;
        }
    }
    fresh.extend_from_slice(&made);
    rep.blocks += blocks.len() as u64;
    Some(())
}

/// What writing a round pays: every list read once to take the old clauses
/// out, its new clauses made and connected, its old ones deleted.
fn rewrite_units(solver: &Solver, blocks: &[Block]) -> u64 {
    let mut units = lists_units(solver, 1);
    for b in blocks {
        let old = (b.lits.len() * b.rems.len()) as u64;
        units += 8 * (b.lits.len() + b.rems.len()) as u64 + 4 * old;
    }
    units
}

/// Not in kissat: the step (see the module's head).  Called in kissat's
/// initial preprocessing right before its own variable addition
/// (`probe::probe_initially`), once a solver, and only with kissat's
/// variable addition on (`factor`; the helper solvers of our passes and of
/// the control split have it off).
pub fn twin(solver: &mut Solver) {
    let mode = solver.options.factortwin;
    if mode == 0 || solver.twin.ran || solver.options.factor == 0 {
        return;
    }
    solver.twin.ran = true;
    let size = (solver.options.factortwinsize as u32).clamp(2, MAX_SIZE);
    let mut rep = Report::default();
    if solver.inconsistent || solver.assume.count != 0 {
        rep.status = "skipped";
        rep.at = if solver.inconsistent { "inconsistent" } else { "assumptions" };
        say(solver, &rep, size);
        return;
    }
    // Everything the step holds before it changes the solver, asked at once:
    // the screen's tables, the classes and the dense mode's occurrence lists.
    // A "no" then comes before the step holds any memory, and the search is
    // the one without it; a "no" to a later question, once the screen had
    // held its tables, changed later answers of the guard near the limit
    // (debug build, a told limit of 14 MB: a toy's search differed).
    let lits = solver.lits() as u64;
    let first = bytes_of_tables(lits) + bytes_of_classes(lits) + bytes_of_lists(solver, size);
    if !crate::room::enter(solver, crate::room::Step::Twin, first) {
        rep.status = "no-room";
        rep.at = "screen";
        say(solver, &rep, size);
        return;
    }
    let mut limit = (solver.options.factortwinticks as u64).saturating_mul(1000);
    // under a work limit of the run (SAT_LIMIT_TICKS) the step may not reach
    // past it: its allowance is what is left of that limit at most, as the
    // passes of the stage are capped (`structure::cap`)
    if solver.limited.ticks {
        limit = limit.min(solver.limits.ticks.saturating_sub(solver.statistics.work_clock()));
    }
    let mut clock = Clock::new(limit);
    let start = std::time::Instant::now();
    run(solver, mode, size, &mut clock, &mut rep);
    rep.work = clock.settle(solver);
    rep.ms = start.elapsed().as_millis() as u64;
    crate::room::leave(solver);
    say(solver, &rep, size);
}

fn say(solver: &Solver, rep: &Report, size: u32) {
    if solver.options.quiet == 0 {
        println!("{}", rep.line(size));
    }
}

fn run(solver: &mut Solver, mode: i32, size: u32, clock: &mut Clock, rep: &mut Report) {
    let min = (solver.options.factortwinmin as u64).max(1);
    let units = lists_units(solver, 1) + if size >= 3 { arena_units(solver) } else { 0 };
    if !clock.pay(solver, units) {
        rep.status = "limit";
        rep.at = "screen";
        return;
    }
    let mut t = Tables::new(solver.lits() as usize);
    let Some(read) = screen_sparse(solver, &mut t, size) else {
        rep.status = "stopped";
        rep.at = "screen";
        return;
    };
    rep.read = read;
    let mut members: Vec<u32> = Vec::new();
    let mut found: Vec<Class> = Vec::new();
    if let Err(why) = classes(solver, clock, &t, min, &mut members, &mut found) {
        rep.status = why;
        rep.at = "classes";
        return;
    }
    rep.candidates = found.len() as u64;
    rep.estimate = found.iter().map(|c| c.reduction).sum();
    rep.largest = found.iter().map(|c| c.reduction).max().unwrap_or(0);
    if found.is_empty() {
        rep.status = "none";
        return;
    }
    if mode == 2 {
        rep.status = "report";
        return;
    }
    // The formula is made of blocks only when the classes would remove a
    // share of its short clauses (`factortwinshare`, per mille; the estimate
    // counts a block once from each side that sees it).  Below the share the
    // blocks are incidental, and writing them would change the search for
    // little: the step changes nothing (three tracks, minimum 16: at least
    // 0.142 on the 21 formulas it rewrites, at most 0.088 on the others).
    let share = solver.options.factortwinshare.max(0) as u64;
    if rep.estimate.saturating_mul(1000) < share.saturating_mul(rep.read) {
        rep.status = "none";
        rep.at = "share";
        return;
    }
    // From here on the solver changes: dense mode, and at least one block
    // (the first class of the screen is verified against nothing taken).
    let connect_units = lists_units(solver, 1) + if size >= 3 { arena_units(solver) } else { 0 };
    if !clock.pay(solver, connect_units) {
        rep.status = "limit";
        rep.at = "dense";
        return;
    }
    // the lists' room was asked for in the step's first question
    let mut fresh: Vec<u32> = Vec::new();
    if connect(solver, size) {
        rounds(solver, size, min, clock, rep, &mut t, &mut members, &mut found, &mut fresh);
    } else {
        rep.status = "no-room";
        rep.at = "connect";
    }
    if !fresh.is_empty() {
        crate::factor::adjust_fresh_variables(solver, &fresh);
    }
    let ward = crate::arena::BYTES_PER_WARD as u64;
    let held = solver.arena.size_wards() * ward;
    if held != 0 && solver.statistics.arena_garbage >= held / 8 {
        crate::watch::flush_large_connected(solver);
        crate::collect::dense_collect(solver);
    }
    crate::dense::resume_sparse_mode(solver, false, None);
}

#[allow(clippy::too_many_arguments)]
fn rounds(
    solver: &mut Solver,
    size: u32,
    min: u64,
    clock: &mut Clock,
    rep: &mut Report,
    t: &mut Tables,
    members: &mut Vec<u32>,
    found: &mut Vec<Class>,
    fresh: &mut Vec<u32>,
) {
    let max_rounds = solver.options.factortwinrounds.max(1) as u64;
    let mut marks: Vec<u8> = Vec::new();
    let mut set = KeySet::default();
    rep.status = "rewritten";
    loop {
        rep.rounds += 1;
        marks.clear();
        marks.resize(solver.lits() as usize, 0);
        // the blocks of this round take at most their classes' literals and
        // remainders
        let bytes: u64 = found.iter().map(|c| 4 * c.len as u64 + 16 * c.count as u64 + 64).sum();
        if crate::room::ask(bytes).is_err() {
            rep.status = "no-room";
            rep.at = "verify";
            return;
        }
        let mut blocks: Vec<Block> = Vec::with_capacity(found.len());
        let mut cut: Option<(&'static str, &'static str)> = None;
        for c in found.iter() {
            let span = &members[c.start as usize..(c.start + c.len) as usize];
            if crate::terminated!(solver, factortwin_terminated_1) {
                cut = Some(("stopped", "verify"));
                break;
            }
            if !clock.pay(solver, verify_units(solver, span, size)) {
                cut = Some(("limit", "verify"));
                break;
            }
            if let Some(b) = verify(solver, span, &mut marks, &t.ok, &mut set) {
                for &l in &b.lits {
                    marks[l as usize] = TAKEN;
                }
                blocks.push(b);
            }
        }
        for b in &blocks {
            for &l in &b.lits {
                marks[l as usize] = 0;
            }
        }
        if !blocks.is_empty() {
            if !clock.pay(solver, rewrite_units(solver, &blocks)) {
                cut = cut.or(Some(("limit", "rewrite")));
            } else if rewrite(solver, &mut blocks, fresh, &mut marks, rep).is_none() {
                cut = Some(("no-room", "rewrite"));
            }
        }
        if let Some((status, at)) = cut {
            rep.status = status;
            rep.at = at;
            return;
        }
        if blocks.is_empty() || rep.rounds >= max_rounds {
            if rep.blocks == 0 {
                // no class of the screen held on the lists (the screen and
                // the lists agree, so this is not expected); dense mode was
                // entered all the same, so the search can differ
                rep.status = "declined";
                rep.at = "verify";
            }
            return;
        }
        // the next round's classes, from the lists as they are now
        let lits = solver.lits() as usize;
        if crate::room::ask(bytes_of_tables(lits as u64) + bytes_of_classes(lits as u64)).is_err() {
            rep.status = "no-room";
            rep.at = "screen";
            return;
        }
        if !clock.pay(solver, lists_units(solver, 1 + size as u64)) {
            rep.status = "limit";
            rep.at = "screen";
            return;
        }
        t.reset(lits);
        if screen_dense(solver, t).is_none() {
            rep.status = "stopped";
            rep.at = "screen";
            return;
        }
        if let Err(why) = classes(solver, clock, t, min, members, found) {
            rep.status = why;
            rep.at = "classes";
            return;
        }
        if found.is_empty() {
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal;

    fn solver_of(clauses: &[Vec<i32>], options: &[(&str, i32)]) -> Box<Solver> {
        let mut s = Box::new(internal::init());
        internal::set_option(&mut s, "quiet", 1);
        for (name, value) in options {
            internal::set_option(&mut s, name, *value);
        }
        for c in clauses {
            for &l in c {
                internal::add(&mut s, l);
            }
            internal::add(&mut s, 0);
        }
        s
    }

    /// The irredundant clauses the solver holds (sparse mode), each as its
    /// sorted external literals, sorted.
    fn held(s: &Solver) -> Vec<Vec<i32>> {
        let ext = |lit: u32| -> i32 {
            let e = s.export_[idx(lit) as usize];
            if lit & 1 == 1 {
                -e
            } else {
                e
            }
        };
        let mut out = Vec::new();
        for lit in 0..s.lits() {
            let v = s.watches[lit as usize];
            let mut i = v.begin;
            while i < v.end {
                let w = s.vectors.stack[i];
                if watch_is_binary(w) {
                    let o = watch_lit(w);
                    if lit < o {
                        let mut c = vec![ext(lit), ext(o)];
                        c.sort();
                        out.push(c);
                    }
                    i += 1;
                } else {
                    i += 2;
                }
            }
        }
        let mut r: Reference = 0;
        while (r as u64) < s.arena.size_wards() {
            let next = s.arena.next_clause_ref(r);
            let c = s.arena.clause(r);
            if !c.garbage() && !c.redundant() {
                let mut v: Vec<i32> = c.lits().iter().map(|&l| ext(l)).collect();
                v.sort();
                out.push(v);
            }
            r = next;
        }
        out.sort();
        out
    }

    fn sorted(mut cls: Vec<Vec<i32>>) -> Vec<Vec<i32>> {
        for c in &mut cls {
            c.sort();
        }
        cls.sort();
        cls
    }

    fn bipartite(a: &[i32], b: &[i32]) -> Vec<Vec<i32>> {
        let mut out = Vec::new();
        for &x in a {
            for &y in b {
                out.push(vec![-x, -y]);
            }
        }
        out
    }

    #[test]
    fn a_remainder_hash_is_the_sum_of_the_other_literals() {
        let (a, b, c) = (10u32, 20u32, 31u32);
        let sum = hash_of(a).wrapping_add(hash_of(b)).wrapping_add(hash_of(c));
        assert_eq!(term(sum.wrapping_sub(hash_of(a))), term(hash_of(b).wrapping_add(hash_of(c))));
        assert_ne!(term(hash_of(b)), term(hash_of(c)));
    }

    #[test]
    fn a_complete_bipartite_block_becomes_one_new_variable() {
        // A = {1, 2, 3}, B = {4, 5, 6, 7}: twelve clauses, and (1|2|3),
        // (4|5|6|7) outside the block.  Both sides reduce by 5; the class
        // with the smaller first literal (-1) is taken: t = 8
        let mut cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        cls.push(vec![1, 2, 3]);
        cls.push(vec![4, 5, 6, 7]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        twin(&mut s);
        let mut want: Vec<Vec<i32>> = vec![vec![1, 2, 3], vec![4, 5, 6, 7]];
        for x in [1, 2, 3] {
            want.push(vec![-x, 8]);
        }
        for y in [4, 5, 6, 7] {
            want.push(vec![-8, -y]);
        }
        assert_eq!(held(&s), sorted(want));
        assert_eq!(s.statistics.variables_extension, 1);
        assert!(s.watching);
    }

    #[test]
    fn a_product_block_takes_two_rounds() {
        // X = {1,2,3}, Y = {4,5,6}, Z = {7,8}: eighteen clauses (-x|-y|-z).
        // Round 1: the -x (and the -y) reduce by 9, the -z by 7; -1 is the
        // smaller first literal: t = 9.  Round 2: the -y with the remainders
        // (-9|-7), (-9|-8) reduce by 1, the -7, -8 by 1 too; -4 first: b = 10
        let mut cls = Vec::new();
        for x in 1..=3 {
            for y in 4..=6 {
                for z in 7..=8 {
                    cls.push(vec![-x, -y, -z]);
                }
            }
        }
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        twin(&mut s);
        let want = vec![vec![-1, 9], vec![-2, 9], vec![-3, 9], vec![-4, 10], vec![-5, 10], vec![-6, 10], vec![-10, -9, -7], vec![-10, -9, -8]];
        assert_eq!(held(&s), sorted(want));
    }

    #[test]
    fn nothing_changes_without_a_block_worth_it() {
        // a 2 x 2 block removes nothing (four clauses would become four)
        let cls = bipartite(&[1, 2], &[3, 4]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
        assert_eq!(s.statistics.variables_extension, 0);
    }

    #[test]
    fn a_block_with_a_clause_missing_is_no_block() {
        // the control of the toy proofs: (-2|-5) missing
        let cls: Vec<Vec<i32>> = bipartite(&[1, 2], &[3, 4, 5]).into_iter().filter(|c| c != &vec![-2, -5]).collect();
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
    }

    #[test]
    fn the_block_below_the_minimum_stays() {
        // A = {1,2,3} x B = {4,5,6,7} reduces by 5: a minimum of 6 keeps it
        let cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 6)]);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
    }

    #[test]
    fn a_literal_next_to_a_frozen_variable_stays() {
        // the block {1,2} x {3,4,5} with 5 frozen for assumptions: every
        // clause with 5 stays, and with it the class {-1, -2} is no class
        let cls = bipartite(&[1, 2], &[3, 4, 5]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        let five = crate::import::import_literal(&mut s, 5);
        s.flags[idx(five) as usize].set_frozen(true);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
    }

    #[test]
    fn report_mode_counts_and_changes_nothing() {
        let cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        let mut s = solver_of(&cls, &[("factortwin", 2), ("factortwinmin", 1)]);
        let before = held(&s);
        let ticks = s.statistics.ticks;
        twin(&mut s);
        assert_eq!(held(&s), before);
        assert!(s.statistics.ticks > ticks);
    }

    #[test]
    fn the_limit_refuses_the_screen_whole() {
        let cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1), ("factortwinticks", 0)]);
        let before = held(&s);
        let ticks = s.statistics.ticks;
        twin(&mut s);
        assert_eq!(held(&s), before);
        assert_eq!(s.statistics.ticks, ticks);
    }

    #[test]
    fn blocks_that_are_a_small_share_of_the_formula_stay() {
        // the block {1,2,3} x {4,5,6,7} (reduction 5 from each side, an
        // estimate of 10) among 200 more short clauses over other variables:
        // 10 of 212 is below 10%, and nothing changes; with the share 0 the
        // block is written
        let mut cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        for i in 0..200 {
            let v = 8 + i;
            cls.push(vec![v, v + 1, -(v + 2)]);
        }
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1), ("factortwinshare", 0)]);
        twin(&mut s);
        assert_eq!(s.statistics.variables_extension, 1);
    }

    #[test]
    fn the_step_is_off_without_variable_addition() {
        let cls = bipartite(&[1, 2, 3], &[4, 5, 6, 7]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1), ("factor", 0)]);
        let before = held(&s);
        twin(&mut s);
        assert_eq!(held(&s), before);
        assert!(!s.twin.ran);
    }

    #[test]
    fn duplicate_binary_clauses_count_once() {
        // the block with (-1|-3) given twice: kissat's dense mode keeps one,
        // and so does the screen, so the class is found and written
        let mut cls = bipartite(&[1, 2], &[3, 4, 5]);
        cls.push(vec![-1, -3]);
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        twin(&mut s);
        assert_eq!(s.statistics.variables_extension, 1);
        assert!(!held(&s).contains(&vec![-3, -1]));
    }

    #[test]
    fn a_class_and_its_negation_is_no_class() {
        // (1|3) (1|4) (1|5) and (-1|3) (-1|4) (-1|5): 1 and -1 are twins
        // with the remainders {3, 4, 5} (reduction 1), but a class of a
        // literal and its negation is dropped.  3, 4 and 5 are twins with
        // the remainders {1, -1} (reduction 1): that block is written, t = 6
        let cls = vec![vec![1, 3], vec![1, 4], vec![1, 5], vec![-1, 3], vec![-1, 4], vec![-1, 5]];
        let mut s = solver_of(&cls, &[("factortwin", 1), ("factortwinmin", 1)]);
        twin(&mut s);
        let want = vec![vec![3, 6], vec![4, 6], vec![5, 6], vec![-6, 1], vec![-6, -1]];
        assert_eq!(held(&s), sorted(want));
    }
}
