//! Not in kissat. The double-counting pass (bead SAT-playground-d96.123.1;
//! solver README, "The double-counting pass"; `--structdouble=1`, off by
//! default).
//!
//! The argument. Let E be a set of literals and A = {A_1..A_p} and
//! B = {B_1..B_q} two partitions of E into at-most-one constraints: every
//! literal of E is in exactly one A-part and in exactly one B-part, and at
//! most one literal of a part is true. In every model the number of A-parts
//! with a true literal equals the number of B-parts with a true literal,
//! since both equal the number of true literals of E. With a fresh variable
//! a(G) defined as the disjunction of the literals of part G, that is the
//! cardinality constraint "exactly q of a(A_1)..a(A_p), -a(B_1)..-a(B_q)".
//! It is a pigeonhole argument: resolution proofs of it are exponentially
//! long, and clause learning does not find it.
//!
//! A small example. Three pigeons and two holes, p(i,h) "pigeon i sits in
//! hole h", the clauses "pigeon i sits somewhere" (p(i,1) v p(i,2)) and "not
//! two pigeons in one hole" (-p(i,h) v -p(j,h)). The rows {p(i,1), p(i,2)}
//! and the columns {p(1,h), p(2,h), p(3,h)} split the same six literals two
//! ways into at-most-one constraints (a row's two literals exclude each
//! other once the formula says that a pigeon sits in one hole, which this
//! formula leaves open; with the clauses (-p(i,1) v -p(i,2)) too, they do).
//! The identity says: rows with a pigeon = columns with a pigeon, and the
//! three row indicators are true by the clauses "pigeon i sits somewhere",
//! so 3 = at most 2. The weighing formulas of 2025 (`oddball`) have the same
//! shape: a literal "in weighing w, ball l is on the left pan opposite ball
//! r", its A-part the left port of l, its B-part the right port of r.
//!
//! The reading is the measuring tool's (`tools/two-splits`, round 2 of
//! log/weighgeneral-2026-12-24; its header gives the method), ported step
//! for step with its defaults, and held to it formula by formula:
//!   0. Unit propagation at the root; the long clauses (three literals or
//!      more) with six open literals or more are read.
//!   1. "x excludes y" when not-y is reached from x in the binary
//!      implication graph at the root (the two-literal clauses and the long
//!      clauses with two open literals); one round of failed literals.
//!   2. A clause read is a clique of that relation with at most two
//!      literals (guards) left out.
//!   3. The cliques split by what their guards' negations exclude.
//!   4. The parts and whole cliques are the candidates; unions of two others
//!      and "a clique and one literal more" are dropped.
//!   5. Candidates taken by size, support and a colour key, as whole
//!      classes; columns added from the literals in one taken group.
//!   6. E is the literals in exactly two taken groups; groups with one
//!      literal of E are peeled; components with two colours are kept.
//!   7. Every group checked again to be a clique; the indicators of the wide
//!      components tested at the root.
//! No choice depends on literal numbers, signs or the order of clauses and
//! literals: a renamed copy gives the same reading, renamed.
//!
//! What the pass may do to the run. For every wide component with a free
//! indicator (at most 4,096 parts) it hands the search exactly the clauses
//! the tool's `--write` writes: a fresh variable a(G) for every part, with
//! (-a v members) and (a v -m) for every member, and a totalizer with both
//! directions for the identity, its two units "at least q" and "not at least
//! q + 1". The fresh variables are numbered above the formula's and above
//! every variable an earlier pass took (`Derived::last_var`). Where the
//! indicators fixed at the root already break the identity, the empty
//! clause. Every clause it hands over is derived in the stage's VeriPB proof
//! and kept as a line of F'. In every other case (nothing found, a limit, no
//! memory, the stop flag) it derives nothing and writes nothing, and the run
//! goes on as without it, with the work clock higher by the pass's own work.
//!
//! The proof, per component (log/weighgeneral-2026-12-24/identity_toy_proof.py
//! is the checked toy of this route):
//!   - every exclusion between two literals of a part: `rup` (unit
//!     propagation from the two literals reaches a conflict: the binary
//!     implication graph rests on the formula's units, which the checker
//!     propagates too);
//!   - the at-most-one constraint of every part: `pol`, the incremental sum
//!     ((j - 1) times the constraint over the first j literals, plus the j
//!     exclusions with the next literal, divided by j);
//!   - the definitions of the indicators: `red` with the indicator as
//!     witness, set to 0 for (-a v members) and to 1 for (a v -m);
//!   - "a >= the sum of its part": `pol` ((m - 1) times the at-most-one
//!     constraint plus the m clauses (a v -x), divided by m);
//!   - the identity in both directions: plain sums of those lines and of the
//!     definitions (-a v members);
//!   - the totalizer: every output o(v, j) defined by reification ("o(v, j)
//!     exactly when at least j of the inputs below v are true") with two
//!     `red` lines, every clause by one `pol` from the reifications (and
//!     literal axioms) with a saturation, and once more by `rup` as the
//!     clause handed over; the two units by `pol` from the identity.
//! The refutation: the failed literals (`rup`), the disjunction of every
//! fixed part (`rup`: setting all its literals false fails), its indicator
//! (`rup`), and one `pol` line that adds the identity, those units and
//! literal axioms up to "0 >= 1"; then the empty clause.
//!
//! Work. Two counts. The tool's own units are counted exactly as the tool
//! counts them (`Prop::charge`), against the tool's limit: 100,000,000 plus
//! 70 for every literal of the clauses read, at most 800,000,000; so the
//! limit cuts the same formulas as the tool's (where = the tool's step).
//! Every piece of work, the tool's units and what the tool does not count
//! (loading, its first pass over the clauses, propagation, the clique tests,
//! the proof), is also paid before it is done on the pass's `Clock`, which
//! writes the solver's work clock at `UNITS_PER_TICK` units a tick and
//! refuses a piece the limit `structdoubleticks` does not cover (where =
//! ticks). The stop flag is read every 4,096 units.
//!
//! Memory (src/room.rs). The tables whose size comes from the formula are
//! asked for before they are made; a list that grows with what the pass
//! finds grows through `room::try_make_room`, and a hash map through a
//! question first. A "no" ends every loop at once and the pass ends as
//! `no-room`, with nothing handed over.

use crate::structpair::{watches, Table, Watches};
use crate::structproof::Writer;
use crate::structure::Derived;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::hash::{BuildHasher, Hash};
use std::sync::atomic::{AtomicBool, Ordering};

/// A literal as a number: 2 * variable + (1 when negative), as in the tool.
type Lit = u32;

// The tool's numbers (tools/two-splits/src/main.rs).
/// The work limit after reading, in the tool's units.
const BASE_BUDGET: u64 = 100_000_000;
/// The units the work limit grows by for every literal of the clauses read.
const PER_SLOT: u64 = 70;
/// The most the work limit may grow to.
const MAX_BUDGET: u64 = 800_000_000;

/// The tool's work limit: `base` units after reading, `per_slot` more for
/// every literal of the clauses read, at most `max` (0 for `per_slot` or
/// `max`: none; a `base` of 0: no limit at all, as in the tool).
#[derive(Clone, Copy, Debug)]
struct Meter {
    base: u64,
    per_slot: u64,
    max: u64,
}

/// The tool's defaults.
const TOOL: Meter = Meter { base: BASE_BUDGET, per_slot: PER_SLOT, max: MAX_BUDGET };
/// Rounds of colour refinement for the keys that order candidates.
const COLOUR_ROUNDS: usize = 3;
/// The fewest open literals of a clause that is read.
const MIN_LEN: usize = 6;
/// The most "not both" entries that are kept.
const MAX_EXCLUSION_ENTRIES: usize = 300_000_000;
/// A clause with more open literals than this is not read as a clique.
const MAX_CLAUSE_READ: usize = 20_000;
/// The most parts of one component that get a totalizer.
pub const MAX_TOTALIZER_INPUTS: usize = 4096;
/// The most components listed in comp=.
const MAX_LISTED: usize = 24;
/// The most entries looked at for one reader's exclusions through one
/// literal between.
const MAX_TWO_STEP: u64 = 200_000;
/// The most entries looked at for the readers outside one clique.
const MAX_FALLBACK_STEPS: u64 = 4_000_000;
/// The tool's limit on its store of clauses (a place has to fit in 31 bits).
const STORE_LIMIT: usize = 1 << 31;
const NONE: u32 = u32::MAX;

/// Units of the pass's work to a tick of the solver's work clock.
///
/// Measured on a quiet core (solver README, "The double-counting pass",
/// "Work"; log/double-2026-12-25/rate): a unit of the pass's clock took 5.8
/// ns in the middle of 24 formulas (3.3 to 12 ns; 50 ns on one formula of
/// 2.3 million variables whose implication graph does not fit in the cache),
/// and 7.3 ns on average with 30 processes on the machine; a tick of the
/// search costs about 54 ns. Eight units a tick make a tick of the pass cost
/// 46 to 58 ns, about what a tick of the search costs. It is the pairing
/// pass's number too.
pub const UNITS_PER_TICK: u64 = 8;
/// Work between two looks at the stop flag, in units.
const STEP: u64 = 4096;

/// The clock's model of the cache (bead SAT-playground-d96.123.7; option
/// `structdoublemiss`: units for a miss of the model, 0 by default: no
/// model and no charge). A unit of the reading takes 3 to 8 ns where the
/// tables it looks at stay in the caches, and up to 66 ns where a literal's
/// neighbours in the implication graph lie far apart in the tables (the
/// shuffled numberings of valves-gates, shuffling-2 and sokoban, and the
/// unrolled circuits of bmc_QICE and string_compare). A direct-mapped cache
/// of 2^15 lines of 64 bytes over the tables loading and probing look at
/// most explains the difference: with 8 units for a miss a charged unit of
/// the whole pass takes 2.2 to 7.8 ns on every formula of the measurement
/// where misses make the cost (and up to 12.8 ns on three of another kind,
/// whose time is elsewhere), where it took 3.1 to 46 ns before (66 formulas,
/// log/charge-2026-12-26: the plain trace t?.tsv, the full model s0.tsv,
/// fit4.py). The model goes by table and entry, never by address, so a run
/// counts the same misses every time. It keeps every 32nd set alone (8 KiB
/// of tags), and a miss there stands for 32. The misses are paid on the
/// clock alone: the tool's limit counts the tool's units as the tool does.
/// They are paid before the accesses they stand for, as all of the pass's
/// work is: the model sees an access first (a clause's counts by literal,
/// a literal's value and mark in a list walked, the start and first line of
/// a list), the miss is paid, and only then is the access made; a charge
/// the limit does not cover ends the pass before it.
const CACHE_BITS: u32 = 15;
const CACHE_SAMPLE: u32 = 5;
const CACHE_TAGS: usize = 1 << (CACHE_BITS - CACHE_SAMPLE);

/// A direct-mapped cache of `1 << CACHE_BITS` lines, every
/// `1 << CACHE_SAMPLE`-th set kept (above).
struct Cache {
    tags: [u64; CACHE_TAGS],
    /// misses in the kept sets not paid yet
    pending: u64,
}

impl Cache {
    fn new() -> Cache {
        Cache { tags: [u64::MAX; CACHE_TAGS], pending: 0 }
    }

    /// Entry `index` of table `table`, `1 << shift` entries to a line of 64
    /// bytes. Tables are told apart by their number, which also places
    /// their lines in the sets.
    #[inline(always)]
    fn touch(&mut self, table: u64, index: u64, shift: u32) {
        let line = index >> shift;
        let set = line.wrapping_add(table.wrapping_mul(0x5bd1_e995)) & ((1 << CACHE_BITS) - 1);
        if set & ((1 << CACHE_SAMPLE) - 1) != 0 {
            return;
        }
        let tag = (table << 40) | line;
        let slot = &mut self.tags[(set >> CACHE_SAMPLE) as usize];
        if *slot != tag {
            *slot = tag;
            self.pending += 1;
        }
    }
}
/// Units for a term of the proof written (a literal, an id or an operator,
/// formatted and written). Measured with the units of the reading: at 24 a
/// unit of the hand-over took 2.9 ns where a unit of the reading took 5.8
/// (eight formulas, 2.5 to 3.2 ns), so a term is 12 units.
const WRITE: u64 = 12;
/// The memory a clause handed to the search takes from then on (its entry
/// in the stage's list, the solver's copy, the control split's copy and the
/// file of derived clauses), and a literal of it; as src/structrelax.rs.
const HAND_CLAUSE: u64 = 192;
const HAND_LITERAL: u64 = 32;

#[inline]
fn code(l: i32) -> Lit {
    2 * l.unsigned_abs() + (l < 0) as u32
}

#[inline]
fn dimacs(l: Lit) -> i32 {
    let v = (l >> 1) as i32;
    if l & 1 == 1 {
        -v
    } else {
        v
    }
}

// ---------------------------------------------------------------------------
// the pass's clock
// ---------------------------------------------------------------------------

/// Why the pass ended before its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Why {
    /// The tick limit does not cover the next piece of work.
    Limit,
    /// The stop flag is up: a time limit or a signal.
    Stopped,
    /// A question about memory was answered "no".
    NoRoom,
    /// The formula is larger than the pass's numbers hold.
    Size,
    /// The pass's own check of its result failed. It never should.
    Check,
    /// A line of the proof could not be written.
    Proof,
}

/// The pass must end now; why is in the clock.
#[derive(Debug)]
pub(crate) struct End;

pub(crate) struct Clock<'a> {
    ticks: &'a mut u64,
    stop: &'a AtomicBool,
    short: &'a dyn Fn() -> bool,
    base: u64,
    /// The most units the pass may pay.
    room: u64,
    /// The units paid so far. Never more than `room`.
    pub(crate) units: u64,
    next: u64,
    pub(crate) over: Option<Why>,
    /// Units for a miss of the model of the cache (0: no model), and the
    /// misses paid (in the kept sets).
    pub(crate) miss: u64,
    pub(crate) misses: u64,
    /// The step that runs, and the one the pass ended in.
    step: &'static str,
    pub(crate) at: &'static str,
    #[cfg(test)]
    pub(crate) trip_at: u64,
    #[cfg(test)]
    pub(crate) polls: u64,
    /// the units at the start of every step
    #[cfg(test)]
    pub(crate) trace: Vec<(&'static str, u64)>,
}

impl<'a> Clock<'a> {
    /// `budget` is the value the solver's clock may reach.
    pub(crate) fn new(ticks: &'a mut u64, stop: &'a AtomicBool, short: &'a dyn Fn() -> bool, budget: u64) -> Clock<'a> {
        let base = *ticks;
        let room = budget.saturating_sub(base).saturating_mul(UNITS_PER_TICK);
        Clock { ticks, stop, short, base, room, units: 0, next: STEP.min(room.saturating_add(1)), over: None, miss: 0, misses: 0, step: "start", at: "", #[cfg(test)] trip_at: 0, #[cfg(test)] polls: 0, #[cfg(test)] trace: Vec::new() }
    }

    /// In tests: count the looks at the stop flag, and put it up at the
    /// look `trip_at`.
    #[cfg(test)]
    fn look(&mut self) {
        self.polls += 1;
        if self.polls == self.trip_at {
            self.stop.store(true, Ordering::Relaxed);
        }
    }

    /// The stop flag alone, for work that is paid for already.
    pub(crate) fn poll(&mut self) -> Result<(), End> {
        #[cfg(test)]
        self.look();
        if self.over.is_some() {
            return Err(End);
        }
        if self.stop.load(Ordering::Relaxed) {
            let why = if (self.short)() { Why::NoRoom } else { Why::Stopped };
            return Err(self.end(why));
        }
        Ok(())
    }

    /// Pay `n` units for work that comes next. A charge the limit does not
    /// cover is refused whole: it is not paid, the work is not done, and the
    /// pass ends.
    #[inline(always)]
    pub(crate) fn pay(&mut self, n: u64) -> Result<(), End> {
        let w = self.units.saturating_add(n);
        if w < self.next {
            self.units = w;
            Ok(())
        } else {
            self.pay_slowly(n)
        }
    }

    #[cold]
    #[inline(never)]
    fn pay_slowly(&mut self, n: u64) -> Result<(), End> {
        #[cfg(test)]
        self.look();
        if self.over.is_some() {
            return Err(End);
        }
        if self.stop.load(Ordering::Relaxed) {
            let why = if (self.short)() { Why::NoRoom } else { Why::Stopped };
            return Err(self.end(why));
        }
        let w = self.units.saturating_add(n);
        if w > self.room {
            return Err(self.end(Why::Limit));
        }
        self.units = w;
        *self.ticks = self.base.saturating_add(w / UNITS_PER_TICK);
        self.next = w.saturating_add(STEP).min(self.room.saturating_add(1));
        Ok(())
    }

    /// Pay for the misses the model counted since the last call, before the
    /// accesses they stand for are made: a charge the limit does not cover
    /// is refused whole, and the pass ends before that work.
    #[inline]
    fn pay_misses(&mut self, cache: &mut Cache) -> Result<(), End> {
        let m = std::mem::take(&mut cache.pending);
        if m == 0 {
            return Ok(());
        }
        self.pay((m << CACHE_SAMPLE).saturating_mul(self.miss))?;
        self.misses += m;
        Ok(())
    }

    /// End the pass. The first reason given is the one that counts.
    #[cold]
    pub(crate) fn end(&mut self, why: Why) -> End {
        if self.over.is_none() {
            self.over = Some(why);
            self.at = self.step;
            self.next = 0;
            self.publish();
        }
        End
    }

    fn step(&mut self, name: &'static str) {
        self.step = name;
        #[cfg(test)]
        self.trace.push((name, self.units));
    }

    /// The solver's clock shows all of the pass's work.
    pub(crate) fn publish(&mut self) {
        *self.ticks = self.base.saturating_add(self.units / UNITS_PER_TICK);
    }
}

// ---------------------------------------------------------------------------
// tables
// ---------------------------------------------------------------------------

/// An empty table with room for `n` entries: paid (a unit for 64 bytes),
/// asked of the memory guard, then made by an allocation that may fail.
fn made<T>(ck: &mut Clock, n: usize) -> Result<Table<T>, End> {
    let bytes = (n as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    ck.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    let mut t: Table<T> = Table::new();
    if t.try_reserve_exact(n).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    Ok(t)
}

/// `made`, with `n` entries of `value`.
fn filled<T: Clone>(ck: &mut Clock, n: usize, value: T) -> Result<Table<T>, End> {
    let mut t = made(ck, n)?;
    t.resize(n, value);
    Ok(t)
}

/// Room for `more` entries in a list that grows with what the pass finds:
/// through the memory guard, by doubling with room for that, by less
/// without, and not at all when the memory is not there.
#[inline]
fn grow<T>(ck: &mut Clock, list: &mut Vec<T>, more: usize) -> Result<(), End> {
    if list.capacity() - list.len() >= more || crate::room::try_make_room(list, more) {
        Ok(())
    } else {
        Err(ck.end(Why::NoRoom))
    }
}

#[inline]
fn push<T>(ck: &mut Clock, list: &mut Vec<T>, x: T) -> Result<(), End> {
    grow(ck, list, 1)?;
    list.push(x);
    Ok(())
}

#[inline]
fn extend<T: Copy>(ck: &mut Clock, list: &mut Vec<T>, s: &[T]) -> Result<(), End> {
    grow(ck, list, s.len())?;
    list.extend_from_slice(s);
    Ok(())
}

/// Room for `more` entries in a hash map: asked of the memory guard first
/// (a doubling, as the map grows), then by an allocation that may fail.
fn map_room<K: Eq + Hash, V, S: BuildHasher>(ck: &mut Clock, map: &mut HashMap<K, V, S>, more: usize) -> Result<(), End> {
    if map.capacity() - map.len() >= more {
        return Ok(());
    }
    let want = (map.len() + more).max(2 * map.capacity()).max(8);
    let bytes = (want as u64).saturating_mul(std::mem::size_of::<(K, V)>() as u64 + 1).saturating_mul(8) / 7 + 64;
    ck.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() || map.try_reserve(want - map.len()).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    Ok(())
}

/// A copy of `s` made by an allocation that may fail.
fn copied<T: Copy>(ck: &mut Clock, s: &[T]) -> Result<Vec<T>, End> {
    let mut v = Vec::new();
    if v.try_reserve_exact(s.len()).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    v.extend_from_slice(s);
    Ok(v)
}

/// Lists by literal, one after the other (compressed rows); every list
/// sorted.
struct Csr {
    start: Table<u32>,
    list: Table<u32>,
}

impl Csr {
    #[inline]
    fn of(&self, x: Lit) -> &[u32] {
        &self.list[self.start[x as usize] as usize..self.start[x as usize + 1] as usize]
    }

    /// Is y in x's list? The lists are symmetric, so the shorter one is
    /// searched.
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

/// The tool's hasher for numbers that are hashes already.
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

/// The hasher of the other maps of the reading (literals, pairs, sets): fixed
/// keys, so that the order in which a map is visited, and with it where
/// another map grows and what its growth is charged, is the same in every run.
/// With the standard library's seed, drawn at random in every run, the pass's
/// work differed by a few units from one run to the next (bead
/// SAT-playground-d96.123.11).
type Fixed = std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>;

/// Sorted literal sets, each kept once, numbered in the order they came.
struct Sets {
    arena: Table<u32>,
    start: Table<u64>,
    map: Map,
    next: Table<u32>,
}

impl Sets {
    fn new(ck: &mut Clock) -> Result<Sets, End> {
        let mut start: Table<u64> = Table::new();
        push(ck, &mut start, 0)?;
        Ok(Sets { arena: Table::new(), start, map: Map::default(), next: Table::new() })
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
    fn intern(&mut self, ck: &mut Clock, s: &[u32]) -> Result<(u32, bool), End> {
        ck.pay(s.len() as u64 + 1)?;
        if let Some(id) = self.find(s) {
            return Ok((id, false));
        }
        let id = self.len() as u32;
        grow(ck, &mut self.start, 1)?;
        grow(ck, &mut self.next, 1)?;
        map_room(ck, &mut self.map, 1)?;
        extend(ck, &mut self.arena, s)?;
        self.start.push(self.arena.len() as u64);
        let prev = self.map.insert(hash_lits(s), id).unwrap_or(NONE);
        self.next.push(prev);
        Ok((id, true))
    }
}

/// A mark by literal that is cleared by moving to the next stamp.
struct Marks {
    at: Table<u32>,
    stamp: u32,
}

impl Marks {
    fn new(ck: &mut Clock, n: usize) -> Result<Marks, End> {
        Ok(Marks { at: filled(ck, n, 0u32)?, stamp: 0 })
    }
    fn next(&mut self, ck: &mut Clock) -> Result<(), End> {
        if self.stamp == u32::MAX {
            ck.pay(self.at.len() as u64)?;
            self.at.iter_mut().for_each(|s| *s = 0);
            self.stamp = 0;
        }
        self.stamp += 1;
        Ok(())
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

// ---------------------------------------------------------------------------
// the formula and unit propagation
// ---------------------------------------------------------------------------

/// One clause of the buffer as the tool reads it: every literal once, in
/// the order of its first occurrence, into `cur`. False for a clause with x
/// and not x (the tool drops it).
fn clean(c: &[i32], cur: &mut Vec<Lit>, seen: &mut [u32], stamp: &mut u32) -> bool {
    cur.clear();
    let mut both_signs = false;
    if c.len() <= 8 {
        for &l in c {
            let x = code(l);
            let mut twice = false;
            for &y in cur.iter() {
                if y == x {
                    twice = true;
                    break;
                }
                if y == x ^ 1 {
                    both_signs = true;
                }
            }
            if !twice {
                cur.push(x);
            }
        }
    } else {
        if *stamp == u32::MAX {
            seen.iter_mut().for_each(|s| *s = 0);
            *stamp = 0;
        }
        *stamp += 1;
        for &l in c {
            let x = code(l);
            if seen[x as usize] == *stamp {
                continue;
            }
            if seen[(x ^ 1) as usize] == *stamp {
                both_signs = true;
            }
            seen[x as usize] = *stamp;
            cur.push(x);
        }
    }
    !both_signs
}

/// Unit propagation with two watched literals and a trail, and the tool's
/// counts (tools/two-splits, `Prop`). The two-literal clauses are one list
/// by literal (`bstart`, `blist`); only the longer clauses are in the store.
struct Prop<'c, 'a> {
    nv: usize,
    val: Table<i8>,
    /// by literal: the long clauses (places in the store) that watch it
    watch: Watches,
    bstart: Table<u32>,
    blist: Table<Lit>,
    /// the long clauses: length, then literals
    store: Table<u32>,
    trail: Table<Lit>,
    qhead: usize,
    ok: bool,
    root: usize,
    /// watch entries looked at (the tool's visits=)
    visits: u64,
    clock: &'c mut Clock<'a>,
    /// by literal: the clauses of two or more literals that hold it
    occ: Table<u32>,
    /// the tool's counted work after loading, its limit, and whether it
    /// was passed
    work: u64,
    budget: u64,
    over: bool,
    /// the long clauses by their place in the store (in `olong` once
    /// `compact`), and the sum of their sizes (one more each)
    long: Table<u32>,
    long_size: u64,
    olong: Table<Lit>,
    compact: bool,
    short: Table<u32>,
    short_size: u64,
    /// the tool's load= and scan= (counted apart from its limit)
    load: u64,
    scan: u64,
}

impl<'c, 'a> Prop<'c, 'a> {
    /// The tool's charge: count work against the tool's limit. `paid`: the
    /// work was paid on the clock as it was done; otherwise it is paid here.
    #[inline]
    fn charge(&mut self, n: u64) -> Result<bool, End> {
        self.clock.pay(n)?;
        Ok(self.charge_paid(n))
    }

    #[inline]
    fn charge_paid(&mut self, n: u64) -> bool {
        self.work = self.work.saturating_add(n);
        if self.budget > 0 && self.work > self.budget {
            self.over = true;
        }
        self.over
    }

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

    #[inline]
    fn len_of(&self, at: usize) -> usize {
        if self.compact {
            self.olong[at] as usize
        } else {
            self.store[at] as usize
        }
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

    /// Drop from the long clauses every clause with a literal true at the
    /// root. Charged one scan of the lists as they were.
    fn drop_satisfied(&mut self, open: &mut Vec<Lit>) -> Result<bool, End> {
        let before = self.long_size + self.long.len() as u64 + self.short_size + self.short.len() as u64;
        self.clock.pay(before)?;
        let mut keep: Table<u32> = made(self.clock, self.long.len())?;
        let mut olong: Table<Lit> = made(self.clock, self.long_size as usize)?;
        for i in 0..self.long.len() {
            let at = self.long[i] as usize;
            if !self.open_of(at, open) || open.len() < 2 {
                continue;
            }
            keep.push(olong.len() as u32);
            olong.push(open.len() as u32);
            olong.extend_from_slice(open);
        }
        let mut short: Table<u32> = made(self.clock, self.short.len())?;
        let mut short_size = 0u64;
        for i in 0..self.short.len() {
            let at = self.short[i] as usize;
            if !self.open_of_inner(at, open) || open.len() < 2 {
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
        Ok(self.charge_paid(before))
    }

    /// The first look at the long clauses after the root's propagation (the
    /// tool's classify): counted apart, in `scan`.
    fn classify(&mut self, m: usize, open: &mut Vec<Lit>) -> Result<(), End> {
        if self.trail.is_empty() {
            let before = self.long.len() as u64;
            self.clock.pay(2 * before)?;
            let mut long: Table<u32> = made(self.clock, self.long.len())?;
            let mut short: Table<u32> = made(self.clock, self.long.len())?;
            let (mut ls, mut ss) = (0u64, 0u64);
            for &at in self.long.iter() {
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
            return Ok(());
        }
        let before = self.long_size + self.long.len() as u64;
        self.clock.pay(before)?;
        let mut keep: Table<u32> = made(self.clock, self.long.len())?;
        let mut olong: Table<Lit> = Table::new();
        let mut short: Table<u32> = made(self.clock, self.long.len())?;
        let mut short_size = 0u64;
        for i in 0..self.long.len() {
            let at = self.long[i] as usize;
            if !self.open_of_inner(at, open) || open.len() < 2 {
                continue;
            }
            if open.len() >= m {
                keep.push(olong.len() as u32);
                grow(self.clock, &mut olong, open.len() + 1)?;
                olong.push(open.len() as u32);
                olong.extend_from_slice(open);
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
        Ok(())
    }

    /// The other literals of the two-literal clauses that hold x.
    #[inline]
    fn bin(&self, x: Lit) -> &[Lit] {
        &self.blist[self.bstart[x as usize] as usize..self.bstart[x as usize + 1] as usize]
    }

    /// The cost of looking at u's implications, as the tool counts it.
    #[inline]
    fn adj_cost(&self, extra: &Csr, u: Lit) -> u64 {
        1 + self.bin(u ^ 1).len() as u64 + extra.of(u).len() as u64
    }

    /// Every open literal o with u -> o by a clause of two open literals.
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

    #[inline(always)]
    fn set(&mut self, x: Lit) {
        self.val[x as usize] = 1;
        self.val[(x ^ 1) as usize] = -1;
        debug_assert!(self.trail.len() < self.trail.capacity());
        self.trail.push(x);
    }

    /// Follow every literal on the trail not followed yet; true on a
    /// conflict. Paid before it is done: a literal's two lists when it is
    /// taken off the trail, a look inside a long clause one literal at a
    /// time.
    fn propagate(&mut self) -> Result<bool, End> {
        while self.qhead < self.trail.len() {
            let fl = self.trail[self.qhead] ^ 1;
            let (bs, be) = (self.bstart[fl as usize] as usize, self.bstart[fl as usize + 1] as usize);
            let nb = be - bs;
            self.clock.pay(nb as u64 + self.watch[fl as usize].len() as u64 + 1)?;
            self.qhead += 1;
            self.visits += nb as u64;
            for k in bs..be {
                let o = self.blist[k];
                match self.val[o as usize] {
                    1 => {}
                    0 => self.set(o),
                    _ => return Ok(true),
                }
            }
            let mut ws = std::mem::take(&mut self.watch[fl as usize]);
            let n = ws.len();
            self.visits += n as u64;
            let (mut i, mut j) = (0, 0);
            let mut conflict = false;
            let mut end = false;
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
                    if self.clock.pay(1).is_err() {
                        end = true;
                        break;
                    }
                    if self.val[c[k] as usize] != -1 {
                        let to = c[k] as usize;
                        if !crate::room::try_make_room(&mut self.watch[to], 1) {
                            self.clock.end(Why::NoRoom);
                            end = true;
                            break;
                        }
                        c.swap(1, k);
                        self.watch[to].push(e);
                        moved = true;
                        break;
                    }
                }
                if end {
                    ws[j] = e;
                    j += 1;
                    break;
                }
                if moved {
                    continue;
                }
                ws[j] = e;
                j += 1;
                if self.val[o as usize] == -1 {
                    conflict = true;
                    break;
                }
                self.set(o);
            }
            while i < n {
                ws[j] = ws[i];
                j += 1;
                i += 1;
            }
            ws.truncate(j);
            self.watch[fl as usize] = ws;
            if end {
                return Err(End);
            }
            if conflict {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn back(&mut self, size: usize) {
        while self.trail.len() > size {
            let x = self.trail.pop().unwrap();
            self.val[x as usize] = 0;
            self.val[(x ^ 1) as usize] = 0;
        }
        self.qhead = size;
    }

    /// x is true in every model: set it at the root and propagate.
    fn fact(&mut self, x: Lit) -> Result<(), End> {
        debug_assert_eq!(self.trail.len(), self.root);
        if self.val[x as usize] == -1 {
            self.ok = false;
            return Ok(());
        }
        if self.val[x as usize] == 0 {
            self.set(x);
            if self.propagate()? {
                self.ok = false;
            }
        }
        self.root = self.trail.len();
        Ok(())
    }

    /// Does setting every literal of `g` false make propagation fail (or
    /// set one of them true)? Then the disjunction of g holds in every model.
    fn all_false_fails(&mut self, g: &[Lit]) -> Result<bool, End> {
        let base = self.trail.len();
        self.clock.pay(g.len() as u64 + 1)?;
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
            self.set(x ^ 1);
            match self.propagate() {
                Ok(false) => {}
                Ok(true) => {
                    fails = true;
                    break;
                }
                Err(e) => {
                    self.back(base);
                    return Err(e);
                }
            }
        }
        self.back(base);
        Ok(fails)
    }
}

/// The bytes of the tables made after the first look at the formula:
/// `n` literals, `nv` variables, `stored` long clauses with `long_lits`
/// literals, `bins` two-literal clauses, `units` unit clauses.
fn load_bytes(n: u64, nv: u64, stored: u64, long_lits: u64, bins: u64, units: u64) -> u64 {
    // by literal: its value, its watch list's head, the start of its list of
    // two-literal clauses and the fill of it
    let by_literal = n.saturating_mul(1 + 24 + 4 + 4);
    // the trail
    let by_variable = (nv + 1).saturating_mul(4);
    // the store (length and literals), the list of long clauses, two watch
    // entries a long clause and the allocator's share of every watch list
    // that is not empty, two entries a two-literal clause, the units
    let formula = 4u64
        .saturating_mul(long_lits + stored)
        .saturating_add(4 * stored)
        .saturating_add(8 * stored)
        .saturating_add(32 * n.min(2 * stored))
        .saturating_add(8 * bins)
        .saturating_add(4 * units);
    by_literal.saturating_add(by_variable).saturating_add(formula)
}

/// What the loading found besides the propagator.
struct Loaded {
    n_clauses: usize,
    /// the most literals of a clause in the store
    longest: usize,
}

/// The formula into the propagator, as the tool's `parse_dimacs` and
/// `Prop::new` read it, and unit propagation at the root. `lits` is the
/// stage's buffer: the clauses one after the other, each ended by a 0.
fn load<'c, 'a>(lits: &[i32], nv: usize, clock: &'c mut Clock<'a>, meter: Meter) -> Result<(Option<Prop<'c, 'a>>, Loaded), End> {
    clock.step("loading");
    let n = 2 * nv + 2;
    if nv > (1 << 30) - 2 {
        return Ok((None, Loaded { n_clauses: 0, longest: 0 }));
    }
    // first the counts: by literal its watches, its two-literal clauses and
    // its occurrences, and the sizes of the store
    let bytes = (n as u64).saturating_mul(16);
    clock.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    let mut count: Table<u32> = filled(clock, n, 0u32)?;
    let mut bcount: Table<u32> = filled(clock, n, 0u32)?;
    let mut occ: Table<u32> = filled(clock, n, 0u32)?;
    let mut seen: Table<u32> = filled(clock, n, 0u32)?;
    let mut stamp = 0u32;
    let mut cur: Table<Lit> = Table::new();
    let (mut n_clauses, mut stored, mut long_lits, mut bins, mut units, mut tool_store) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut longest = 0usize;
    let mut too_large = false;
    let mut from = 0usize;
    // the model of the cache (CACHE_BITS) sees the counts by literal
    let model = clock.miss > 0;
    let mut cache = Cache::new();
    for i in 0..lits.len() {
        if lits[i] != 0 {
            continue;
        }
        let c = &lits[from..i];
        from = i + 1;
        clock.pay(c.len() as u64 + 1)?;
        n_clauses += 1;
        if c.iter().any(|&l| l.unsigned_abs() as usize > nv) {
            return Err(clock.end(Why::Check));
        }
        grow(clock, &mut cur, c.len())?;
        if !clean(c, &mut cur, &mut seen, &mut stamp) {
            continue;
        }
        match cur.len() {
            0 => {}
            1 => units += 1,
            len => {
                if tool_store + len + 1 >= STORE_LIMIT {
                    too_large = true;
                    break;
                }
                if model {
                    for &x in cur.iter() {
                        cache.touch(1, x as u64, 4);
                    }
                    clock.pay_misses(&mut cache)?;
                }
                tool_store += len + 1;
                for &x in cur.iter() {
                    occ[x as usize] += 1;
                }
                if len == 2 {
                    bcount[cur[0] as usize] += 1;
                    bcount[cur[1] as usize] += 1;
                    bins += 1;
                } else {
                    count[cur[0] as usize] += 1;
                    count[cur[1] as usize] += 1;
                    stored += 1;
                    long_lits += len;
                    longest = longest.max(len);
                }
            }
        }
    }
    if too_large || stored + long_lits >= STORE_LIMIT {
        return Ok((None, Loaded { n_clauses, longest: 0 }));
    }
    // then every table at its size, in one question
    let bytes = load_bytes(n as u64, nv as u64, stored as u64, long_lits as u64, bins as u64, units as u64);
    clock.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    macro_rules! get {
        ($made:expr) => {
            match $made {
                Some(t) => t,
                None => return Err(clock.end(Why::NoRoom)),
            }
        };
    }
    fn quiet<T: Clone>(n: usize, v: Option<T>) -> Option<Table<T>> {
        let mut t: Table<T> = Table::new();
        t.try_reserve_exact(n).ok()?;
        if let Some(v) = v {
            t.resize(n, v);
        }
        Some(t)
    }
    let mut watch: Watches = get!(watches(n));
    clock.pay(n as u64)?;
    for x in 0..n {
        if count[x] != 0 && watch[x].try_reserve_exact(count[x] as usize).is_err() {
            return Err(clock.end(Why::NoRoom));
        }
    }
    let mut bstart: Table<u32> = get!(quiet(n + 1, Some(0u32)));
    for x in 0..n {
        bstart[x + 1] = bstart[x] + bcount[x];
    }
    let mut blist: Table<Lit> = get!(quiet(bstart[n] as usize, Some(0u32)));
    let mut bfill: Table<u32> = get!(quiet(n, None::<u32>));
    bfill.extend_from_slice(&bstart[..n]);
    drop(count);
    drop(bcount);
    let mut store: Table<u32> = get!(quiet(stored + long_lits, None::<u32>));
    let mut long: Table<u32> = get!(quiet(stored, None::<u32>));
    let mut unit_list: Table<Lit> = get!(quiet(units, None::<u32>));
    let mut long_size = 0u64;
    let mut empty = false;
    let mut from = 0usize;
    for i in 0..lits.len() {
        if lits[i] != 0 {
            continue;
        }
        let c = &lits[from..i];
        from = i + 1;
        clock.pay(c.len() as u64 + 1)?;
        if !clean(c, &mut cur, &mut seen, &mut stamp) {
            continue;
        }
        match cur.len() {
            0 => empty = true,
            1 => unit_list.push(cur[0]),
            len => {
                let (a, b) = (cur[0], cur[1]);
                if len == 2 {
                    blist[bfill[a as usize] as usize] = b;
                    bfill[a as usize] += 1;
                    blist[bfill[b as usize] as usize] = a;
                    bfill[b as usize] += 1;
                } else {
                    let at = store.len() as u32;
                    store.push(len as u32);
                    store.extend_from_slice(&cur);
                    watch[a as usize].push(at);
                    watch[b as usize].push(at);
                    long.push(at);
                    long_size += len as u64 + 1;
                }
            }
        }
    }
    drop(bfill);
    drop(seen);
    drop(cur);
    let val: Table<i8> = get!(quiet(n, Some(0i8)));
    let trail: Table<Lit> = get!(quiet(nv + 1, None::<u32>));
    let mut p = Prop {
        nv,
        val,
        watch,
        bstart,
        blist,
        store,
        trail,
        qhead: 0,
        ok: !empty,
        root: 0,
        visits: 0,
        clock,
        occ,
        work: 0,
        budget: meter.base,
        over: false,
        long,
        long_size,
        olong: Table::new(),
        compact: false,
        short: Table::new(),
        short_size: 0,
        load: 0,
        scan: 0,
    };
    p.clock.pay(unit_list.len() as u64)?;
    for &u in unit_list.iter() {
        match p.val[u as usize] {
            -1 => p.ok = false,
            0 => p.set(u),
            _ => {}
        }
    }
    if p.ok && p.propagate()? {
        p.ok = false;
    }
    p.root = p.trail.len();
    p.clock.pay(p.trail.len() as u64)?;
    let cost: u64 = p.trail.iter().map(|&x| 1 + p.occ[(x ^ 1) as usize] as u64).sum();
    p.load = cost + tool_store as u64;
    Ok((Some(p), Loaded { n_clauses, longest }))
}

// ---------------------------------------------------------------------------
// what the reading found, and its counts
// ---------------------------------------------------------------------------

/// The tool's counts, for the status line (the tool's names).
#[derive(Default, Debug)]
pub struct Res {
    pub status: &'static str,
    pub place: &'static str,
    pub vars: Option<usize>,
    pub clauses: Option<usize>,
    pub root_units: Option<usize>,
    pub rounds: Option<usize>,
    pub failed: Option<usize>,
    pub exclusions: Option<u64>,
    pub read_clauses: Option<u64>,
    pub long_skipped: Option<u64>,
    pub no_pair: Option<u64>,
    pub cliques: Option<usize>,
    pub guard_split: Option<usize>,
    pub trace_split: Option<usize>,
    pub other_split: Option<usize>,
    pub unsplit: Option<usize>,
    pub candidates: Option<usize>,
    pub unions: Option<usize>,
    pub plus_one: Option<usize>,
    pub selected: Option<usize>,
    pub columns: Option<usize>,
    pub e_literals: Option<usize>,
    pub groups: Option<usize>,
    pub components: Option<usize>,
    pub small: Option<usize>,
    pub odd: Option<usize>,
    pub peeled: Option<usize>,
    pub wide: Option<usize>,
    pub wide_free: Option<usize>,
    pub wide_groups: Option<usize>,
    pub wide_literals: Option<usize>,
    pub wide_fixed: Option<usize>,
    pub wide_contradictions: Option<usize>,
    pub small_literals: Option<usize>,
    pub odd_literals: Option<usize>,
    pub largest: Option<String>,
    pub comp: Option<String>,
    pub load_work: Option<u64>,
    pub scan_work: Option<u64>,
    pub long_clauses: Option<usize>,
    pub long_slots: Option<u64>,
    pub read_slots: Option<u64>,
    pub probe_work: Option<u64>,
    pub group_work: Option<u64>,
    pub probes: Option<u64>,
    pub max_probe: Option<u64>,
    pub tied_splits: Option<usize>,
    pub classes: Option<usize>,
    pub tied: Option<usize>,
    pub left_out: Option<usize>,
    pub work: Option<u64>,
    pub budget: Option<u64>,
    pub visits: Option<u64>,
    // the pass's own counts
    /// what the pass did: refuted, handed (clauses for the search), or
    /// nothing
    pub outcome: &'static str,
    /// components handed over, and those left out for more than 4,096 parts
    pub written_components: Option<usize>,
    pub write_skipped: Option<usize>,
    /// clauses handed to the search, their literals, fresh variables
    pub handed: Option<u64>,
    pub handed_literals: Option<u64>,
    pub fresh: Option<u64>,
    /// lines and terms of the proof
    pub proof_lines: Option<u64>,
    pub proof_terms: Option<u64>,
    /// the pass's units and its ticks
    pub units: u64,
    pub ticks: u64,
    /// the misses of the model of the cache (with `structdoublemiss` only)
    pub misses: Option<u64>,
    /// the step at which the solver's tick limit, the stop flag or a
    /// refusal of memory ended the pass (empty when it ran to its end)
    pub at: &'static str,
    /// wall time of the reading and of the hand-over, in milliseconds: for
    /// the report alone, never for a choice
    pub read_ms: Option<u128>,
    pub hand_ms: Option<u128>,
    /// the units the reading paid (the rest is the hand-over's)
    pub read_units: Option<u64>,
}

impl Res {
    fn limit(&mut self, place: &'static str) {
        self.status = "limit";
        self.place = place;
    }

    /// The counts of a reading that ended early with nothing found.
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

    /// The status line: `c structdouble status=... key=value ...`, the
    /// tool's keys first.
    pub fn line(&self) -> String {
        let mut s = format!("c structdouble status={}", self.status);
        let mut add = |k: &str, v: Option<String>| {
            if let Some(v) = v {
                let _ = write!(s, " {}={}", k, v);
            }
        };
        let u = |v: Option<usize>| v.map(|v| v.to_string());
        let w = |v: Option<u64>| v.map(|v| v.to_string());
        add("where", (!self.place.is_empty()).then(|| self.place.to_string()));
        add("outcome", (!self.outcome.is_empty()).then(|| self.outcome.to_string()));
        add("wide", u(self.wide));
        add("wide_free", u(self.wide_free));
        add("wide_groups", u(self.wide_groups));
        add("wide_literals", u(self.wide_literals));
        add("wide_fixed", u(self.wide_fixed));
        add("wide_contradictions", u(self.wide_contradictions));
        add("components", u(self.components));
        add("groups", u(self.groups));
        add("literals", u(self.e_literals));
        add("peeled", u(self.peeled));
        add("small", u(self.small));
        add("small_literals", u(self.small_literals));
        add("odd", u(self.odd));
        add("odd_literals", u(self.odd_literals));
        add("largest", self.largest.clone());
        add("vars", u(self.vars));
        add("clauses", u(self.clauses));
        add("root_units", u(self.root_units));
        add("rounds", u(self.rounds));
        add("failed", u(self.failed));
        add("exclusions", w(self.exclusions));
        add("read_clauses", w(self.read_clauses));
        add("long_skipped", w(self.long_skipped));
        add("no_pair", w(self.no_pair));
        add("cliques", u(self.cliques));
        add("guard_split", u(self.guard_split));
        add("trace_split", u(self.trace_split));
        add("other_split", u(self.other_split));
        add("unsplit", u(self.unsplit));
        add("candidates", u(self.candidates));
        add("unions", u(self.unions));
        add("plus_one", u(self.plus_one));
        add("selected", u(self.selected));
        add("columns", u(self.columns));
        add("tied_splits", u(self.tied_splits));
        add("classes", u(self.classes));
        add("tied", u(self.tied));
        add("left_out", u(self.left_out));
        add("probes", w(self.probes));
        add("max_probe", w(self.max_probe));
        add("load_work", w(self.load_work));
        add("scan_work", w(self.scan_work));
        add("long_clauses", u(self.long_clauses));
        add("long_slots", w(self.long_slots));
        add("read_slots", w(self.read_slots));
        add("probe_work", w(self.probe_work));
        add("group_work", w(self.group_work));
        add("work", w(self.work));
        add("budget", w(self.budget));
        add("visits", w(self.visits));
        add("written_components", u(self.written_components));
        add("write_skipped", u(self.write_skipped));
        add("handed", w(self.handed));
        add("handed_literals", w(self.handed_literals));
        add("fresh", w(self.fresh));
        add("proof_lines", w(self.proof_lines));
        add("proof_terms", w(self.proof_terms));
        add("units", Some(self.units.to_string()));
        add("ticks", Some(self.ticks.to_string()));
        add("misses", w(self.misses));
        add("at", (!self.at.is_empty()).then(|| self.at.to_string()));
        add("read_units", w(self.read_units));
        add("read_ms", self.read_ms.map(|v| v.to_string()));
        add("hand_ms", self.hand_ms.map(|v| v.to_string()));
        add("comp", self.comp.clone());
        s
    }
}

/// A component: its groups on the two sides (numbers into `groups`).
struct Comp {
    a: Vec<u32>,
    b: Vec<u32>,
    e: usize,
    fixed_a: usize,
    fixed_b: usize,
    contradiction: bool,
    /// on average at least three literals a group (2 e >= 3 (p + q))
    wide: bool,
}

/// What the reading found.
struct Found {
    groups: Vec<Vec<Lit>>,
    fixed: Vec<bool>,
    comps: Vec<Comp>,
    /// the literals true at the root after the failed literals
    root: Vec<Lit>,
    /// the failed literals, in the order found (their negations are facts)
    failed: Vec<Lit>,
}

// ---------------------------------------------------------------------------
// step 1: exclusions and failed literals
// ---------------------------------------------------------------------------

/// By literal: a member of a clause that is read.
fn member_literals(p: &mut Prop, open: &mut Vec<Lit>) -> Result<Table<bool>, End> {
    let n = 2 * p.nv + 2;
    let m = MIN_LEN;
    let mut mem = filled(p.clock, n, false)?;
    let mut cost = 0u64;
    for i in 0..p.long.len() {
        let at = p.long[i] as usize;
        let len = p.len_of(at);
        let c = 1 + if len < m { 0 } else { len as u64 };
        p.clock.pay(c)?;
        cost += c;
        if len < m {
            continue;
        }
        if !p.open_of(at, open) || open.len() < m || open.len() > MAX_CLAUSE_READ {
            continue;
        }
        for &x in open.iter() {
            mem[x as usize] = true;
        }
    }
    p.charge_paid(cost);
    Ok(mem)
}

/// The long clauses with exactly two open literals a and b and no true
/// literal at the root: the implications (not a -> b) and (not b -> a), by
/// literal, sorted, each once.
fn reduced_pairs(p: &mut Prop, first: bool, open: &mut Vec<Lit>) -> Result<Csr, End> {
    let n = 2 * p.nv + 2;
    let mut start: Table<u32> = filled(p.clock, n + 1, 0u32)?;
    if p.trail.is_empty() {
        if first {
            p.scan += 1;
        } else {
            p.charge(1)?;
        }
        return Ok(Csr { start, list: Table::new() });
    }
    let mut pairs: Table<(Lit, Lit)> = Table::new();
    for i in 0..p.long.len() {
        let at = p.long[i] as usize;
        p.clock.pay(p.len_of(at) as u64 + 1)?;
        if p.open_of(at, open) && open.len() == 2 {
            let (a, b) = (open[0], open[1]);
            grow(p.clock, &mut pairs, 2)?;
            pairs.push((a ^ 1, b));
            pairs.push((b ^ 1, a));
        }
    }
    for i in 0..p.short.len() {
        let at = p.short[i] as usize;
        p.clock.pay(p.store[at] as u64 + 1)?;
        if p.open_of_inner(at, open) && open.len() == 2 {
            let (a, b) = (open[0], open[1]);
            grow(p.clock, &mut pairs, 2)?;
            pairs.push((a ^ 1, b));
            pairs.push((b ^ 1, a));
        }
    }
    p.clock.pay(3 * n as u64 + 2 * pairs.len() as u64)?;
    for &(u, _) in pairs.iter() {
        start[u as usize + 1] += 1;
    }
    for x in 0..n {
        start[x + 1] += start[x];
    }
    let mut list: Table<u32> = filled(p.clock, pairs.len(), 0u32)?;
    let mut fill: Table<u32> = made(p.clock, n)?;
    fill.extend_from_slice(&start[..n]);
    for &(u, v) in pairs.iter() {
        list[fill[u as usize] as usize] = v;
        fill[u as usize] += 1;
    }
    drop(fill);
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
        p.scan += cost;
    } else {
        p.charge_paid(cost);
    }
    Ok(Csr { start, list })
}

/// One literal o of a list that probe_big::<true> walks: the model sees
/// its value and, when it is open, its mark, each paid before it is read.
#[inline(always)]
fn walk_modelled(clock: &mut Clock, val: &[i8], cache: &mut Cache, seen: &mut Marks, out: &mut Table<Lit>, o: Lit) -> Result<(), End> {
    cache.touch(3, o as u64, 6);
    clock.pay_misses(cache)?;
    if val[o as usize] == 0 {
        cache.touch(2, o as u64, 4);
        clock.pay_misses(cache)?;
        // (out has room for every literal: it never grows)
        if !seen.on(o) {
            seen.set(o);
            out.push(o);
        }
    }
    Ok(())
}

/// Breadth-first search from x in the binary implication graph at the
/// root, one generation at a time. The literals reached are left in `out`,
/// x first. Returns (x reaches a literal and its negation, cost). The cost
/// is paid as the literals are reached, before their lists are looked at.
/// With `MODEL` the model of the cache sees the value of every literal in
/// a list walked, the mark of every open one, and the start and first line
/// of the list of every literal reached; each miss is paid on the clock
/// before the access it stands for is made (not in the cost).
fn probe_big<const MODEL: bool>(p: &mut Prop, extra: &Csr, x: Lit, seen: &mut Marks, out: &mut Table<Lit>, cache: &mut Cache) -> Result<(bool, u64), End> {
    out.clear();
    seen.next(p.clock)?;
    seen.set(x);
    out.push(x);
    let c0 = p.adj_cost(extra, x);
    p.clock.pay(c0)?;
    let mut cost = c0;
    let mut from = 0usize;
    let mut conflict = false;
    loop {
        let to = out.len();
        for i in from..to {
            let u = out[i];
            if MODEL {
                // Prop::adj's walk, every access the model sees paid
                // before it is made: the two-literal clauses, then the
                // pairs read from longer clauses
                let fl = (u ^ 1) as usize;
                for k in p.bstart[fl] as usize..p.bstart[fl + 1] as usize {
                    walk_modelled(p.clock, &p.val, cache, seen, out, p.blist[k])?;
                }
                for &o in extra.of(u) {
                    walk_modelled(p.clock, &p.val, cache, seen, out, o)?;
                }
            } else {
                // (out has room for every literal: it never grows)
                p.adj(extra, u, |v| {
                    if !seen.on(v) {
                        seen.set(v);
                        out.push(v);
                    }
                });
            }
        }
        if out.len() == to {
            break;
        }
        for i in to..out.len() {
            let v = out[i];
            if MODEL {
                // the start of v's list, then its first line, each paid
                // before it is read
                cache.touch(4, (v ^ 1) as u64, 4);
                p.clock.pay_misses(cache)?;
                cache.touch(5, p.bstart[(v ^ 1) as usize] as u64, 4);
                p.clock.pay_misses(cache)?;
            }
            let c = p.adj_cost(extra, v);
            p.clock.pay(c)?;
            cost += c;
            if seen.on(v ^ 1) {
                conflict = true;
            }
        }
        if conflict {
            break;
        }
        from = to;
    }
    debug_assert!(cache.pending == 0);
    Ok((conflict, cost))
}

/// Step 1: the "not both" lists between member literals, and the failed
/// literals. None when the reading ends here; `res` says why.
fn exclusions(p: &mut Prop, res: &mut Res, failed_out: &mut Vec<Lit>, open: &mut Vec<Lit>, meter: Meter) -> Result<Option<(Csr, Csr)>, End> {
    res.status = "none";
    res.root_units = Some(p.root);
    if !p.ok {
        res.status = "root-conflict";
        return Ok(None);
    }
    let n = 2 * p.nv + 2;
    p.clock.step("scan");
    p.classify(MIN_LEN, open)?;
    if p.long.is_empty() {
        res.read_slots = Some(0);
        res.rounds = Some(0);
        res.failed = Some(0);
        res.probes = Some(0);
        res.exclusions = Some(0);
        return Ok(None);
    }
    {
        let m = MIN_LEN;
        p.clock.pay(p.long.len() as u64)?;
        let slots: u64 = p.long.iter().map(|&at| p.len_of(at as usize)).filter(|&l| l >= m && l <= MAX_CLAUSE_READ).map(|l| l as u64).sum();
        res.read_slots = Some(slots);
        if p.budget > 0 && meter.per_slot > 0 {
            p.budget = p.budget.saturating_add(meter.per_slot.saturating_mul(slots));
        }
        if p.budget > 0 && meter.max > 0 {
            p.budget = p.budget.min(meter.max);
        }
        res.budget = Some(p.budget);
        if p.charge(p.long.len() as u64)? {
            res.limit("probing");
            return Ok(None);
        }
    }
    p.clock.step("probing");
    let mut probes = 0u64;
    let mut max_probe = 0u64;
    let mut seen = Marks::new(p.clock, n)?;
    let mut out: Table<Lit> = made(p.clock, n)?;
    let mem = member_literals(p, open)?;
    let extra = reduced_pairs(p, true, open)?;
    if p.over {
        res.limit("probing");
        return Ok(None);
    }
    let mut imp: Table<u32> = Table::new();
    let mut imp_start: Table<u32> = filled(p.clock, n + 1, 0u32)?;
    let mut failed: Table<Lit> = Table::new();
    p.clock.pay(n as u64)?;
    let model = p.clock.miss > 0;
    let mut cache = Cache::new();
    for x in 2..n {
        imp_start[x] = imp.len() as u32;
        if !mem[x] || p.val[x] != 0 {
            continue;
        }
        probes += 1;
        let (conflict, cost) = if model {
            probe_big::<true>(p, &extra, x as Lit, &mut seen, &mut out, &mut cache)?
        } else {
            probe_big::<false>(p, &extra, x as Lit, &mut seen, &mut out, &mut cache)?
        };
        max_probe = max_probe.max(cost);
        if p.charge_paid(cost) {
            res.limit("probing");
            return Ok(None);
        }
        if conflict {
            push(p.clock, &mut failed, x as Lit)?;
            continue;
        }
        grow(p.clock, &mut imp, out.len())?;
        for &z in &out[1..] {
            let y = z ^ 1;
            if mem[y as usize] {
                imp.push(y);
            }
        }
        if imp.len() > MAX_EXCLUSION_ENTRIES {
            res.limit("exclusions");
            return Ok(None);
        }
    }
    drop(out);
    drop(seen);
    imp_start[n] = imp.len() as u32;
    res.rounds = Some(1);
    // the failed literals are false in every model: set them false at the root
    let facts = failed.len();
    let r0 = p.root;
    for &x in failed.iter() {
        p.fact(x ^ 1)?;
        if !p.ok {
            res.status = "root-conflict";
            res.failed = Some(facts);
            res.probes = Some(probes);
            return Ok(None);
        }
    }
    p.clock.pay((p.root - r0) as u64)?;
    let cost: u64 = p.trail[r0..p.root].iter().map(|&l| 1 + p.occ[(l ^ 1) as usize] as u64).sum();
    p.charge(cost + failed.len() as u64)?;
    if !failed.is_empty() && p.drop_satisfied(open)? {
        res.limit("probing");
        return Ok(None);
    }
    let mut extra = extra;
    if !failed.is_empty() {
        // the round set literals at the root: the pairs of the final root
        extra = reduced_pairs(p, false, open)?;
    }
    res.failed = Some(facts);
    res.probes = Some(probes);
    res.max_probe = Some(max_probe);
    extend(p.clock, failed_out, &failed)?;
    drop(failed);
    // keep the lists of literals still open, each sorted without repeats
    p.clock.step("exclusions");
    p.clock.pay(n as u64 + 2 * imp.len() as u64)?;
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
    if p.charge(2 * w as u64)? {
        res.limit("exclusions");
        return Ok(None);
    }
    // In the binary implication graph x reaches not-y exactly when y
    // reaches not-x, and every open member was probed to the end against
    // the same graph: the lists are symmetric already.
    res.exclusions = Some(w as u64 / 2);
    if w == 0 {
        return Ok(None);
    }
    Ok(Some((Csr { start: imp_start, list: imp }, extra)))
}

// ---------------------------------------------------------------------------
// steps 2 to 7
// ---------------------------------------------------------------------------

/// The cliques found so far, and for every set tested whether it is one.
struct Cliques {
    sets: Sets,
    is_clique: Table<bool>,
    scratch: Table<u32>,
}

impl Cliques {
    /// Is r (any order) a clique of the exclusion graph? A quick look at a
    /// few pairs first; a set that passes is looked up, and checked in full
    /// the first time. Returns the set's number when it is a clique.
    fn test(&mut self, r: &[Lit], ex: &Csr, ck: &mut Clock) -> Result<Option<u32>, End> {
        let k = r.len();
        if k < 2 {
            return Ok(None);
        }
        ck.pay(2 * k as u64)?;
        for j in 1..k {
            if !ex.has(r[0], r[j]) {
                return Ok(None);
            }
        }
        for j in 2..k {
            if !ex.has(r[j - 1], r[j]) {
                return Ok(None);
            }
        }
        self.scratch.clear();
        extend(ck, &mut self.scratch, r)?;
        ck.pay(k as u64)?;
        self.scratch.sort_unstable();
        if let Some(id) = self.sets.find(&self.scratch) {
            return Ok(if self.is_clique[id as usize] { Some(id) } else { None });
        }
        let mut ok = true;
        let s = &self.scratch;
        'all: for i in 0..k {
            ck.pay((k - i) as u64)?;
            for j in i + 1..k {
                if !ex.has(s[i], s[j]) {
                    ok = false;
                    break 'all;
                }
            }
        }
        let scratch = std::mem::replace(&mut self.scratch, Table::new());
        let interned = self.sets.intern(ck, &scratch);
        self.scratch = scratch;
        let (id, _) = interned?;
        push(ck, &mut self.is_clique, ok)?;
        Ok(if ok { Some(id) } else { None })
    }
}

/// A pair of literals of `s` that do not exclude each other, or None.
fn bad_pair(s: &[Lit], ex: &Csr, ck: &mut Clock) -> Result<Option<(Lit, Lit)>, End> {
    let k = s.len();
    ck.pay(k as u64)?;
    for j in 1..k {
        if !ex.has(s[0], s[j]) {
            return Ok(Some((s[0], s[j])));
        }
    }
    for i in 1..k {
        ck.pay((k - i) as u64)?;
        for j in i + 1..k {
            if !ex.has(s[i], s[j]) {
                return Ok(Some((s[i], s[j])));
            }
        }
    }
    Ok(None)
}

fn without(ck: &mut Clock, s: &[Lit], a: Lit, b: Lit, out: &mut Table<Lit>) -> Result<(), End> {
    out.clear();
    grow(ck, out, s.len())?;
    out.extend(s.iter().copied().filter(|&x| x != a && x != b));
    Ok(())
}

/// Step 2 for one clause's open literals: the smallest guard sets (none,
/// one or two literals) that leave a clique of two or more.
fn decompose(o: &[Lit], cl: &mut Cliques, ex: &Csr, ck: &mut Clock, out: &mut Vec<(Lit, Lit, u32)>, r: &mut Table<Lit>, r2: &mut Table<Lit>) -> Result<(), End> {
    out.clear();
    if let Some(id) = cl.test(o, ex, ck)? {
        out.push((NONE, NONE, id));
        return Ok(());
    }
    let Some((a, b)) = bad_pair(o, ex, ck)? else { return Ok(()) };
    let mut single = false;
    for g in [a, b] {
        without(ck, o, g, NONE, r)?;
        if let Some(id) = cl.test(r, ex, ck)? {
            out.push((g, NONE, id));
            single = true;
        }
    }
    if single {
        return Ok(());
    }
    let mut pairs: [(Lit, Lit, u32); 4] = [(0, 0, 0); 4];
    let mut np = 0usize;
    for g1 in [a, b] {
        without(ck, o, g1, NONE, r)?;
        let Some((c, d)) = bad_pair(r, ex, ck)? else { continue };
        for g2 in [c, d] {
            without(ck, r, g2, NONE, r2)?;
            if let Some(id) = cl.test(r2, ex, ck)? {
                let (x, y) = if g1 < g2 { (g1, g2) } else { (g2, g1) };
                if !pairs[..np].iter().any(|&(u, v, _)| (u, v) == (x, y)) {
                    pairs[np] = (x, y, id);
                    np += 1;
                }
            }
        }
    }
    out.extend_from_slice(&pairs[..np]);
    Ok(())
}

fn mix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Colours of the literals by a few rounds of colour refinement over the
/// open long clauses at the root, as the tool computes them.
fn colours(p: &mut Prop, open: &mut Vec<Lit>) -> Result<Table<u64>, End> {
    let n = 2 * p.nv + 2;
    let m = MIN_LEN;
    let rounds = COLOUR_ROUNDS;
    let mut clauses: Table<u32> = Table::new();
    let mut scan = 0u64;
    for li in 0..p.long.len() {
        let at = p.long[li] as usize;
        let len = p.len_of(at);
        let c = 1 + if len < m { 0 } else { len as u64 };
        p.clock.pay(c)?;
        scan += c;
        if len < m {
            continue;
        }
        if !p.open_of(at, open) || open.len() < m {
            continue;
        }
        grow(p.clock, &mut clauses, open.len() + 1)?;
        clauses.extend_from_slice(open);
        clauses.push(NONE);
    }
    p.clock.pay(2 * n as u64)?;
    let mut col: Table<u64> = made(p.clock, n)?;
    for x in 0..n {
        col.push(mix64(((p.occ[x] as u64) << 32) | p.occ[x ^ 1] as u64));
    }
    let mut lits: Table<Lit> = Table::new();
    {
        let mut on: Table<bool> = filled(p.clock, n, false)?;
        p.clock.pay(clauses.len() as u64)?;
        for &x in clauses.iter() {
            if x != NONE {
                for y in [x, x ^ 1] {
                    if !on[y as usize] {
                        on[y as usize] = true;
                        push(p.clock, &mut lits, y)?;
                    }
                }
            }
        }
    }
    let mut acc: Table<u64> = filled(p.clock, n, 0u64)?;
    let mut new: Table<u64> = made(p.clock, lits.len())?;
    let each = clauses.len() as u64 + lits.len() as u64;
    for _ in 0..rounds {
        p.clock.pay(each)?;
        for &x in lits.iter() {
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
        new.clear();
        for &x in lits.iter() {
            new.push(mix64(col[x as usize] ^ mix64(col[(x ^ 1) as usize] ^ 0xd6e8_feb8_6659_fd93)).wrapping_add(acc[x as usize]));
        }
        for (i, &x) in lits.iter().enumerate() {
            col[x as usize] = new[i];
        }
    }
    p.clock.pay(each)?;
    p.charge_paid(scan + (rounds as u64 + 1) * each);
    Ok(col)
}

/// The key of a set of literals: a sum of a hash of their colours.
fn set_key(s: &[Lit], col: &[u64]) -> u64 {
    s.iter().fold(0u64, |h, &x| h.wrapping_add(mix64(col[x as usize] ^ 0x8cb9_2ba7_2f3d_8dd7)))
}

/// The tables of the selection that `take_class` updates.
struct Taking {
    /// by literal: the taken groups that hold it
    slot: Table<[u32; 2]>,
    taken: Vec<Vec<Lit>>,
    over: Table<u32>,
    over_stamp: Table<u32>,
    stamp: u32,
    cnt: HashMap<Lit, (u32, u32), Fixed>,
    pairs: HashMap<(u32, u32), u32, Fixed>,
}

/// One class of candidates that the order cannot tell apart: every one is
/// taken that can be taken beside the groups taken so far and conflicts
/// with no other one of the class that could be taken (the tool's
/// take_class). Returns how many were taken.
fn take_class(ck: &mut Clock, class: &[&[Lit]], t: &mut Taking) -> Result<usize, End> {
    let mut acc: Vec<usize> = Vec::new();
    grow(ck, &mut acc, class.len())?;
    for (i, g) in class.iter().enumerate() {
        t.stamp += 1;
        let mut ok = true;
        for &x in g.iter() {
            let s = t.slot[x as usize];
            if s[1] != NONE {
                ok = false;
                break;
            }
            let h = s[0];
            if h != NONE {
                let h = h as usize;
                if t.over_stamp[h] != t.stamp {
                    t.over_stamp[h] = t.stamp;
                    t.over[h] = 0;
                }
                t.over[h] += 1;
                if t.over[h] >= 2 {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            acc.push(i);
        }
    }
    let mut ok: Vec<bool> = Vec::new();
    grow(ck, &mut ok, acc.len())?;
    ok.resize(acc.len(), true);
    if acc.len() > 1 {
        t.cnt.clear();
        for (j, &i) in acc.iter().enumerate() {
            for &x in class[i].iter() {
                map_room(ck, &mut t.cnt, 1)?;
                let e = t.cnt.entry(x).or_insert((0, j as u32));
                e.0 += 1;
            }
        }
        t.pairs.clear();
        for (j, &i) in acc.iter().enumerate() {
            for &x in class[i].iter() {
                let (c, first) = t.cnt[&x];
                let in_taken = (t.slot[x as usize][0] != NONE) as u32;
                if c + in_taken > 2 {
                    ok[j] = false;
                } else if c == 2 && first as usize != j {
                    map_room(ck, &mut t.pairs, 1)?;
                    *t.pairs.entry((first, j as u32)).or_insert(0) += 1;
                }
            }
        }
        for (&(a, b), &shared) in t.pairs.iter() {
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
        let g = class[i];
        let id = t.taken.len() as u32;
        for &x in g.iter() {
            let s = &mut t.slot[x as usize];
            if s[0] == NONE {
                s[0] = id;
            } else {
                s[1] = id;
            }
        }
        grow(ck, &mut t.taken, 1)?;
        t.taken.push(copied(ck, g)?);
        push(ck, &mut t.over, 0)?;
        push(ck, &mut t.over_stamp, 0)?;
        took += 1;
    }
    Ok(took)
}

/// Steps 2 to 7.
fn groups_and_components(p: &mut Prop, ex: &Csr, extra: &Csr, res: &mut Res, open: &mut Vec<Lit>) -> Result<Option<Found>, End> {
    let n = 2 * p.nv + 2;
    let work0 = p.work;

    // 2: clauses read as cliques; for every clique the readers its guards give
    p.clock.step("cliques");
    let mut cl = Cliques { sets: Sets::new(p.clock)?, is_clique: Table::new(), scratch: Table::new() };
    let mut guard_readers: Table<(u32, Lit)> = Table::new();
    let mut clause_support: Table<u32> = Table::new();
    let mut is_k: Table<bool> = Table::new();
    let mut dec: Vec<(Lit, Lit, u32)> = Vec::with_capacity(8);
    let mut r1: Table<Lit> = Table::new();
    let mut r2: Table<Lit> = Table::new();
    let (mut read, mut long, mut unread) = (0u64, 0u64, 0u64);
    let m = MIN_LEN;
    {
        let cost: u64 = p.long.iter().map(|&at| 1 + if p.len_of(at as usize) < m { 0 } else { p.len_of(at as usize) as u64 }).sum();
        if p.charge(cost)? {
            res.limit("cliques");
            return Ok(None);
        }
    }
    for li in 0..p.long.len() {
        let at = p.long[li] as usize;
        if p.len_of(at) < m {
            continue;
        }
        if !p.open_of(at, open) || open.len() < m {
            continue;
        }
        if open.len() > MAX_CLAUSE_READ {
            long += 1;
            continue;
        }
        read += 1;
        let s0 = open.len().saturating_sub(2).max(2);
        if open.iter().filter(|&&x| ex.of(x).len() + 1 < s0).take(open.len() - s0 + 1).count() > open.len() - s0 {
            unread += 1;
            continue;
        }
        decompose(open, &mut cl, ex, p.clock, &mut dec, &mut r1, &mut r2)?;
        if p.charge(4 * open.len() as u64)? {
            res.limit("cliques");
            return Ok(None);
        }
        for &(g1, g2, id) in dec.iter() {
            let id = id as usize;
            if is_k.len() < cl.sets.len() {
                let more = cl.sets.len() - is_k.len();
                grow(p.clock, &mut is_k, more)?;
                grow(p.clock, &mut clause_support, more)?;
                is_k.resize(cl.sets.len(), false);
                clause_support.resize(cl.sets.len(), 0);
            }
            is_k[id] = true;
            clause_support[id] += 1;
            for g in [g1, g2] {
                if g != NONE {
                    push(p.clock, &mut guard_readers, (id as u32, g ^ 1))?;
                }
            }
        }
    }
    drop(r1);
    drop(r2);
    {
        let more = cl.sets.len().saturating_sub(is_k.len());
        grow(p.clock, &mut is_k, more)?;
        grow(p.clock, &mut clause_support, more)?;
        is_k.resize(cl.sets.len(), false);
        clause_support.resize(cl.sets.len(), 0);
    }
    res.read_clauses = Some(read);
    res.long_skipped = Some(long);
    res.no_pair = Some(unread);
    p.clock.pay(cl.sets.len() as u64 + 1)?;
    let mut kids: Table<u32> = Table::new();
    for i in 0..cl.sets.len() as u32 {
        if is_k[i as usize] {
            push(p.clock, &mut kids, i)?;
        }
    }
    res.cliques = Some(kids.len());
    let kc: u64 = kids.iter().map(|&k| (cl.sets.get(k).len() as u64).pow(2) / 2 + 1).sum();
    if p.charge(kc)? {
        res.limit("cliques");
        return Ok(None);
    }
    if kids.is_empty() {
        return Ok(None);
    }
    p.clock.pay(2 * guard_readers.len() as u64 + 1)?;
    guard_readers.sort_unstable();
    guard_readers.dedup();

    // which cliques hold a literal
    let mut mstart: Table<u32> = filled(p.clock, n + 1, 0u32)?;
    let mut total = 0usize;
    for &k in kids.iter() {
        total += cl.sets.get(k).len();
    }
    p.clock.pay(2 * total as u64 + 2 * n as u64)?;
    for &k in kids.iter() {
        for &x in cl.sets.get(k) {
            mstart[x as usize + 1] += 1;
        }
    }
    for x in 0..n {
        mstart[x + 1] += mstart[x];
    }
    let mut mlist: Table<u32> = filled(p.clock, mstart[n] as usize, 0u32)?;
    {
        let mut fill: Table<u32> = made(p.clock, n)?;
        fill.extend_from_slice(&mstart[..n]);
        for &k in kids.iter() {
            for &x in cl.sets.get(k) {
                mlist[fill[x as usize] as usize] = k;
                fill[x as usize] += 1;
            }
        }
    }
    let member = |x: Lit| -> &[u32] { &mlist[mstart[x as usize] as usize..mstart[x as usize + 1] as usize] };

    // 3: splits
    p.clock.step("splits");
    let mut cands = Sets::new(p.clock)?;
    let mut support: Table<u64> = Table::new();
    let mut in_k = Marks::new(p.clock, n)?;
    let mut hit = Marks::new(p.clock, n)?;
    let mut near = Marks::new(p.clock, n)?;
    let mut votes: HashMap<Vec<Lit>, u64, Fixed> = HashMap::default();
    let mut hits: HashMap<Lit, Vec<Lit>, Fixed> = HashMap::default();
    let mut reach2: HashMap<Lit, Option<Vec<Lit>>, Fixed> = HashMap::default();
    let mut d1: Table<Lit> = Table::new();
    let mut d2: Table<Lit> = Table::new();
    let mut kset: Table<Lit> = Table::new();
    let mut readers: Table<Lit> = Table::new();
    let mut p1: Table<Lit> = Table::new();
    let (mut gsplit, mut osplit, mut unsplit, mut tsplit_count) = (0usize, 0usize, 0usize, 0usize);
    let mut tied_splits = 0usize;
    let mut gr = 0usize;
    for &k in kids.iter() {
        kset.clear();
        extend(p.clock, &mut kset, cl.sets.get(k))?;
        in_k.next(p.clock)?;
        p.clock.pay(kset.len() as u64 + 1)?;
        for &x in kset.iter() {
            in_k.set(x);
        }
        while gr < guard_readers.len() && guard_readers[gr].0 < k {
            gr += 1;
        }
        let g0 = gr;
        while gr < guard_readers.len() && guard_readers[gr].0 == k {
            gr += 1;
        }
        readers.clear();
        grow(p.clock, &mut readers, gr - g0)?;
        readers.extend(guard_readers[g0..gr].iter().map(|&(_, t)| t));
        // a split as the part that holds K's smallest literal
        let canon = |ck: &mut Clock, part: &[Lit], kset: &[Lit]| -> Result<Vec<Lit>, End> {
            ck.pay(kset.len() as u64 + 1)?;
            if part.binary_search(&kset[0]).is_ok() {
                copied(ck, part)
            } else {
                let mut v: Vec<Lit> = Vec::new();
                grow(ck, &mut v, kset.len() - part.len().min(kset.len()))?;
                v.extend(kset.iter().copied().filter(|x| part.binary_search(x).is_err()));
                Ok(v)
            }
        };
        votes.clear();
        let mut cost = 0u64;
        for ri in 0..readers.len() {
            let t = readers[ri];
            if !reach2.contains_key(&t) {
                d1.clear();
                p.clock.pay(p.adj_cost(extra, t))?;
                grow(p.clock, &mut d1, p.adj_cost(extra, t) as usize)?;
                p.adj(extra, t, |o| d1.push(o));
                cost += d1.len() as u64 + 1;
                hit.next(p.clock)?;
                let mut set: Vec<Lit> = Vec::new();
                for &o in d1.iter() {
                    let x = o ^ 1;
                    if !member(x).is_empty() && !hit.on(x) {
                        hit.set(x);
                        push(p.clock, &mut set, x)?;
                    }
                }
                let mut steps = 0u64;
                for &z in d1.iter() {
                    d2.clear();
                    let c = p.adj_cost(extra, z);
                    p.clock.pay(c)?;
                    grow(p.clock, &mut d2, c as usize)?;
                    p.adj(extra, z, |o| d2.push(o));
                    steps += d2.len() as u64 + 1;
                    if steps > MAX_TWO_STEP {
                        break;
                    }
                    for &o in d2.iter() {
                        let x = o ^ 1;
                        if !member(x).is_empty() && !hit.on(x) {
                            hit.set(x);
                            push(p.clock, &mut set, x)?;
                        }
                    }
                }
                cost += steps;
                p.clock.pay(set.len() as u64 + 1)?;
                set.sort_unstable();
                map_room(p.clock, &mut reach2, 1)?;
                reach2.insert(t, if steps > MAX_TWO_STEP { None } else { Some(set) });
            }
            cost += kset.len() as u64 + 1;
            p.clock.pay(kset.len() as u64 + 1)?;
            let Some(set) = &reach2[&t] else { continue };
            p1.clear();
            grow(p.clock, &mut p1, kset.len())?;
            p1.extend(kset.iter().copied().filter(|x| set.binary_search(x).is_ok()));
            if p1.is_empty() || p1.len() == kset.len() {
                continue;
            }
            let c = canon(p.clock, &p1, &kset)?;
            map_room(p.clock, &mut votes, 1)?;
            *votes.entry(c).or_insert(0) += 1;
        }
        // 0: split by guard readers, 1: by two traces, 2: by readers outside
        let mut by = 0u8;
        let mut traces: Vec<Vec<Lit>> = Vec::new();
        if votes.is_empty() {
            near.next(p.clock)?;
            for xi in 0..kset.len() {
                let x = kset[xi];
                for &k2 in member(x) {
                    if k2 == k {
                        continue;
                    }
                    let s2 = cl.sets.get(k2);
                    cost += s2.len() as u64;
                    p.clock.pay(s2.len() as u64 + 1)?;
                    let mut tr: Vec<Lit> = Vec::new();
                    for &y in s2 {
                        near.set(y);
                        if in_k.on(y) {
                            push(p.clock, &mut tr, y)?;
                        }
                    }
                    push(p.clock, &mut traces, tr)?;
                }
            }
            for &x in kset.iter() {
                near.set(x);
            }
            p.clock.pay(2 * traces.len() as u64 + 1)?;
            traces.sort_unstable();
            traces.dedup();
            let mut tsplit: Vec<Vec<Lit>> = Vec::new();
            let mut best_ev = i64::MAX;
            for ti in 0..traces.len() {
                let tr = &traces[ti];
                cost += kset.len() as u64;
                p.clock.pay(kset.len() as u64 + 1)?;
                if tr.len() < 2 || kset.len() < tr.len() + 2 {
                    continue;
                }
                p1.clear();
                grow(p.clock, &mut p1, kset.len())?;
                p1.extend(kset.iter().copied().filter(|x| tr.binary_search(x).is_err()));
                if p1.len() + tr.len() != kset.len() || traces.binary_search_by(|t| t.as_slice().cmp(&p1[..])).is_err() {
                    continue;
                }
                let c = canon(p.clock, tr, &kset)?;
                let ev = (2 * c.len() as i64 - kset.len() as i64).abs();
                if ev < best_ev {
                    best_ev = ev;
                    tsplit.clear();
                }
                if ev == best_ev {
                    push(p.clock, &mut tsplit, c)?;
                }
            }
            if !tsplit.is_empty() {
                for c in tsplit {
                    map_room(p.clock, &mut votes, 1)?;
                    votes.insert(c, 2);
                }
                by = 1;
            }
        }
        if votes.is_empty() {
            // readers outside: literals that exclude members, not near K
            hits.clear();
            let mut steps = 0u64;
            for xi in 0..kset.len() {
                let x = kset[xi];
                d1.clear();
                let c = p.adj_cost(extra, x);
                p.clock.pay(c)?;
                grow(p.clock, &mut d1, c as usize)?;
                p.adj(extra, x, |o| d1.push(o ^ 1));
                steps += d1.len() as u64;
                for &t in d1.iter() {
                    if near.on(t) || near.on(t ^ 1) || readers.binary_search(&t).is_ok() {
                        continue;
                    }
                    map_room(p.clock, &mut hits, 1)?;
                    let list = hits.entry(t).or_default();
                    push(p.clock, list, x)?;
                }
                if steps > MAX_FALLBACK_STEPS {
                    break;
                }
            }
            cost += steps;
            if steps > MAX_FALLBACK_STEPS {
                hits.clear();
            }
            for (_, hp) in hits.iter_mut() {
                p.clock.pay(2 * hp.len() as u64 + 1)?;
                hp.sort_unstable();
                hp.dedup();
                if hp.len() < 2 || kset.len() - hp.len() < 2 {
                    continue;
                }
                let c = canon(p.clock, hp, &kset)?;
                p1.clear();
                grow(p.clock, &mut p1, kset.len())?;
                p1.extend(kset.iter().copied().filter(|x| c.binary_search(x).is_err()));
                if traces.binary_search(&c).is_ok() || traces.binary_search_by(|t| t.as_slice().cmp(&p1[..])).is_ok() {
                    continue;
                }
                map_room(p.clock, &mut votes, 1)?;
                *votes.entry(c).or_insert(0) += 1;
            }
            votes.retain(|_, n| *n >= 2);
            by = 2;
        }
        drop(traces);
        if p.charge_paid(cost) {
            res.limit("splits");
            return Ok(None);
        }
        if votes.is_empty() {
            unsplit += 1;
            add_cand(p.clock, &mut cands, &mut support, &kset, clause_support[k as usize] as u64)?;
            continue;
        }
        // the most readers; then the more even split; every split that is
        // as good when several are
        let klen = kset.len() as i64;
        let ev = |s: &Vec<Lit>| (2 * s.len() as i64 - klen).abs();
        p.clock.pay(3 * votes.len() as u64 + 1)?;
        let top = votes.iter().map(|(c, &cnt)| (cnt, -ev(c))).max().unwrap();
        let mut best: Vec<(Vec<Lit>, u64)> = Vec::new();
        for (c, &cnt) in votes.iter() {
            if (cnt, -ev(c)) == top {
                let kept = copied(p.clock, c)?;
                push(p.clock, &mut best, (kept, cnt))?;
            }
        }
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
            p1.clear();
            grow(p.clock, &mut p1, kset.len())?;
            p1.extend(kset.iter().copied().filter(|x| c.binary_search(x).is_err()));
            add_cand(p.clock, &mut cands, &mut support, &c, cnt)?;
            add_cand(p.clock, &mut cands, &mut support, &p1, cnt)?;
        }
    }
    drop(votes);
    drop(hits);
    drop(reach2);
    drop(d1);
    drop(d2);
    drop(in_k);
    drop(hit);
    drop(near);
    res.guard_split = Some(gsplit);
    res.other_split = Some(osplit);
    res.trace_split = Some(tsplit_count);
    res.unsplit = Some(unsplit);
    res.tied_splits = Some(tied_splits);
    res.candidates = Some(cands.len());
    if cands.len() == 0 {
        return Ok(None);
    }

    // 4: drop a candidate that is the union of two others
    p.clock.step("selection");
    let nc = cands.len();
    let mut cstart: Table<u32> = filled(p.clock, n + 1, 0u32)?;
    p.clock.pay(2 * cands.arena.len() as u64 + 2 * n as u64)?;
    for id in 0..nc as u32 {
        for &x in cands.get(id) {
            cstart[x as usize + 1] += 1;
        }
    }
    for x in 0..n {
        cstart[x + 1] += cstart[x];
    }
    let mut clist: Table<u32> = filled(p.clock, cstart[n] as usize, 0u32)?;
    {
        let mut fill: Table<u32> = made(p.clock, n)?;
        fill.extend_from_slice(&cstart[..n]);
        for id in 0..nc as u32 {
            for &x in cands.get(id) {
                clist[fill[x as usize] as usize] = id;
                fill[x as usize] += 1;
            }
        }
    }
    let mut sums: HashMap<u64, Vec<(u8, u32)>, Fixed> = HashMap::default();
    for &k in kids.iter() {
        let ks = cl.sets.get(k);
        p.clock.pay(ks.len() as u64 + 1)?;
        map_room(p.clock, &mut sums, 1)?;
        let list = sums.entry(ks.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)))).or_default();
        push(p.clock, list, (0, k))?;
    }
    for id in 0..nc as u32 {
        let cs = cands.get(id);
        p.clock.pay(cs.len() as u64 + 1)?;
        map_room(p.clock, &mut sums, 1)?;
        let list = sums.entry(cs.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)))).or_default();
        push(p.clock, list, (1, id))?;
    }
    let mut dropped: Table<bool> = filled(p.clock, nc, false)?;
    let mut unions = 0usize;
    let mut plus_one = 0usize;
    let mut gm = Marks::new(p.clock, n)?;
    let mut rest: Table<Lit> = Table::new();
    for id in 0..nc as u32 {
        let g = cands.get(id);
        if g.len() < 2 {
            continue;
        }
        gm.next(p.clock)?;
        p.clock.pay(g.len() as u64 + 1)?;
        for &x in g {
            gm.set(x);
        }
        let m0 = g[0];
        for &h in &clist[cstart[m0 as usize] as usize..cstart[m0 as usize + 1] as usize] {
            let hs = cands.get(h);
            p.clock.pay(1)?;
            if h == id || hs.len() >= g.len() {
                continue;
            }
            p.clock.pay(hs.len() as u64)?;
            if !hs.iter().all(|&x| gm.on(x)) {
                continue;
            }
            p.clock.pay(2 * g.len() as u64)?;
            rest.clear();
            grow(p.clock, &mut rest, g.len())?;
            rest.extend(g.iter().copied().filter(|x| hs.binary_search(x).is_err()));
            if cands.find(&rest).is_some() {
                dropped[id as usize] = true;
                unions += 1;
                break;
            }
        }
        if !dropped[id as usize] && g.len() >= 3 {
            let hg: u64 = g.iter().fold(0u64, |h, &x| h.wrapping_add(mix(x)));
            'plus: for &mm in g {
                p.clock.pay(1)?;
                let Some(list) = sums.get(&hg.wrapping_sub(mix(mm))) else { continue };
                for &(kind, j) in list.iter() {
                    let hs = if kind == 0 { cl.sets.get(j) } else { cands.get(j) };
                    p.clock.pay(1)?;
                    if hs.len() + 1 != g.len() || (kind == 1 && j == id) {
                        continue;
                    }
                    p.clock.pay(hs.len() as u64)?;
                    if hs.iter().all(|&x| gm.on(x)) && hs.binary_search(&mm).is_err() {
                        dropped[id as usize] = true;
                        plus_one += 1;
                        break 'plus;
                    }
                }
            }
        }
    }
    drop(sums);
    drop(gm);
    drop(rest);
    drop(cstart);
    drop(clist);
    res.unions = Some(unions);
    res.plus_one = Some(plus_one);
    let csize: u64 = (0..nc as u32).map(|i| cands.get(i).len() as u64 + 1).sum();
    if p.charge(4 * csize)? {
        res.limit("selection");
        return Ok(None);
    }

    // 5: selection
    let col = colours(p, open)?;
    p.clock.pay(4 * nc as u64 + 1)?;
    let mut order: Table<u32> = made(p.clock, nc)?;
    order.extend((0..nc as u32).filter(|&i| !dropped[i as usize]));
    let mut ckey: Table<u64> = made(p.clock, nc)?;
    for i in 0..nc as u32 {
        ckey.push(set_key(cands.get(i), &col));
    }
    order.sort_unstable_by(|&x, &y| {
        let (gx, gy) = (cands.get(x), cands.get(y));
        gy.len()
            .cmp(&gx.len())
            .then(support[y as usize].cmp(&support[x as usize]))
            .then(ckey[x as usize].cmp(&ckey[y as usize]))
            .then(gx.cmp(gy))
    });
    let mut t = Taking { slot: filled(p.clock, n, [NONE, NONE])?, taken: Vec::new(), over: Table::new(), over_stamp: Table::new(), stamp: 0, cnt: HashMap::default(), pairs: HashMap::default() };
    let (mut classes, mut tied, mut left_out) = (0usize, 0usize, 0usize);
    let mut class: Vec<&[Lit]> = Vec::new();
    let mut i = 0usize;
    while i < order.len() {
        let id = order[i];
        let same = |j: u32| cands.get(j).len() == cands.get(id).len() && support[j as usize] == support[id as usize] && ckey[j as usize] == ckey[id as usize];
        let mut j = i + 1;
        while j < order.len() && same(order[j]) {
            j += 1;
        }
        class.clear();
        grow(p.clock, &mut class, j - i)?;
        class.extend(order[i..j].iter().map(|&c| cands.get(c)));
        let size: u64 = class.iter().map(|g| g.len() as u64 + 1).sum();
        if p.charge(2 * size)? {
            res.limit("selection");
            return Ok(None);
        }
        let took = take_class(p.clock, &class, &mut t)?;
        classes += 1;
        if class.len() > 1 {
            tied += class.len();
        }
        left_out += class.len() - took;
        i = j;
    }
    drop(class);
    res.classes = Some(classes);
    res.tied = Some(tied);
    res.left_out = Some(left_out);
    drop(order);
    drop(ckey);
    drop(cands);
    drop(support);
    drop(dropped);
    // columns: a literal in one taken group with its neighbours in one other
    let mut cols = Sets::new(p.clock)?;
    let mut col_support: Table<u64> = Table::new();
    {
        let mut mm: Table<Lit> = Table::new();
        p.clock.pay(n as u64)?;
        for x in 2..n as Lit {
            let s = t.slot[x as usize];
            if s[0] == NONE || s[1] != NONE {
                continue;
            }
            let nb = ex.of(x);
            if p.charge(nb.len() as u64 + 1)? {
                res.limit("selection");
                return Ok(None);
            }
            let own = &t.taken[s[0] as usize];
            mm.clear();
            grow(p.clock, &mut mm, nb.len() + 1)?;
            mm.push(x);
            for &y in nb {
                let sy = t.slot[y as usize];
                if sy[0] != NONE && sy[1] == NONE && own.binary_search(&y).is_err() {
                    mm.push(y);
                }
            }
            if mm.len() < 2 || mm.len() > MAX_CLAUSE_READ {
                continue;
            }
            p.clock.pay(mm.len() as u64)?;
            mm.sort_unstable();
            if let Some(c) = cols.find(&mm) {
                col_support[c as usize] += 1;
                continue;
            }
            if cl.test(&mm, ex, p.clock)?.is_some() {
                let (c, new) = cols.intern(p.clock, &mm)?;
                if new {
                    push(p.clock, &mut col_support, 0)?;
                    p.charge((mm.len() as u64).pow(2) / 2 + 1)?;
                }
                col_support[c as usize] += 1;
            }
        }
    }
    p.clock.pay(4 * cols.len() as u64 + 1)?;
    let mut kcol: Table<u64> = made(p.clock, cols.len())?;
    for i in 0..cols.len() as u32 {
        kcol.push(set_key(cols.get(i), &col));
    }
    let mut corder: Table<u32> = made(p.clock, cols.len())?;
    corder.extend(0..cols.len() as u32);
    corder.sort_unstable_by(|&x, &y| {
        let (gx, gy) = (cols.get(x), cols.get(y));
        gy.len()
            .cmp(&gx.len())
            .then(col_support[y as usize].cmp(&col_support[x as usize]))
            .then(kcol[x as usize].cmp(&kcol[y as usize]))
            .then(gx.cmp(gy))
    });
    let mut ncols = 0usize;
    let mut class: Vec<&[Lit]> = Vec::new();
    let mut i = 0usize;
    while i < corder.len() {
        let id = corder[i];
        let same = |j: u32| cols.get(j).len() == cols.get(id).len() && col_support[j as usize] == col_support[id as usize] && kcol[j as usize] == kcol[id as usize];
        let mut j = i + 1;
        while j < corder.len() && same(corder[j]) {
            j += 1;
        }
        class.clear();
        grow(p.clock, &mut class, j - i)?;
        class.extend(corder[i..j].iter().map(|&c| cols.get(c)));
        let size: u64 = class.iter().map(|g| g.len() as u64 + 1).sum();
        if p.charge(2 * size)? {
            res.limit("selection");
            return Ok(None);
        }
        let took = take_class(p.clock, &class, &mut t)?;
        ncols += took;
        if class.len() > 1 {
            tied += class.len();
        }
        left_out += class.len() - took;
        i = j;
    }
    drop(class);
    res.tied = Some(tied);
    res.left_out = Some(left_out);
    drop(corder);
    drop(kcol);
    drop(cols);
    drop(col_support);
    drop(cl);
    drop(mlist);
    drop(mstart);
    drop(kids);
    drop(guard_readers);
    drop(clause_support);
    drop(is_k);
    res.selected = Some(t.taken.len());
    res.columns = Some(ncols);

    // 6: E, the groups cut down to E, components and their two colours
    p.clock.step("components");
    let slot = &t.slot;
    let mut groups: Vec<Vec<Lit>> = Vec::new();
    grow(p.clock, &mut groups, t.taken.len())?;
    groups.resize_with(t.taken.len(), Vec::new);
    p.clock.pay(n as u64)?;
    for x in 2..n {
        let s = slot[x];
        if s[1] != NONE {
            push(p.clock, &mut groups[s[0] as usize], x as Lit)?;
            push(p.clock, &mut groups[s[1] as usize], x as Lit)?;
        }
    }
    let ng = groups.len();
    let mut in_e: Table<bool> = filled(p.clock, n, false)?;
    let mut left: Table<u32> = made(p.clock, ng)?;
    p.clock.pay(2 * ng as u64 + 1)?;
    for g in groups.iter() {
        p.clock.pay(g.len() as u64)?;
        for &x in g {
            in_e[x as usize] = true;
        }
        left.push(g.len() as u32);
    }
    let mut queue: Table<u32> = made(p.clock, ng)?;
    queue.extend((0..ng as u32).filter(|&g| left[g as usize] == 1));
    let mut peeled = 0usize;
    while let Some(g) = queue.pop() {
        let g = g as usize;
        if left[g] != 1 {
            continue;
        }
        if p.charge(groups[g].len() as u64 + 1)? {
            res.limit("components");
            return Ok(None);
        }
        let x = match groups[g].iter().find(|&&x| in_e[x as usize]) {
            Some(&x) => x,
            None => return Err(p.clock.end(Why::Check)),
        };
        in_e[x as usize] = false;
        peeled += 1;
        left[g] = 0;
        let s = slot[x as usize];
        let other = if s[0] as usize == g { s[1] } else { s[0] } as usize;
        left[other] -= 1;
        if left[other] == 1 {
            push(p.clock, &mut queue, other as u32)?;
        }
    }
    drop(queue);
    for g in groups.iter_mut() {
        p.clock.pay(g.len() as u64 + 1)?;
        g.retain(|&x| in_e[x as usize]);
    }
    drop(in_e);
    drop(left);
    res.peeled = Some(peeled);
    let mut colour: Table<i8> = filled(p.clock, ng, -1i8)?;
    let mut comps: Vec<Comp> = Vec::new();
    let (mut small, mut odd, mut small_lits, mut odd_lits) = (0usize, 0usize, 0usize, 0usize);
    let mut stack: Table<u32> = made(p.clock, ng)?;
    let mut members: Table<u32> = made(p.clock, ng)?;
    for s0 in 0..ng {
        if groups[s0].is_empty() || colour[s0] != -1 {
            continue;
        }
        colour[s0] = 0;
        stack.clear();
        stack.push(s0 as u32);
        members.clear();
        members.push(s0 as u32);
        let mut is_odd = false;
        while let Some(i) = stack.pop() {
            let i = i as usize;
            if p.charge(groups[i].len() as u64 + 1)? {
                res.limit("components");
                return Ok(None);
            }
            for &x in groups[i].iter() {
                let s = slot[x as usize];
                let j = if s[0] as usize == i { s[1] } else { s[0] } as usize;
                if colour[j] == -1 {
                    colour[j] = 1 - colour[i];
                    // (every group is pushed once: the stack and the list hold ng at the most)
                    stack.push(j as u32);
                    members.push(j as u32);
                } else if colour[j] == colour[i] {
                    is_odd = true;
                }
            }
        }
        p.clock.pay(4 * members.len() as u64 + 1)?;
        let lits: usize = members.iter().map(|&g| groups[g as usize].len()).sum::<usize>() / 2;
        if is_odd {
            odd += 1;
            odd_lits += lits;
            continue;
        }
        let mut a: Vec<u32> = Vec::new();
        let mut b: Vec<u32> = Vec::new();
        grow(p.clock, &mut a, members.len())?;
        grow(p.clock, &mut b, members.len())?;
        a.extend(members.iter().copied().filter(|&g| colour[g as usize] == 0));
        b.extend(members.iter().copied().filter(|&g| colour[g as usize] == 1));
        if a.len() < 2 || b.len() < 2 {
            small += 1;
            small_lits += lits;
            continue;
        }
        // A is the side with more groups; on a tie the side whose groups by
        // size and key come first; when the two sides look alike that way,
        // the side of the group with the smallest literal
        let gkey = |g: u32| (groups[g as usize].len(), set_key(&groups[g as usize], &col));
        let profile = |ck: &mut Clock, side: &Vec<u32>| -> Result<Vec<(usize, u64)>, End> {
            let mut v: Vec<(usize, u64)> = Vec::new();
            grow(ck, &mut v, side.len())?;
            v.extend(side.iter().map(|&g| gkey(g)));
            v.sort_unstable();
            Ok(v)
        };
        let first = |side: &Vec<u32>| side.iter().map(|&g| groups[g as usize][0]).min().unwrap();
        let size: u64 = members.iter().map(|&g| groups[g as usize].len() as u64 + 1).sum();
        p.clock.pay(4 * size)?;
        let (pa, pb) = (profile(p.clock, &a)?, profile(p.clock, &b)?);
        if b.len() > a.len() || (b.len() == a.len() && (pb > pa || (pb == pa && first(&b) < first(&a)))) {
            std::mem::swap(&mut a, &mut b);
        }
        a.sort_unstable_by_key(|&g| (gkey(g), groups[g as usize][0]));
        b.sort_unstable_by_key(|&g| (gkey(g), groups[g as usize][0]));
        let e: usize = a.iter().map(|&g| groups[g as usize].len()).sum();
        let wide = 2 * e >= 3 * (a.len() + b.len());
        push(p.clock, &mut comps, Comp { a, b, e, fixed_a: 0, fixed_b: 0, contradiction: false, wide })?;
    }
    drop(stack);
    drop(members);
    res.small = Some(small);
    res.odd = Some(odd);
    res.small_literals = Some(small_lits);
    res.odd_literals = Some(odd_lits);
    res.e_literals = Some(comps.iter().map(|c| c.e).sum());

    // 7: every group a clique again, and its indicator at the root
    p.clock.step("fixed");
    let mut fixed: Vec<bool> = Vec::new();
    grow(p.clock, &mut fixed, ng)?;
    fixed.resize(ng, false);
    for c in comps.iter_mut() {
        for side in 0..2 {
            let gs = if side == 0 { &c.a } else { &c.b };
            let mut nfixed = 0;
            for &g in gs.iter() {
                let gl = &groups[g as usize];
                let cost: u64 = (0..gl.len()).map(|i| (gl.len() - i) as u64).sum();
                if p.charge(cost + 1 + gl.len() as u64)? {
                    res.limit("fixed");
                    return Ok(None);
                }
                for i in 0..gl.len() {
                    for j in i + 1..gl.len() {
                        if !ex.has(gl[i], gl[j]) {
                            // a group that is not a clique: never
                            return Err(p.clock.end(Why::Check));
                        }
                    }
                }
                if !c.wide {
                    continue;
                }
                let f = p.all_false_fails(gl)?;
                fixed[g as usize] = f;
                nfixed += f as usize;
            }
            if side == 0 {
                c.fixed_a = nfixed;
            } else {
                c.fixed_b = nfixed;
            }
        }
        let (fa, fb) = (c.fixed_a, c.fixed_b);
        c.contradiction = fa.max(fb) > c.a.len().min(c.b.len());
        // every literal of E in one group of each side
        let mut seen_a = 0usize;
        p.clock.pay(2 * c.e as u64 + 1)?;
        for &g in c.a.iter() {
            for &x in groups[g as usize].iter() {
                let s = slot[x as usize];
                let other = if s[0] == g { s[1] } else { s[0] };
                if colour[other as usize] == colour[g as usize] {
                    return Err(p.clock.end(Why::Check));
                }
                seen_a += 1;
            }
        }
        let e_b: usize = c.b.iter().map(|&g| groups[g as usize].len()).sum();
        if seen_a != c.e || e_b != c.e {
            return Err(p.clock.end(Why::Check));
        }
    }
    drop(colour);
    let ckey = |c: &Comp| -> u64 { c.a.iter().chain(&c.b).fold(0u64, |h, &g| h.wrapping_add(mix64(set_key(&groups[g as usize], &col)))) };
    let size: u64 = comps.iter().map(|c| (c.e + c.a.len() + c.b.len()) as u64 + 1).sum();
    p.clock.pay(4 * size + 1)?;
    let mut keyed: Vec<(Comp, u64)> = Vec::new();
    grow(p.clock, &mut keyed, comps.len())?;
    for c in comps.drain(..) {
        let k = ckey(&c);
        keyed.push((c, k));
    }
    keyed.sort_by(|(x, kx), (y, ky)| y.wide.cmp(&x.wide).then(y.e.cmp(&x.e)).then((y.a.len() + y.b.len()).cmp(&(x.a.len() + x.b.len()))).then(kx.cmp(ky)));
    comps.extend(keyed.into_iter().map(|(c, _)| c));
    let is_free = |c: &Comp| c.fixed_a + c.fixed_b < c.a.len() + c.b.len();
    let wide_n = comps.iter().filter(|c| c.wide).count();
    let wide_free = comps.iter().filter(|c| c.wide && is_free(c)).count();
    res.wide = Some(wide_n);
    res.wide_free = Some(wide_free);
    res.wide_groups = Some(comps.iter().filter(|c| c.wide).map(|c| c.a.len() + c.b.len()).sum());
    res.wide_literals = Some(comps.iter().filter(|c| c.wide).map(|c| c.e).sum());
    res.wide_fixed = Some(comps.iter().filter(|c| c.wide).map(|c| c.fixed_a + c.fixed_b).sum());
    res.wide_contradictions = Some(comps.iter().filter(|c| c.wide && c.contradiction).count());
    res.components = Some(comps.len());
    res.groups = Some(comps.iter().map(|c| c.a.len() + c.b.len()).sum());
    let sizes = |gs: &Vec<u32>| {
        let lo = gs.iter().map(|&g| groups[g as usize].len()).min().unwrap_or(0);
        let hi = gs.iter().map(|&g| groups[g as usize].len()).max().unwrap_or(0);
        format!("{}-{}", lo, hi)
    };
    let text: Vec<String> = comps
        .iter()
        .take(MAX_LISTED)
        .map(|c| format!("{}x{}:{}:a={}:b={}:fix={}+{}:{}", c.a.len(), c.b.len(), c.e, sizes(&c.a), sizes(&c.b), c.fixed_a, c.fixed_b, if c.wide { "wide" } else { "narrow" }))
        .collect();
    if !text.is_empty() {
        res.comp = Some(text.join(","));
        res.largest = Some(text[0].clone());
    }
    res.status = if wide_free > 0 {
        "found"
    } else if wide_n > 0 {
        "fixed"
    } else if !comps.is_empty() {
        "narrow"
    } else {
        "none"
    };
    res.group_work = Some(p.work - work0);
    let root = copied(p.clock, &p.trail[..p.root])?;
    drop(t);
    Ok(Some(Found { groups, fixed, comps, root, failed: Vec::new() }))
}

fn add_cand(ck: &mut Clock, cands: &mut Sets, support: &mut Table<u64>, s: &[Lit], w: u64) -> Result<(), End> {
    let (id, new) = cands.intern(ck, s)?;
    if new {
        push(ck, support, 0)?;
    }
    support[id as usize] += w;
    Ok(())
}

/// The tool's `--dump`: the components and their groups as DIMACS
/// literals, then the literals true at the root.
fn dump_text(found: &Found) -> String {
    let mut t = String::new();
    for (i, c) in found.comps.iter().enumerate() {
        let _ = writeln!(t, "component {} p={} q={} literals={} fixed_a={} fixed_b={} contradiction={} wide={}", i, c.a.len(), c.b.len(), c.e, c.fixed_a, c.fixed_b, c.contradiction as u8, c.wide as u8);
        for (side, gs) in [("A", &c.a), ("B", &c.b)] {
            for &g in gs.iter() {
                t.push_str(side);
                t.push_str(if found.fixed[g as usize] { " fixed" } else { " free" });
                for &x in found.groups[g as usize].iter() {
                    let _ = write!(t, " {}", dimacs(x));
                }
                t.push('\n');
            }
        }
    }
    let _ = write!(t, "root {}", found.root.len());
    for &x in found.root.iter() {
        let _ = write!(t, " {}", dimacs(x));
    }
    t.push('\n');
    t
}

// ---------------------------------------------------------------------------
// the proof and the clauses for the search
// ---------------------------------------------------------------------------

/// The clauses handed to the search: their literals, each clause ended by a
/// 0, and the proof line of each.
struct Kept {
    lits: Table<i32>,
    ids: Table<u64>,
}

/// Where the lines go: counted only (`w` None and `keep` None), or written
/// (with a proof file) and the clauses for the search listed. The same code
/// runs twice: the counting run pays for every line as it counts it; the
/// second run is paid for in one piece before its first line, and all it
/// asks of the clock is whether the stop flag is up, every `STEP` units.
struct Out<'w> {
    w: Option<&'w mut Writer>,
    keep: Option<&'w mut Kept>,
    paid: bool,
    since: u64,
    /// the id of the last line (the writer's count of constraints)
    id: u64,
    lines: u64,
    terms: u64,
    /// the longest line, in terms
    longest: u64,
    /// clauses handed over and their literals
    kept: (u64, u64),
    /// a line's text; and its terms so far
    line: String,
    toks: u64,
    /// the line is to be written (a writing run with a proof file)
    writing: bool,
}

impl<'w> Out<'w> {
    fn count(&mut self, ck: &mut Clock, terms: u64) -> Result<u64, End> {
        if self.paid {
            self.since += terms + 1;
            if self.since >= STEP {
                self.since = 0;
                ck.poll()?;
            }
        } else {
            ck.pay(terms + 1)?;
        }
        self.lines += 1;
        self.terms += terms;
        self.longest = self.longest.max(terms);
        self.id += 1;
        Ok(self.id)
    }

    fn written(&mut self, ck: &mut Clock, r: std::io::Result<u64>) -> Result<(), End> {
        match r {
            Ok(id) if id == self.id => Ok(()),
            Ok(_) => Err(ck.end(Why::Check)),
            Err(_) => Err(ck.end(Why::Proof)),
        }
    }

    /// A clause implied by unit propagation.
    fn rup(&mut self, ck: &mut Clock, clause: &[i32]) -> Result<u64, End> {
        let id = self.count(ck, clause.len() as u64 + 1)?;
        if self.writing {
            let r = self.w.as_mut().unwrap().rup(clause);
            self.written(ck, r)?;
        }
        Ok(id)
    }

    /// A clause that defines `var`: redundant under the witness var -> value.
    fn red(&mut self, ck: &mut Clock, clause: &[i32], var: i32, value: bool) -> Result<u64, End> {
        let id = self.count(ck, clause.len() as u64 + 2)?;
        if self.writing {
            let r = self.w.as_mut().unwrap().red_const(clause, var, value);
            self.written(ck, r)?;
        }
        Ok(id)
    }

    /// One half of the reification of `var`.
    fn red_terms(&mut self, ck: &mut Clock, terms: &[(i64, i32)], rhs: i64, var: i32, value: bool) -> Result<u64, End> {
        let id = self.count(ck, terms.len() as u64 + 2)?;
        if self.writing {
            let r = self.w.as_mut().unwrap().red_terms(terms, rhs, var, value);
            self.written(ck, r)?;
        }
        Ok(id)
    }

    // a `pol` line, piece by piece: `pol_id`, `pol_lit`, `pol_op`, then `pol_end`
    fn pol_start(&mut self) {
        self.line.clear();
        self.toks = 0;
    }
    fn pol_id(&mut self, id: u64) {
        self.toks += 1;
        if self.writing {
            if !self.line.is_empty() {
                self.line.push(' ');
            }
            let _ = write!(self.line, "{}", id);
        }
    }
    /// The literal axiom `l >= 0`.
    fn pol_lit(&mut self, l: i32) {
        self.toks += 1;
        if self.writing {
            if !self.line.is_empty() {
                self.line.push(' ');
            }
            if l > 0 {
                let _ = write!(self.line, "x{}", l);
            } else {
                let _ = write!(self.line, "~x{}", -l);
            }
        }
    }
    fn pol_op(&mut self, op: &str) {
        self.toks += 1;
        if self.writing {
            self.line.push(' ');
            self.line.push_str(op);
        }
    }
    fn pol_num_op(&mut self, k: u64, op: char) {
        self.toks += 2;
        if self.writing {
            let _ = write!(self.line, " {} {}", k, op);
        }
    }
    fn pol_end(&mut self, ck: &mut Clock) -> Result<u64, End> {
        let id = self.count(ck, self.toks)?;
        if self.writing {
            let r = self.w.as_mut().unwrap().pol(&self.line);
            self.written(ck, r)?;
        }
        Ok(id)
    }

    /// A clause for the search, with the line that proves it.
    fn hand(&mut self, ck: &mut Clock, clause: &[i32], id: u64) -> Result<(), End> {
        self.kept.0 += 1;
        self.kept.1 += clause.len() as u64;
        if let Some(k) = self.keep.as_mut() {
            // (the lists were made at the size the counting run gave)
            if k.ids.len() == k.ids.capacity() || k.lits.capacity() - k.lits.len() < clause.len() + 1 {
                return Err(ck.end(Why::Check));
            }
            k.lits.extend_from_slice(clause);
            k.lits.push(0);
            k.ids.push(if self.w.is_some() { id } else { 0 });
        }
        Ok(())
    }
}

/// The lines of one group's at-most-one constraint, from the exclusions
/// between its literals (each by `rup`, written just before the line that
/// adds it). Returns the id of the constraint "sum of not x >= m - 1".
fn amo(out: &mut Out, ck: &mut Clock, g: &[i32]) -> Result<u64, End> {
    let m = g.len();
    if m < 2 {
        return Ok(0);
    }
    let mut cur = out.rup(ck, &[-g[0], -g[1]])?;
    for j in 2..m {
        let mut first = 0u64;
        for i in 0..j {
            let e = out.rup(ck, &[-g[i], -g[j]])?;
            if i == 0 {
                first = e;
            }
        }
        out.pol_start();
        out.pol_id(cur);
        if j - 1 > 1 {
            out.pol_num_op((j - 1) as u64, '*');
        }
        for i in 0..j {
            out.pol_id(first + i as u64);
            out.pol_op("+");
        }
        out.pol_num_op(j as u64, 'd');
        cur = out.pol_end(ck)?;
    }
    Ok(cur)
}

/// What the lines of a group gave: its at-most-one constraint, its
/// indicator, the definition (-a v members) and the first of its clauses
/// (a v -x) (the others follow it), and "a >= the sum of its part".
#[derive(Clone, Copy, Default)]
struct Ind {
    var: i32,
    down: u64,
    up: u64,
    ge: u64,
}

/// A node of the totalizer: its outputs (a leaf: its input literal) and the
/// reification lines of every output ("at least j" and its converse).
struct Node {
    outs: Vec<i32>,
    r1: Vec<u64>,
    r2: Vec<u64>,
}

/// The totalizer over `xs`, numbered from `next` up as the tool numbers it
/// (both subtrees first, then this node's outputs).
fn totalizer(out: &mut Out, ck: &mut Clock, xs: &[i32], next: &mut i64, terms: &mut Vec<(i64, i32)>, clause: &mut Vec<i32>) -> Result<Node, End> {
    if xs.len() == 1 {
        return Ok(Node { outs: copied(ck, xs)?, r1: Vec::new(), r2: Vec::new() });
    }
    let mid = xs.len() / 2;
    let l = totalizer(out, ck, &xs[..mid], next, terms, clause)?;
    let r = totalizer(out, ck, &xs[mid..], next, terms, clause)?;
    let s = xs.len();
    let mut node = Node { outs: Vec::new(), r1: Vec::new(), r2: Vec::new() };
    grow(ck, &mut node.outs, s)?;
    grow(ck, &mut node.r1, s)?;
    grow(ck, &mut node.r2, s)?;
    for j in 1..=s {
        *next += 1;
        let o = *next as i32;
        node.outs.push(o);
        // o -> at least j of xs:  j ~o + sum xs >= j
        terms.clear();
        terms.push((j as i64, -o));
        terms.extend(xs.iter().map(|&x| (1i64, x)));
        node.r1.push(out.red_terms(ck, terms, j as i64, o, false)?);
        // not o -> at most j - 1:  (s - j + 1) o + sum ~xs >= s - j + 1
        terms.clear();
        terms.push(((s - j + 1) as i64, o));
        terms.extend(xs.iter().map(|&x| (1i64, -x)));
        node.r2.push(out.red_terms(ck, terms, (s - j + 1) as i64, o, true)?);
    }
    let (left_xs, right_xs) = (&xs[..mid], &xs[mid..]);
    let (na, nb) = (l.outs.len(), r.outs.len());
    for i in 0..=na {
        for j in 0..=nb {
            if i + j >= 1 {
                // ~L_i | ~R_j | o_{i+j}
                out.pol_start();
                for (c, cx, t) in [(&l, left_xs, i), (&r, right_xs, j)] {
                    if t == 0 {
                        for &x in cx {
                            out.pol_lit(x);
                            if out.toks > 1 {
                                out.pol_op("+");
                            }
                        }
                    } else if !c.r1.is_empty() {
                        out.pol_id(c.r1[t - 1]);
                        if out.toks > 1 {
                            out.pol_op("+");
                        }
                    }
                }
                out.pol_id(node.r2[i + j - 1]);
                if out.toks > 1 {
                    out.pol_op("+");
                }
                out.pol_op("s");
                out.pol_end(ck)?;
                clause.clear();
                if i > 0 {
                    clause.push(-l.outs[i - 1]);
                }
                if j > 0 {
                    clause.push(-r.outs[j - 1]);
                }
                clause.push(node.outs[i + j - 1]);
                let id = out.rup(ck, clause)?;
                out.hand(ck, clause, id)?;
            }
            if i + j < s {
                // L_{i+1} | R_{j+1} | ~o_{i+j+1}
                out.pol_start();
                for (c, cx, t) in [(&l, left_xs, i + 1), (&r, right_xs, j + 1)] {
                    if t > cx.len() {
                        for &x in cx {
                            out.pol_lit(-x);
                            if out.toks > 1 {
                                out.pol_op("+");
                            }
                        }
                    } else if !c.r2.is_empty() {
                        out.pol_id(c.r2[t - 1]);
                        if out.toks > 1 {
                            out.pol_op("+");
                        }
                    }
                }
                out.pol_id(node.r1[i + j]);
                if out.toks > 1 {
                    out.pol_op("+");
                }
                out.pol_op("s");
                out.pol_end(ck)?;
                clause.clear();
                if i < na {
                    clause.push(l.outs[i]);
                }
                if j < nb {
                    clause.push(r.outs[j]);
                }
                clause.push(-node.outs[i + j]);
                let id = out.rup(ck, clause)?;
                out.hand(ck, clause, id)?;
            }
        }
    }
    Ok(node)
}

/// One direction of the identity: the sum of "a >= its part" over one side
/// and of the definitions (-a v members) over the other. Every literal of E
/// is once in each, so they cancel: sum a(one side) + sum ~a(other) >= the
/// other side's number of parts.
fn identity(out: &mut Out, ck: &mut Clock, ge: &[Ind], down: &[Ind]) -> Result<u64, End> {
    out.pol_start();
    for (i, x) in ge.iter().enumerate() {
        out.pol_id(x.ge);
        if i > 0 {
            out.pol_op("+");
        }
    }
    for x in down.iter() {
        out.pol_id(x.down);
        out.pol_op("+");
    }
    out.pol_end(ck)
}

/// Every line for one component: the identity and its totalizer, the
/// clauses for the search; or, with `refute`, the refutation from the
/// fixed indicators (and the id of the empty clause).
fn emit(out: &mut Out, ck: &mut Clock, found: &Found, c: &Comp, next: &mut i64, refute: bool, scratch: &mut (Vec<i32>, Vec<(i64, i32)>, Vec<i32>)) -> Result<u64, End> {
    let (glits, terms, clause) = scratch;
    let groups: Vec<u32> = {
        let mut v = Vec::new();
        grow(ck, &mut v, c.a.len() + c.b.len())?;
        v.extend(c.a.iter().chain(c.b.iter()).copied());
        v
    };
    let mut ind: Vec<Ind> = Vec::new();
    grow(ck, &mut ind, groups.len())?;
    let mut amos: Vec<u64> = Vec::new();
    grow(ck, &mut amos, groups.len())?;
    // the at-most-one constraint of every group
    for &g in groups.iter() {
        glits.clear();
        grow(ck, glits, found.groups[g as usize].len())?;
        glits.extend(found.groups[g as usize].iter().map(|&x| dimacs(x)));
        amos.push(amo(out, ck, glits)?);
    }
    // the indicators: (-a v members), then (a v -x) for every member
    for &g in groups.iter() {
        *next += 1;
        let a = *next as i32;
        glits.clear();
        let gl = &found.groups[g as usize];
        grow(ck, glits, gl.len() + 1)?;
        glits.push(-a);
        glits.extend(gl.iter().map(|&x| dimacs(x)));
        let down = out.red(ck, glits, a, false)?;
        if !refute {
            out.hand(ck, glits, down)?;
        }
        let mut up = 0;
        for (i, &x) in gl.iter().enumerate() {
            let cl = [a, -dimacs(x)];
            let id = out.red(ck, &cl, a, true)?;
            if !refute {
                out.hand(ck, &cl, id)?;
            }
            if i == 0 {
                up = id;
            }
        }
        ind.push(Ind { var: a, down, up, ge: 0 });
    }
    // a >= the sum of its part
    for (k, &g) in groups.iter().enumerate() {
        let m = found.groups[g as usize].len() as u64;
        if m < 2 {
            ind[k].ge = ind[k].up;
            continue;
        }
        out.pol_start();
        out.pol_id(amos[k]);
        if m - 1 > 1 {
            out.pol_num_op(m - 1, '*');
        }
        for i in 0..m {
            out.pol_id(ind[k].up + i);
            out.pol_op("+");
        }
        out.pol_num_op(m, 'd');
        ind[k].ge = out.pol_end(ck)?;
    }
    let (p, q) = (c.a.len(), c.b.len());
    // the identity: sum a(A) + sum ~a(B) >= q, and sum a(B) + sum ~a(A) >= p
    let ident = identity(out, ck, &ind[..p], &ind[p..])?;
    let ident_back = identity(out, ck, &ind[p..], &ind[..p])?;
    if refute {
        // the failed literals, the disjunction of every fixed group and its
        // indicator, and the identity against them
        for &x in found.failed.iter() {
            out.rup(ck, &[-dimacs(x)])?;
        }
        let a_side = c.fixed_a > q;
        let (fixed_side, other_side, base) = if a_side { (&ind[..p], &ind[p..], ident_back) } else { (&ind[p..], &ind[..p], ident) };
        let side_groups = if a_side { &c.a } else { &c.b };
        let mut units: Vec<u64> = Vec::new();
        grow(ck, &mut units, side_groups.len())?;
        let mut is_fixed: Vec<bool> = Vec::new();
        grow(ck, &mut is_fixed, side_groups.len())?;
        for (k, &g) in side_groups.iter().enumerate() {
            let f = found.fixed[g as usize];
            is_fixed.push(f);
            if !f {
                continue;
            }
            glits.clear();
            grow(ck, glits, found.groups[g as usize].len())?;
            glits.extend(found.groups[g as usize].iter().map(|&x| dimacs(x)));
            out.rup(ck, glits)?;
            units.push(out.rup(ck, &[fixed_side[k].var])?);
        }
        out.pol_start();
        out.pol_id(base);
        for &u in units.iter() {
            out.pol_id(u);
            out.pol_op("+");
        }
        for x in other_side.iter() {
            out.pol_lit(-x.var);
            out.pol_op("+");
        }
        for (k, x) in fixed_side.iter().enumerate() {
            if !is_fixed[k] {
                out.pol_lit(x.var);
                out.pol_op("+");
            }
        }
        out.pol_end(ck)?;
        let id = out.rup(ck, &[])?;
        return Ok(id);
    }
    // the totalizer over a(A_1)..a(A_p), ~a(B_1)..~a(B_q)
    let mut xs: Vec<i32> = Vec::new();
    grow(ck, &mut xs, p + q)?;
    xs.extend(ind[..p].iter().map(|x| x.var));
    xs.extend(ind[p..].iter().map(|x| -x.var));
    terms.clear();
    grow(ck, terms, p + q + 1)?;
    grow(ck, clause, 3)?;
    let root = totalizer(out, ck, &xs, next, terms, clause)?;
    // at least q
    out.pol_start();
    out.pol_id(root.r2[q - 1]);
    out.pol_id(ident);
    out.pol_op("+");
    out.pol_op("s");
    out.pol_end(ck)?;
    let id = out.rup(ck, &[root.outs[q - 1]])?;
    out.hand(ck, &[root.outs[q - 1]], id)?;
    if q < root.outs.len() {
        // not at least q + 1
        out.pol_start();
        out.pol_id(root.r1[q]);
        out.pol_id(ident_back);
        out.pol_op("+");
        out.pol_op("s");
        out.pol_end(ck)?;
        let id = out.rup(ck, &[-root.outs[q]])?;
        out.hand(ck, &[-root.outs[q]], id)?;
    }
    Ok(0)
}

/// Every line of the components handed over (`refute`: the component whose
/// fixed indicators break the identity). Returns the id of the last line.
fn emit_all(out: &mut Out, ck: &mut Clock, found: &Found, pick: &[usize], refute: bool, first_var: i64) -> Result<(u64, i64), End> {
    let mut next = first_var - 1;
    let mut scratch: (Vec<i32>, Vec<(i64, i32)>, Vec<i32>) = (Vec::new(), Vec::new(), Vec::new());
    let mut last = 0;
    for &k in pick {
        last = emit(out, ck, found, &found.comps[k], &mut next, refute, &mut scratch)?;
    }
    Ok((last, next))
}

/// The lines and the clauses for the search. Counted first: every line and
/// every term, paid as it is counted; then the writing is paid in one piece
/// before the first line, so that a limit cannot leave half a proof, and the
/// memory for the clauses handed over is asked for in one question.
fn hand_over(ck: &mut Clock, derived: &mut Derived, vars: i32, found: &Found, res: &mut Res) -> Result<(), End> {
    // which components: the first one that the fixed indicators refute; or
    // every wide one with a free indicator and at most 4,096 parts
    let refuting = found.comps.iter().position(|c| c.wide && c.contradiction);
    let mut pick: Vec<usize> = Vec::new();
    let mut skipped = 0usize;
    match refuting {
        Some(k) => pick.push(k),
        None => {
            for (k, c) in found.comps.iter().enumerate() {
                if !c.wide || c.fixed_a + c.fixed_b == c.a.len() + c.b.len() {
                    continue;
                }
                if c.a.len() + c.b.len() > MAX_TOTALIZER_INPUTS {
                    skipped += 1;
                    continue;
                }
                push(ck, &mut pick, k)?;
            }
        }
    }
    res.written_components = Some(if refuting.is_some() { 0 } else { pick.len() });
    res.write_skipped = Some(skipped);
    if pick.is_empty() {
        res.outcome = "nothing";
        return Ok(());
    }
    let refute = refuting.is_some();
    ck.step("proof");
    let first_var = derived.last_var.max(vars) as i64 + 1;
    let from = derived.proof.as_ref().map_or(0, |w| w.constraints);
    // the counting run: every line and every term, each paid as it is counted
    let mut count = Out { w: None, keep: None, paid: false, since: 0, id: from, lines: 0, terms: 0, longest: 0, kept: (0, 0), line: String::new(), toks: 0, writing: false };
    let (_, top) = emit_all(&mut count, ck, found, &pick, refute, first_var)?;
    let fresh = top - (first_var - 1);
    if top >= i32::MAX as i64 {
        return Err(ck.end(Why::Size));
    }
    let (lines, terms, longest, kept_n) = (count.lines, count.terms, count.longest, count.kept);
    // the second run, paid in one piece before its first line: its terms at
    // what a written term costs, and the clauses it lists
    ck.pay(WRITE.saturating_mul(terms).saturating_add(lines).saturating_add(kept_n.0 + kept_n.1))?;
    // the clauses for the search: their list here, and the room for
    // everything that holds them from then on, asked in one piece
    let mut kept = Kept { lits: made(ck, (kept_n.0 + kept_n.1) as usize)?, ids: made(ck, kept_n.0 as usize)? };
    if kept_n.0 > 0 && crate::room::ask(HAND_CLAUSE.saturating_mul(kept_n.0).saturating_add(HAND_LITERAL.saturating_mul(kept_n.1))).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    // (a token is an id, a literal or an operator: 24 characters at the most)
    let width = (24 * (longest + 2)) as usize;
    let mut line = String::new();
    if crate::room::ask(width as u64).is_err() || line.try_reserve_exact(width).is_err() {
        return Err(ck.end(Why::NoRoom));
    }
    // a refutation: the room for the empty clause and its kept line, before
    // the first line (bead 8e2)
    if refute && !derived.room_for(1) {
        return Err(ck.end(Why::NoRoom));
    }
    if derived.proof.as_ref().is_some_and(|w| w.failed) {
        return Err(ck.end(Why::Proof));
    }
    // the second run: it writes when there is a proof file, and it lists the
    // clauses for the search
    let writing = derived.proof.is_some();
    let mut out = Out { w: derived.proof.as_mut(), keep: Some(&mut kept), paid: true, since: 0, id: from, lines: 0, terms: 0, longest: 0, kept: (0, 0), line, toks: 0, writing };
    let done = emit_all(&mut out, ck, found, &pick, refute, first_var);
    // (what was paid for is what was done: the lines, their terms, and the
    // clauses listed are the clauses counted)
    let same = (out.lines, out.terms, out.kept) == (lines, terms, kept_n);
    drop(out);
    let taken = (first_var + fresh - 1) as i32;
    if writing {
        // The lines in the file hold as far as they go, and the variables
        // they define are taken: no later line may define them again.
        derived.last_var = taken;
    }
    let last = match done {
        Ok((last, _)) => last,
        Err(e) => {
            // The stop flag, or a line that could not be written or does not
            // have the number it should. Nothing is claimed and nothing
            // handed over; a proof that may be out of step is dropped.
            if ck.over != Some(Why::Stopped) && ck.over != Some(Why::NoRoom) {
                if let Some(w) = derived.proof.as_mut() {
                    w.failed = true;
                }
            }
            return Err(e);
        }
    };
    if let Some(w) = derived.proof.as_mut() {
        // a line that only sits in the writer's buffer is not written yet
        if w.flush().is_err() {
            w.failed = true;
            return Err(ck.end(Why::Proof));
        }
        if !same {
            w.failed = true;
            return Err(ck.end(Why::Check));
        }
    } else if !same {
        return Err(ck.end(Why::Check));
    }
    res.proof_lines = Some(lines);
    res.proof_terms = Some(terms);
    derived.last_var = taken;
    if refute {
        derived.add(&[], if writing { last } else { 0 });
        res.outcome = "refuted";
        res.handed = Some(1);
        res.handed_literals = Some(0);
        res.fresh = Some(fresh as u64);
        return Ok(());
    }
    if !derived.add_all(&kept.lits, &kept.ids, &mut || ck.poll().is_ok()) {
        return Err(if ck.over.is_some() { End } else { ck.end(Why::NoRoom) });
    }
    res.outcome = "handed";
    res.handed = Some(kept_n.0);
    res.handed_literals = Some(kept_n.1);
    res.fresh = Some(fresh as u64);
    Ok(())
}

// ---------------------------------------------------------------------------
// the pass
// ---------------------------------------------------------------------------

/// The reading, steps 0 to 7: the tool's `run` without the file.
fn read(lits: &[i32], vars: i32, ck: &mut Clock, res: &mut Res, meter: Meter) -> Result<Option<Found>, End> {
    let nv = vars.max(0) as usize;
    let (prop, loaded) = load(lits, nv, ck, meter)?;
    res.clauses = Some(loaded.n_clauses);
    res.vars = Some(nv);
    let Some(mut p) = prop else {
        res.limit("reading");
        return Ok(None);
    };
    res.load_work = Some(p.load);
    res.long_clauses = Some(p.long.len());
    res.long_slots = Some(p.long_size);
    let mut open: Vec<Lit> = Vec::new();
    grow(p.clock, &mut open, loaded.longest)?;
    let mut failed: Vec<Lit> = Vec::new();
    let ex = exclusions(&mut p, res, &mut failed, &mut open, meter)?;
    res.probe_work = Some(p.work);
    res.scan_work = Some(p.scan);
    let found = match ex {
        Some((ex, extra)) => groups_and_components(&mut p, &ex, &extra, res, &mut open)?,
        None => None,
    };
    let found = match found {
        None if res.status == "none" => Some(Found { groups: Vec::new(), fixed: Vec::new(), comps: Vec::new(), root: copied(p.clock, &p.trail[..p.root])?, failed: Vec::new() }),
        f => f,
    };
    if res.status == "none" {
        res.zero_counts();
    }
    res.work = Some(p.work);
    res.visits = Some(p.visits);
    Ok(found.map(|mut f| {
        f.failed = failed;
        f
    }))
}

/// The environment variable that names a file for the reading, in the
/// tool's `--dump` form (for the check against the tool; never in a run).
const DUMP: &str = "SAT_STRUCTDOUBLE_DUMP";

/// The pass on the formula in `lits` (the stage's buffer) with `vars`
/// variables, up to the tick count `budget`. Returns the counts; what it
/// derived is in `derived`.
/// `miss`: units for a miss of the model of the cache (`structdoublemiss`;
/// 0: no model).
pub fn run(lits: &[i32], vars: i32, derived: &mut Derived, budget: u64, miss: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> Res {
    let mut res = Res::default();
    let mut ck = Clock::new(ticks, stop, short, budget);
    ck.miss = miss;
    let started = std::time::Instant::now(); // for the report alone
    let outcome = (|res: &mut Res| -> Result<(), End> {
        let found = read(lits, vars, &mut ck, res, TOOL);
        res.read_ms = Some(started.elapsed().as_millis());
        res.read_units = Some(ck.units);
        let Some(found) = found? else { return Ok(()) };
        if let Some(path) = std::env::var_os(DUMP) {
            // a file of its own: never one that is there already
            use std::io::Write as _;
            if let Ok(mut f) = std::fs::OpenOptions::new().write(true).create_new(true).open(&path) {
                let _ = f.write_all(dump_text(&found).as_bytes());
            }
        }
        if matches!(res.status, "found" | "fixed") {
            let handing = std::time::Instant::now();
            let handed = hand_over(&mut ck, derived, vars, &found, res);
            res.hand_ms = Some(handing.elapsed().as_millis());
            handed?;
        }
        Ok(())
    })(&mut res);
    ck.publish();
    if outcome.is_err() {
        let why = ck.over.unwrap_or(Why::Check);
        res.place = ck.at;
        res.at = ck.at;
        res.status = match why {
            Why::Limit => {
                res.place = "ticks";
                "limit"
            }
            Why::Stopped => "stopped",
            Why::NoRoom => "no-room",
            Why::Size => "size",
            Why::Check => "check",
            Why::Proof => "proof",
        };
        res.outcome = "nothing";
    } else if res.outcome.is_empty() {
        res.outcome = "nothing";
    }
    res.units = ck.units;
    res.ticks = ck.units / UNITS_PER_TICK;
    res.misses = (ck.miss > 0).then(|| ck.misses << CACHE_SAMPLE);
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The stage's buffer: the clauses one after the other, each ended by a
    /// 0; and the highest variable.
    fn buffer(clauses: &[Vec<i32>]) -> (Vec<i32>, i32) {
        let vars = clauses.iter().flatten().map(|l| l.abs()).max().unwrap_or(0);
        let mut lits = Vec::new();
        for c in clauses {
            lits.extend_from_slice(c);
            lits.push(0);
        }
        (lits, vars)
    }

    /// As the stage hands it over: nothing derived, the formula's highest
    /// variable the last one in use.
    fn nothing_derived(proof: Option<Writer>, vars: i32) -> Derived {
        Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: vars }
    }

    /// The reading alone, with no limit of the solver's: its counts, what it
    /// found and the units the clock was paid.
    fn analyse_with(clauses: &[Vec<i32>], vars: i32, meter: Meter) -> (Res, Option<Found>, u64) {
        let (lits, _) = buffer(clauses);
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        let mut res = Res::default();
        let found = read(&lits, vars, &mut ck, &mut res, meter).ok().flatten();
        let units = ck.units;
        (res, found, units)
    }

    fn analyse(clauses: &[Vec<i32>], vars: i32) -> (Res, Option<Found>) {
        let (res, found, _) = analyse_with(clauses, vars, TOOL);
        (res, found)
    }

    /// The pass as the stage runs it, the solver's clock at 0 and its limit
    /// at `budget` ticks.
    fn pass(clauses: &[Vec<i32>], vars: i32, budget: u64, proof: Option<Writer>) -> (Res, Derived, u64) {
        pass_with(clauses, vars, budget, 0, proof)
    }

    /// The same, `miss` units for a miss of the model of the cache.
    fn pass_with(clauses: &[Vec<i32>], vars: i32, budget: u64, miss: u64, proof: Option<Writer>) -> (Res, Derived, u64) {
        let (lits, _) = buffer(clauses);
        let mut derived = nothing_derived(proof, vars);
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 0u64;
        let res = run(&lits, vars, &mut derived, budget, miss, &mut ticks, &stop, &short);
        (res, derived, ticks)
    }

    /// The tool's weighing toy: k balls, a pair variable (l, r) for every l
    /// and r ("l on the left pan opposite r"; the one of (b, b) is false), at
    /// most one pair a ball (written pairwise), two readers a ball ("b on the
    /// left", "b on the right", each a clause of the ball's pairs and a "not
    /// both" with each pair of the other pan), and "one of the two readers"
    /// for the first `forced` balls. Returns the variables, the clauses and
    /// the ports (left, right, left, right, ...).
    fn weighing_toy(k: usize, forced: usize) -> (i32, Vec<Vec<i32>>, Vec<Vec<i32>>) {
        let pv = |l: usize, r: usize| (l * k + r + 1) as i32;
        let mut cls: Vec<Vec<i32>> = Vec::new();
        for b in 0..k {
            cls.push(vec![-pv(b, b)]);
        }
        for b in 0..k {
            let mut cross: Vec<i32> = Vec::new();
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
        let base = (k * k) as i32;
        let mut ports: Vec<Vec<i32>> = Vec::new();
        for b in 0..k {
            let left: Vec<i32> = (0..k).filter(|&o| o != b).map(|o| pv(b, o)).collect();
            let right: Vec<i32> = (0..k).filter(|&o| o != b).map(|o| pv(o, b)).collect();
            let (tl, tr) = (base + 2 * b as i32 + 1, base + 2 * b as i32 + 2);
            let mut c: Vec<i32> = vec![-tl];
            c.extend(&left);
            c.extend(&right);
            cls.push(c);
            let mut c: Vec<i32> = vec![-tr];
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
        ((k * k + 2 * k) as i32, cls, ports)
    }

    /// r rows and c columns of variables: every row has at most one true
    /// variable (its "not both" clauses), and a clause "one of the row" when
    /// `exact`; every column has at most one.
    fn grid(r: usize, c: usize, exact: bool) -> (i32, Vec<Vec<i32>>) {
        let v = |i: usize, j: usize| (i * c + j + 1) as i32;
        let mut cls: Vec<Vec<i32>> = Vec::new();
        for i in 0..r {
            if exact {
                cls.push((0..c).map(|j| v(i, j)).collect());
            }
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
        ((r * c) as i32, cls)
    }

    /// A fixed pseudo-random sequence (xorshift), as the tool's tests.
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

    /// A copy with the variables renumbered, the signs of about half of them
    /// exchanged, and the literals of every clause and the clauses in another
    /// order. Returns the copy and, by new variable, the old literal it
    /// stands for.
    fn renamed(nv: i32, cls: &[Vec<i32>], seed: u64) -> (Vec<Vec<i32>>, Vec<i32>) {
        let nv = nv as usize;
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut perm: Vec<usize> = (1..=nv).collect();
        r.shuffle(&mut perm);
        let sign: Vec<i32> = (0..=nv).map(|_| if r.next() & 1 == 0 { 1 } else { -1 }).collect();
        let mut out: Vec<Vec<i32>> = cls
            .iter()
            .map(|c| {
                let mut d: Vec<i32> = c
                    .iter()
                    .map(|&l| {
                        let v = l.unsigned_abs() as usize;
                        perm[v - 1] as i32 * sign[v] * l.signum()
                    })
                    .collect();
                r.shuffle(&mut d);
                d
            })
            .collect();
        r.shuffle(&mut out);
        let mut back = vec![0i32; nv + 1];
        for v in 1..=nv {
            back[perm[v - 1]] = v as i32 * sign[v];
        }
        (out, back)
    }

    /// The components as sets of parts in the original's literals (the two
    /// sides unordered), each part with its fixed flag; and the root literals.
    type Canon = (Vec<Vec<Vec<(bool, Vec<i32>)>>>, Vec<i32>);

    fn canon(found: &Found, back: &[i32]) -> Canon {
        let map = |l: Lit| {
            let x = dimacs(l);
            back[x.unsigned_abs() as usize] * x.signum()
        };
        let mut comps = Vec::new();
        for c in &found.comps {
            let side = |gs: &Vec<u32>| {
                let mut v: Vec<(bool, Vec<i32>)> = gs
                    .iter()
                    .map(|&g| {
                        let mut x: Vec<i32> = found.groups[g as usize].iter().map(|&l| map(l)).collect();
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
        let mut root: Vec<i32> = found.root.iter().map(|&l| map(l)).collect();
        root.sort();
        (comps, root)
    }

    /// The formulas of the copy tests: the weighing toy, the grid, and the
    /// toy with a random part beside it (clauses of two and three literals).
    fn copy_cases() -> Vec<(i32, Vec<Vec<i32>>)> {
        let mut cases = Vec::new();
        let (nv, cls, _) = weighing_toy(5, 2);
        cases.push((nv, cls.clone()));
        cases.push(grid(4, 6, true));
        cases.push(grid(7, 6, true));
        let mut rng = Rng(77);
        let extra = 30usize;
        let mut mixed = cls;
        for _ in 0..60 {
            let k = 2 + rng.below(2);
            let lits: Vec<i32> = (0..k)
                .map(|_| {
                    let x = (nv as usize + 1 + rng.below(extra)) as i32;
                    if rng.next() & 1 == 0 { x } else { -x }
                })
                .collect();
            mixed.push(lits);
        }
        cases.push((nv + extra as i32, mixed));
        cases
    }

    // -- the reading: the tool's own tests ---------------------------------

    /// Bead SAT-playground-d96.123.11: the pass's work does not depend on
    /// the run. With the standard library's hasher every map of a run draws
    /// another seed, so runs in one process visit the maps in other orders.
    #[test]
    fn the_same_formula_costs_the_same_in_every_run() {
        let mut cases = copy_cases();
        for seed in 1..=4u64 {
            let (nv, cls, _) = weighing_toy(6, 3);
            cases.push((nv, renamed(nv, &cls, seed).0));
        }
        cases.push(grid(9, 9, true));
        // a random constraint problem as the competition's rbsat formulas: 30
        // variables of 20 values, each "one value at least" and "two values at
        // most... not both", and 150 constraints of 120 forbidden pairs. With
        // the standard library's hasher, runs in one process differ here by a
        // few units (and four runs of the solver on such a file by up to 15)
        let (n, d) = (30usize, 20usize);
        let v = |i: usize, a: usize| (i * d + a + 1) as i32;
        let mut rb: Vec<Vec<i32>> = Vec::new();
        for i in 0..n {
            rb.push((0..d).map(|a| v(i, a)).collect());
            for a in 0..d {
                for b in a + 1..d {
                    rb.push(vec![-v(i, a), -v(i, b)]);
                }
            }
        }
        let mut rng = Rng(5u64.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        for _ in 0..150 {
            let (i, j) = (rng.below(n), rng.below(n));
            if i == j {
                continue;
            }
            for _ in 0..120 {
                rb.push(vec![-v(i, rng.below(d)), -v(j, rng.below(d))]);
            }
        }
        cases.push(((n * d) as i32, rb));
        for miss in [0u64, 8] {
            for (k, (nv, cls)) in cases.iter().enumerate() {
                let (first, d0, t0) = pass_with(cls, *nv, 1 << 40, miss, None);
                for _ in 0..4 {
                    let (again, d, t) = pass_with(cls, *nv, 1 << 40, miss, None);
                    assert_eq!((again.units, again.read_units, again.misses, t), (first.units, first.read_units, first.misses, t0), "case {} miss {}", k, miss);
                    assert_eq!(handed(&d), handed(&d0), "case {} miss {}", k, miss);
                }
            }
        }
    }

    /// Formulas whose tables span many lines of the model of the cache: the
    /// sweep's grid numbered from 1,000,000 up, and that grid with its
    /// variables scattered over 2,000,000 numbers.
    fn scattered_cases() -> Vec<(&'static str, i32, Vec<Vec<i32>>)> {
        let mut cases = Vec::new();
        let (nv, g) = grid(6, 8, true);
        let far: Vec<Vec<i32>> = g.iter().map(|c| c.iter().map(|&l| l.signum() * (l.abs() + 1_000_000)).collect()).collect();
        cases.push(("far", nv + 1_000_000, far));
        let spread = |x: i32| (x as i64 * 40_009 % 2_000_003) as i32 + 1;
        let scattered: Vec<Vec<i32>> = g.iter().map(|c| c.iter().map(|&l| l.signum() * spread(l.abs())).collect()).collect();
        cases.push(("scattered", 2_000_004, scattered));
        let (wv, w, _) = weighing_toy(8, 0);
        let wide: Vec<Vec<i32>> = w.iter().map(|c| c.iter().map(|&l| l.signum() * spread(l.abs())).collect()).collect();
        cases.push(("weighing scattered", 2_000_004 + wv, wide));
        cases
    }

    #[test]
    fn the_model_of_the_cache_charges_the_clock_alone() {
        // the same result with the model as without it, the tool's work the
        // same, and the clock higher by the misses' units exactly
        let mut cases = scattered_cases();
        cases.extend(sweep_cases());
        let mut seen_misses = 0;
        for (what, nv, cls) in cases {
            let (r0, d0, t0) = pass_with(&cls, nv, u64::MAX, 0, None);
            assert_eq!(r0.misses, None, "{}", what);
            assert!(!r0.line().contains(" misses="), "{}", what);
            let (r8, d8, t8) = pass_with(&cls, nv, u64::MAX, 8, None);
            let m = r8.misses.unwrap();
            assert!(r8.line().contains(&format!(" misses={} ", m)), "{}: {}", what, r8.line());
            assert_eq!((r8.status, r8.outcome, r8.handed, r8.work, r8.budget), (r0.status, r0.outcome, r0.handed, r0.work, r0.budget), "{}", what);
            assert_eq!(handed(&d8), handed(&d0), "{}", what);
            assert_eq!(r8.units, r0.units + 8 * m, "{}", what);
            assert_eq!((t0, t8), (r0.ticks, r8.ticks), "{}", what);
            // a charge of 16 units a miss counts the same misses
            let (r16, _, _) = pass_with(&cls, nv, u64::MAX, 16, None);
            assert_eq!((r16.misses, r16.units), (Some(m), r0.units + 16 * m), "{}", what);
            if m > 0 {
                seen_misses += 1;
            }
        }
        assert!(seen_misses >= 3, "only {} cases with misses", seen_misses);
    }

    #[test]
    fn the_model_of_the_cache_makes_the_limit_cut_sooner() {
        // where the misses are many, the limit that the whole pass fits in
        // without the model cuts it with the model: the work counted is
        // the time it takes
        let mut cut = 0;
        for (what, nv, cls) in scattered_cases() {
            let (r0, _, _) = pass_with(&cls, nv, u64::MAX, 0, None);
            let (r8, _, _) = pass_with(&cls, nv, u64::MAX, 8, None);
            assert!(r8.misses.unwrap() > 0, "{}: no miss", what);
            if r8.ticks > r0.ticks + 1 {
                let (r, d, t) = pass_with(&cls, nv, r0.ticks + 1, 8, None);
                assert_eq!((r.status, r.place, r.outcome), ("limit", "ticks", "nothing"), "{}: {}", what, r.line());
                assert!(d.clauses.is_empty() && !d.refuted && d.last_var == nv, "{}", what);
                assert!(t <= r0.ticks + 1, "{}", what);
                cut += 1;
            }
        }
        assert!(cut >= 2, "the model made the pass longer on {} cases only", cut);
    }

    #[test]
    fn the_kept_sets_count_what_the_whole_model_counts() {
        // every 32nd set of the model against every set (a model of the
        // same size without the sampling), on a long run of scattered
        // accesses: the estimate is within a tenth
        let mut kept = Cache::new();
        let mut whole: Vec<u64> = vec![u64::MAX; 1 << CACHE_BITS];
        let mut whole_misses = 0u64;
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        let mut kept_misses = 0u64;
        for i in 0..2_000_000u64 {
            // a mix of a local walk and far jumps over five tables
            let table = 1 + (i % 5);
            let index = if i % 3 == 0 { rng.below(4_000_000) as u64 } else { (i * 7) % 500_000 };
            let shift = if table == 3 { 6 } else { 4 };
            kept.touch(table, index, shift);
            kept_misses += std::mem::take(&mut kept.pending);
            let line = index >> shift;
            let set = (line.wrapping_add(table.wrapping_mul(0x5bd1_e995)) & ((1 << CACHE_BITS) - 1)) as usize;
            let tag = (table << 40) | line;
            if whole[set] != tag {
                whole[set] = tag;
                whole_misses += 1;
            }
        }
        let estimate = kept_misses << CACHE_SAMPLE;
        assert!(whole_misses > 100_000, "{}", whole_misses);
        let err = (estimate as f64 - whole_misses as f64).abs() / whole_misses as f64;
        assert!(err < 0.1, "kept sets {} against {} for the whole model", estimate, whole_misses);
    }

    #[test]
    fn the_ports_of_a_weighing_toy() {
        for k in [4usize, 5, 7] {
            let (nv, cls, ports) = weighing_toy(k, k);
            let (res, found) = analyse(&cls, nv);
            let found = found.expect("a structure");
            assert_eq!(res.status, "found", "k={}", k);
            assert_eq!(found.comps.len(), 1, "k={}", k);
            let c = &found.comps[0];
            assert_eq!((c.a.len(), c.b.len(), c.e), (k, k, k * (k - 1)), "k={}", k);
            let sorted = |p: &Vec<i32>| {
                let mut p = p.clone();
                p.sort();
                p
            };
            let mut got: Vec<Vec<i32>> = c.a.iter().chain(&c.b).map(|&g| sorted(&found.groups[g as usize].iter().map(|&x| dimacs(x)).collect())).collect();
            let mut want: Vec<Vec<i32>> = ports.iter().map(sorted).collect();
            got.sort();
            want.sort();
            assert_eq!(got, want, "k={}", k);
            // the sides are the left ports and the right ports
            let side_of = |g: u32| ports.iter().position(|p| sorted(p) == sorted(&found.groups[g as usize].iter().map(|&x| dimacs(x)).collect())).unwrap() % 2;
            let sa: Vec<usize> = c.a.iter().map(|&g| side_of(g)).collect();
            let sb: Vec<usize> = c.b.iter().map(|&g| side_of(g)).collect();
            assert!(sa.iter().all(|&s| s == sa[0]) && sb.iter().all(|&s| s == sb[0]) && sa[0] != sb[0]);
            assert_eq!(c.fixed_a + c.fixed_b, 0);
            assert!(c.wide && !c.contradiction);
        }
    }

    #[test]
    fn a_grid_of_rows_and_columns() {
        // rows: exactly one (clause and pairs); columns: at most one (pairs
        // only). 4 rows and 6 columns: the rows' indicators are fixed, the
        // columns' are free.
        let (nv, cls) = grid(4, 6, true);
        let (res, found) = analyse(&cls, nv);
        let found = found.unwrap();
        assert_eq!(res.status, "found");
        assert_eq!(found.comps.len(), 1);
        let comp = &found.comps[0];
        assert_eq!((comp.a.len(), comp.b.len(), comp.e), (6, 4, 24));
        assert_eq!((comp.fixed_a, comp.fixed_b), (0, 4));
        assert!(comp.wide && !comp.contradiction);
    }

    #[test]
    fn units_and_root_conflicts() {
        assert_eq!(analyse(&[vec![1], vec![-1, 2], vec![-2]], 2).0.status, "root-conflict");
        assert_eq!(analyse(&[vec![1, 2, 3], vec![-1, -2]], 3).0.status, "none");
        // no clause long enough to read: none, with the root literals
        let (res, found) = analyse(&[vec![1], vec![-1, 2], vec![3, 4], vec![-3, -4]], 4);
        assert_eq!(res.status, "none");
        let found = found.expect("an early none gives a Found");
        assert!(found.comps.is_empty());
        let mut root: Vec<i32> = found.root.iter().map(|&l| dimacs(l)).collect();
        root.sort_unstable();
        assert_eq!(root, vec![1, 2]);
    }

    #[test]
    fn a_renamed_copy_reads_the_same() {
        for (case, (nv, cls)) in copy_cases().into_iter().enumerate() {
            let (r0, f0, u0) = analyse_with(&cls, nv, TOOL);
            let ident: Vec<i32> = (0..=nv).collect();
            let c0 = f0.as_ref().map(|f| canon(f, &ident));
            let (p0, d0, _) = pass(&cls, nv, u64::MAX, None);
            for seed in 1..=4u64 {
                let (copy, back) = renamed(nv, &cls, seed);
                let (r1, f1, u1) = analyse_with(&copy, nv, TOOL);
                let c1 = f1.as_ref().map(|f| canon(f, &back));
                assert_eq!(r0.status, r1.status, "case {} seed {}", case, seed);
                assert_eq!(c0, c1, "case {} seed {}", case, seed);
                assert_eq!(r0.work, r1.work, "case {} seed {}: the tool's work differs", case, seed);
                // (the clock pays for the work done, and a scan that ends at
                // the first pair of literals that do not exclude each other
                // ends sooner or later with the order of the literals: the
                // units may differ a little, the reading may not)
                let _ = (u0, u1);
                assert_eq!(r0.left_out, r1.left_out, "case {} seed {}", case, seed);
                // and the pass hands as many clauses, of as many literals,
                // over as many fresh variables, for as many units
                let (p1, d1, _) = pass(&copy, nv, u64::MAX, None);
                assert_eq!((p0.outcome, p0.handed, p0.handed_literals, p0.fresh, p0.proof_lines, p0.proof_terms), (p1.outcome, p1.handed, p1.handed_literals, p1.fresh, p1.proof_lines, p1.proof_terms), "case {} seed {}", case, seed);
                assert_eq!((d0.clauses.len(), d0.refuted, d0.last_var), (d1.clauses.len(), d1.refuted, d1.last_var), "case {} seed {}", case, seed);
            }
        }
    }

    #[test]
    fn the_tool_s_budget_stops_the_reading() {
        let (nv, cls, _) = weighing_toy(7, 7);
        let unlimited = Meter { base: 0, per_slot: 0, max: 0 };
        let (r, f, _) = analyse_with(&cls, nv, unlimited);
        assert_eq!(r.status, "found");
        assert!(f.is_some());
        let w = r.work.unwrap();
        // the same reading under a limit of its work, and a limit below it
        let (r2, _, _) = analyse_with(&cls, nv, Meter { base: w, ..unlimited });
        assert_eq!((r2.status, r2.work), ("found", Some(w)));
        let (r3, f3, _) = analyse_with(&cls, nv, Meter { base: w / 2, ..unlimited });
        assert_eq!(r3.status, "limit");
        assert!(f3.is_none());
        // the limit grows by per_slot units a literal of the clauses read, up
        // to max
        let slots = r.read_slots.unwrap();
        let (r4, _, _) = analyse_with(&cls, nv, Meter { base: w / 2, per_slot: 3, max: 0 });
        assert_eq!(r4.budget, Some(w / 2 + 3 * slots));
        assert_eq!(r4.status, if w / 2 + 3 * slots >= w { "found" } else { "limit" });
        let (r5, _, _) = analyse_with(&cls, nv, Meter { base: 1, per_slot: 1_000_000, max: w / 2 });
        assert_eq!((r5.budget, r5.status), (Some(w / 2), "limit"));
        // and with the tool's own numbers the toy is read whole
        let (r6, _, _) = analyse_with(&cls, nv, TOOL);
        assert_eq!((r6.status, r6.work), ("found", Some(w)));
    }

    // -- what the pass hands over ------------------------------------------

    /// The literals of the clauses handed over, as a formula.
    fn handed(d: &Derived) -> Vec<Vec<i32>> {
        d.clauses.clone()
    }

    /// Unit propagation over `clauses` with the units `units`: false on a
    /// conflict (the module's own propagation, as the reading loads a file).
    fn propagates(clauses: &[Vec<i32>], units: &[i32]) -> bool {
        let mut all: Vec<Vec<i32>> = clauses.to_vec();
        all.extend(units.iter().map(|&u| vec![u]));
        let (lits, vars) = buffer(&all);
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        let (p, _) = load(&lits, vars as usize, &mut ck, TOOL).ok().unwrap();
        p.unwrap().ok
    }

    #[test]
    fn the_definitions_and_the_totalizer_count_exactly() {
        // A component made by hand: r rows and c columns of input literals,
        // the rows one side and the columns the other. Over every value of
        // the inputs, the clauses the pass hands over propagate to a conflict
        // exactly when the number of rows with a true literal and the number
        // of columns with one differ.
        for (r, c) in [(3usize, 3usize), (3, 4), (3, 5), (4, 4)] {
            let v = |i: usize, j: usize| (i * c + j + 1) as i32;
            let mut groups: Vec<Vec<Lit>> = Vec::new();
            for i in 0..r {
                groups.push((0..c).map(|j| code(v(i, j))).collect());
            }
            for j in 0..c {
                groups.push((0..r).map(|i| code(v(i, j))).collect());
            }
            let rows: Vec<u32> = (0..r as u32).collect();
            let cols: Vec<u32> = (r as u32..(r + c) as u32).collect();
            // the side with more parts is A
            let (a, b) = if c >= r { (cols, rows) } else { (rows, cols) };
            let e = r * c;
            let wide = 2 * e >= 3 * (r + c);
            assert!(wide, "{}x{}", r, c);
            let found = Found { groups, fixed: vec![false; r + c], comps: vec![Comp { a, b, e, fixed_a: 0, fixed_b: 0, contradiction: false, wide }], root: Vec::new(), failed: Vec::new() };
            let nv = (r * c) as i32;
            let mut derived = nothing_derived(None, nv);
            let stop = AtomicBool::new(false);
            let short = || false;
            let mut ticks = 0u64;
            let mut ck = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            let mut res = Res::default();
            hand_over(&mut ck, &mut derived, nv, &found, &mut res).ok().unwrap();
            assert_eq!(res.outcome, "handed");
            let cls = handed(&derived);
            // every fresh variable is above the formula's
            assert!(cls.iter().flatten().all(|&l| l.abs() <= derived.last_var));
            assert_eq!(derived.last_var as u64, nv as u64 + res.fresh.unwrap());
            let mut tried = 0;
            for mask in 0u64..1 << (r * c) {
                let units: Vec<i32> = (0..r * c).map(|k| if mask >> k & 1 == 1 { k as i32 + 1 } else { -(k as i32 + 1) }).collect();
                let row_true = (0..r).filter(|&i| (0..c).any(|j| mask >> (i * c + j) & 1 == 1)).count();
                let col_true = (0..c).filter(|&j| (0..r).any(|i| mask >> (i * c + j) & 1 == 1)).count();
                assert_eq!(propagates(&cls, &units), row_true == col_true, "{}x{} mask {:b}", r, c, mask);
                tried += 1;
            }
            assert_eq!(tried, 1 << (r * c));
        }
    }

    #[test]
    fn the_clauses_handed_over_keep_every_model() {
        // the grid of 2 rows that need one variable each and 6 columns of at
        // most one: 30 models. Each is extended by propagation over the
        // clauses handed over, with no conflict; and the formula with the
        // clauses keeps its models and has no new one (it holds the formula).
        let (nv, cls) = grid(2, 6, true);
        let (res, d, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!((res.status, res.outcome), ("found", "handed"), "{}", res.line());
        let extra = handed(&d);
        let mut models = 0;
        for mask in 0u64..1 << nv {
            let units: Vec<i32> = (1..=nv).map(|x| if mask >> (x - 1) & 1 == 1 { x } else { -x }).collect();
            let model = cls.iter().all(|c| c.iter().any(|&l| units.contains(&l)));
            if model {
                models += 1;
                assert!(propagates(&extra, &units), "the model {:b} is refused", mask);
            }
        }
        assert_eq!(models, 30);
        // the weighing toy with no forced reader: a model with pairs (0, 1)
        // and (2, 3), balls 0 and 2 on the left, 1 and 3 on the right
        let (nv, cls, _) = weighing_toy(4, 0);
        let (res, d, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!((res.status, res.outcome), ("found", "handed"), "{}", res.line());
        let pv = |l: i32, r: i32| l * 4 + r + 1;
        let on = [pv(0, 1), pv(2, 3), 17, 20, 21, 24];
        let units: Vec<i32> = (1..=nv).map(|x| if on.contains(&x) { x } else { -x }).collect();
        assert!(cls.iter().all(|c| c.iter().any(|&l| units.contains(&l))), "the toy's model");
        assert!(propagates(&handed(&d), &units), "the clauses handed over refuse a model of the toy");
    }

    #[test]
    fn seven_pigeons_in_six_holes_are_refuted_by_the_identity() {
        // 7 rows that need one variable each, 6 columns of at most one: the 7
        // row indicators are fixed true, and the identity wants 7 = at most 6
        let (nv, cls) = grid(7, 6, true);
        let (res, found) = analyse(&cls, nv);
        let found = found.unwrap();
        // (the columns' indicators are free: "found", with a contradiction)
        assert_eq!(res.status, "found", "{}", res.line());
        assert_eq!(res.wide_contradictions, Some(1));
        assert!(found.comps[0].contradiction);
        let (res, d, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!(res.outcome, "refuted", "{}", res.line());
        assert!(d.refuted && d.clauses == vec![Vec::<i32>::new()]);
        // a renamed copy too
        for seed in 1..=3 {
            let (copy, _) = renamed(nv, &cls, seed);
            let (r1, d1, _) = pass(&copy, nv, u64::MAX, None);
            assert_eq!(r1.outcome, "refuted", "seed {}: {}", seed, r1.line());
            assert!(d1.refuted);
        }
    }

    #[test]
    fn fresh_variables_come_after_every_variable_in_use() {
        // another pass of the stage took variables up to 500
        let (nv, cls) = grid(4, 6, true);
        let (lits, _) = buffer(&cls);
        let mut derived = nothing_derived(None, nv);
        derived.last_var = 500;
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 0u64;
        let res = run(&lits, nv, &mut derived, u64::MAX, 0, &mut ticks, &stop, &short);
        assert_eq!(res.outcome, "handed", "{}", res.line());
        let fresh: Vec<i32> = derived.clauses.iter().flatten().map(|l| l.abs()).filter(|&x| x > nv).collect();
        assert!(fresh.iter().all(|&x| x > 500), "a fresh variable at or below 500");
        assert_eq!(derived.last_var as u64, 500 + res.fresh.unwrap());
        assert_eq!(*fresh.iter().max().unwrap(), derived.last_var);
    }

    // -- the limit, the stop flag and memory --------------------------------

    /// Toys for the sweeps: the grid (handed), seven pigeons (refuted), the
    /// weighing toy (handed), and four that test the clock: a clause of
    /// 100,000 literals and a unit, 100,000 copies of one clause of two
    /// literals beside the grid, the grid with its variables numbered from
    /// 1,000,001, and the grid beside a clause of 20,001 literals (past the
    /// longest clause the tool reads).
    fn sweep_cases() -> Vec<(&'static str, i32, Vec<Vec<i32>>)> {
        let mut cases = Vec::new();
        let (nv, g) = grid(4, 6, true);
        cases.push(("grid", nv, g.clone()));
        let (pv, pigeons) = grid(7, 6, true);
        cases.push(("pigeons", pv, pigeons));
        let (wv, w, _) = weighing_toy(5, 0);
        cases.push(("weighing", wv, w));
        cases.push(("one long clause", 100_000, vec![(1..=100_000).collect(), vec![-7]]));
        let mut copies = g.clone();
        copies.extend(std::iter::repeat_n(vec![-1, -2], 100_000));
        cases.push(("copies", nv, copies));
        let far: Vec<Vec<i32>> = g.iter().map(|c| c.iter().map(|&l| l.signum() * (l.abs() + 1_000_000)).collect()).collect();
        cases.push(("far", nv + 1_000_000, far));
        let mut long = g.clone();
        long.push((100..20_101).collect());
        cases.push(("too long", 20_100, long));
        cases
    }

    #[test]
    fn the_solver_s_limit_cuts_the_pass_anywhere() {
        sweep_the_limit(0);
    }

    #[test]
    fn the_solver_s_limit_cuts_the_pass_anywhere_with_the_model_of_the_cache() {
        sweep_the_limit(8);
    }

    fn sweep_the_limit(miss: u64) {
        let pass = |cls: &[Vec<i32>], nv: i32, budget: u64, proof: Option<Writer>| pass_with(cls, nv, budget, miss, proof);
        for (what, nv, cls) in sweep_cases() {
            let (whole, wd, wt) = pass(&cls, nv, u64::MAX, None);
            assert_eq!(wt, whole.ticks, "{}", what);
            let full = whole.ticks;
            // every limit up to 600 values, then a sample to past the whole
            let mut limits: Vec<u64> = (0..=full.min(600)).collect();
            let mut k = 601u64;
            while k <= full + 2 {
                limits.push(k);
                k += (full / 300).max(1);
            }
            limits.extend([full.saturating_sub(1), full, full + 1, full + 2]);
            for budget in limits {
                let (res, d, ticks) = pass(&cls, nv, budget, None);
                assert!(ticks <= budget.max(0), "{}: limit {} but the clock at {}", what, budget, ticks);
                if res.status == "limit" && res.place == "ticks" {
                    // a cut: nothing handed, no variable taken
                    assert!(budget <= full, "{}: cut at {} with the whole at {}", what, budget, full);
                    assert!(d.clauses.is_empty() && !d.refuted && d.last_var == nv, "{}: a cut at {} handed something", what, budget);
                    assert_eq!(res.outcome, "nothing");
                } else {
                    // the whole pass (the limit at its last tick may cut it
                    // or not: a tick is eight units)
                    assert!(budget >= full, "{}: whole at {} below {}", what, budget, full);
                    assert_eq!((res.status, res.outcome, res.handed, res.units), (whole.status, whole.outcome, whole.handed, whole.units), "{}: limit {}", what, budget);
                    assert_eq!((d.clauses.len(), d.refuted, d.last_var), (wd.clauses.len(), wd.refuted, wd.last_var), "{}: limit {}", what, budget);
                }
            }
            // a limit above the whole never cuts it
            let (res, _, _) = pass(&cls, nv, full + 1, None);
            assert_eq!(res.status, whole.status, "{}", what);
        }
    }

    #[test]
    fn the_limit_is_counted_from_where_the_clock_stands() {
        let (nv, cls) = grid(4, 6, true);
        let (whole, _, _) = pass(&cls, nv, u64::MAX, None);
        let (lits, _) = buffer(&cls);
        let stop = AtomicBool::new(false);
        let short = || false;
        for (budget, cut) in [(5_000 + whole.ticks + 1, false), (5_000 + whole.ticks / 2, true), (5_000, true), (10, true)] {
            let mut derived = nothing_derived(None, nv);
            let mut ticks = 5_000u64;
            let res = run(&lits, nv, &mut derived, budget, 0, &mut ticks, &stop, &short);
            assert_eq!(res.status == "limit", cut, "a clock at 5,000 and a stop at {}: {}", budget, res.line());
            assert_eq!(ticks, 5_000 + res.ticks);
            assert!(ticks <= budget.max(5_000));
        }
    }

    #[test]
    fn a_stop_request_or_a_refusal_of_memory_ends_it_at_once() {
        for (what, nv, cls) in sweep_cases() {
            let (lits, _) = buffer(&cls);
            for (memory, want) in [(false, "stopped"), (true, "no-room")] {
                let mut derived = nothing_derived(None, nv);
                let stop = AtomicBool::new(true);
                let mut ticks = 0u64;
                let short = move || memory;
                let res = run(&lits, nv, &mut derived, u64::MAX, 0, &mut ticks, &stop, &short);
                assert_eq!((res.status, res.outcome), (want, "nothing"), "{}", what);
                assert!(!derived.refuted && derived.clauses.is_empty() && derived.last_var == nv);
                assert!(res.units <= 2 * STEP, "{}: ended {} units after the flag went up", what, res.units);
            }
        }
        // the flag goes up at the n-th look at it: the pass ends soon after,
        // with nothing handed, wherever that is
        let (nv, cls, _) = weighing_toy(12, 0);
        let (lits, _) = buffer(&cls);
        let looks = {
            let mut derived = nothing_derived(None, nv);
            let stop = AtomicBool::new(false);
            let short = || false;
            let mut ticks = 0u64;
            let mut res = Res::default();
            let mut ck = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            let found = read(&lits, nv, &mut ck, &mut res, TOOL).ok().flatten().unwrap();
            hand_over(&mut ck, &mut derived, nv, &found, &mut res).ok().unwrap();
            assert_eq!(res.outcome, "handed");
            ck.polls
        };
        assert!(looks > 10, "the flag was looked at {} times only", looks);
        let mut ended = 0;
        for n in 1..=looks {
            let mut derived = nothing_derived(None, nv);
            let stop = AtomicBool::new(false);
            let short = || false;
            let mut ticks = 0u64;
            let mut res = Res::default();
            let mut ck = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            ck.trip_at = n;
            let outcome = (|| -> Result<(), End> {
                let found = read(&lits, nv, &mut ck, &mut res, TOOL)?.unwrap();
                hand_over(&mut ck, &mut derived, nv, &found, &mut res)
            })();
            if outcome.is_err() {
                ended += 1;
                assert_eq!(ck.over, Some(Why::Stopped), "look {}", n);
                assert!(derived.clauses.is_empty() && !derived.refuted, "look {}: handed after a stop", n);
            }
        }
        assert_eq!(ended, looks, "a look at the flag that did not end the pass");
    }

    // -- the proof ------------------------------------------------------------

    fn scratch_file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("sat13-structdouble-{}-{}.pbp", std::process::id(), name))
    }

    #[test]
    fn the_proof_costs_the_same_with_a_file_and_without() {
        for (what, nv, cls) in sweep_cases().into_iter().take(3) {
            let path = scratch_file(what);
            let w = Writer::create(path.to_str().unwrap(), cls.len() as u64).unwrap();
            let (with, mut d, _) = pass(&cls, nv, u64::MAX, Some(w));
            drop(d.proof.take());
            let text = std::fs::read_to_string(&path).unwrap();
            let _ = std::fs::remove_file(&path);
            let (without, d0, _) = pass(&cls, nv, u64::MAX, None);
            assert_eq!((with.outcome, with.units, with.proof_lines, with.proof_terms), (without.outcome, without.units, without.proof_lines, without.proof_terms), "{}", what);
            assert_eq!(d.clauses, d0.clauses, "{}: the clauses handed over", what);
            // every line is in the file: the heading and the pass's lines
            assert_eq!(text.lines().count() as u64, 1 + with.proof_lines.unwrap(), "{}", what);
            if with.outcome == "refuted" {
                assert_eq!(text.lines().last(), Some("rup >= 1 ;"), "{}", what);
            }
        }
    }

    #[test]
    fn where_nothing_is_found_nothing_is_written() {
        // no two splits: no line, no variable, no clause
        let mut rng = Rng(99);
        let mut random: Vec<Vec<i32>> = Vec::new();
        for _ in 0..200 {
            let c: Vec<i32> = (0..7).map(|_| (1 + rng.below(40)) as i32 * if rng.next() & 1 == 0 { 1 } else { -1 }).collect();
            random.push(c);
        }
        for (nv, cls) in [(40, random), grid(4, 6, false), (3, vec![vec![1, 2, 3], vec![-1, -2]])] {
            let path = scratch_file("nothing");
            let w = Writer::create(path.to_str().unwrap(), cls.len() as u64).unwrap();
            let (res, mut d, _) = pass(&cls, nv, u64::MAX, Some(w));
            drop(d.proof.take());
            assert_eq!(res.outcome, "nothing", "{}", res.line());
            assert!(d.clauses.is_empty() && d.last_var == nv);
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "{}", res.line());
            let _ = std::fs::remove_file(&path);
        }
    }

    #[test]
    fn a_proof_line_that_cannot_be_written_means_nothing_handed() {
        // a file that takes no byte: the lines sit in the writer's buffer
        // until the pass sends them, and that fails
        for (what, nv, cls) in sweep_cases().into_iter().take(3) {
            let w = Writer::create("/dev/full", cls.len() as u64).expect("/dev/full opens");
            let (res, d, _) = pass(&cls, nv, u64::MAX, Some(w));
            assert_eq!((res.status, res.outcome), ("proof", "nothing"), "{}: {}", what, res.line());
            assert!(!d.refuted && d.clauses.is_empty(), "{}: handed without its proof", what);
            assert!(d.proof.as_ref().unwrap().failed, "{}: and the stage is told", what);
            // a writer that failed before the pass: nothing is tried
            let mut w = Writer::create("/dev/full", cls.len() as u64).unwrap();
            w.failed = true;
            let (res, d, _) = pass(&cls, nv, u64::MAX, Some(w));
            assert_eq!((res.status, res.outcome), ("proof", "nothing"), "{}: {}", what, res.line());
            assert!(!d.refuted && d.clauses.is_empty());
        }
    }

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: a refutation asks for the room of the empty clause and
        // its kept line before its first line; a "no" ends the pass as
        // no-room, with nothing in the proof and nothing handed over
        use crate::structure::RefuseRoomFor;
        let (nv, cls) = grid(7, 6, true);
        let (full, d0, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!(full.outcome, "refuted", "{}", full.line());
        assert!(d0.refuted && d0.clauses.iter().any(|c| c.is_empty()));
        let path = scratch_file("no-room-for-the-empty-clause");
        for proof in [false, true] {
            let w = proof.then(|| Writer::create(path.to_str().unwrap(), cls.len() as u64).unwrap());
            let refuse = RefuseRoomFor::from(1);
            let (res, mut d, _) = pass(&cls, nv, u64::MAX, w);
            assert_eq!(refuse.asked(), 1);
            drop(refuse);
            assert_eq!((res.status, res.outcome), ("no-room", "nothing"), "{}", res.line());
            assert!(!d.refuted && d.clauses.is_empty() && d.last_var == nv);
            if let Some(w) = d.proof.take() {
                assert!(!w.refuted && w.core.is_empty());
                drop(w);
                assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "only the stage's heading");
            }
        }
        // where the pass hands clauses and refutes nothing, it does not ask
        let (nv, cls) = grid(4, 6, true);
        let refuse = RefuseRoomFor::from(1);
        let (res, d, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!(refuse.asked(), 0, "{}", res.line());
        drop(refuse);
        let (again, d_again, _) = pass(&cls, nv, u64::MAX, None);
        assert_eq!((res.outcome, res.units, &d.clauses), (again.outcome, again.units, &d_again.clauses));
        let _ = std::fs::remove_file(&path);
    }
}
