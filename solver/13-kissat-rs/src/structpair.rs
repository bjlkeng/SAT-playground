//! Not in kissat. The pairing pass (bead SAT-playground-d96.17; solver README,
//! "Pairs and an odd count"; `--structpair=1`, off by default).
//!
//! The argument, in everyday words. Three people must each be in exactly one
//! pair, and the possible pairs are AB, AC and BC. Add up the three rules
//! "exactly one of my pairs is true": every pair is counted twice, once for
//! each of its two people, so twice the number of pairs would be 3. No
//! solution. In a formula: take groups of literals of which exactly one is
//! true in every model. If some of them can be picked so that every variable
//! occurs an even number of times among the picked groups while the number of
//! ones they ask for is odd, the formula has no model.
//!
//! The pass knows nothing of any puzzle. It is `tools/pair-parity` (Rust) and
//! `tools/pair_parity.py` (the proof) ported into the structure stage, the
//! same method step for step, and `tools/pair_pass_check.py` holds it to the
//! tool count for count:
//!   1. Unit propagation at the root, and failed literals: set a literal,
//!      propagate; a conflict makes its opposite a fact. (Unit propagation:
//!      when all literals of a clause but one are false, the last is true.)
//!      Up to 5 rounds over all open literals.
//!   2. "Not both": a and b exclude each other when setting one makes
//!      propagation set the other false.
//!   3. Groups. For a literal a, set a and the literals it excludes false one
//!      after the other. When propagation fails, or sets one of them true,
//!      the literals whose being false caused it form a clause "at least one
//!      of these". If they also exclude each other two by two, that is a
//!      group "exactly one of these".
//!   4. Even and odd: elimination over the groups picks the contradiction.
//!   5. The pass's own check of what it is about to claim: every clause of
//!      the proof is tried by propagation, as the checker will try it.
//!   6. The proof, into the stage's VeriPB stream: the facts of 1 and, for
//!      every picked group, its clause "at least one" and its clauses "not
//!      both" as steps the checker redoes by propagation; "at most one" of
//!      the group from those by adding up and dividing; then both sums over
//!      the picked groups, halved, and added. The empty clause follows.
//!
//! What the pass may do to the run. Only one thing: hand over the empty
//! clause, after every line of the proof was written and reached the file.
//! In every other case (nothing found, a limit, no memory, a write that
//! failed, failed literals alone refuting the formula) it derives nothing and
//! writes nothing, and the run goes on as without it, with the work clock
//! higher by the pass's own work. Where failed literals or the formula's own
//! units refute the formula the pass says `root-conflict` and steps aside:
//! the search answers such formulas quickly and its own proof is cheaper to
//! check.
//!
//! Work. One `Clock` holds all of it and writes the solver's work clock. A
//! unit is one watched clause looked at (the tool's `work`), one literal
//! looked at inside a clause, one entry of a list the pass walks or writes,
//! or 64 bytes of a table it makes or wipes; `UNITS_PER_TICK` of them are a
//! tick of the work clock. `pay` comes before the work it pays; a charge the
//! limit does not cover is refused whole, so the pass's work never passes
//! its limit (`structpairticks`, counted from where the stage stands), and a
//! refusal ends the pass as `limit`. The stop flag is read every 4,096
//! units. Nothing here reads a wall clock, and nothing walks a hash table.
//!
//! Memory (src/room.rs). Every table whose size comes from the formula is
//! asked for in one question before the first of them is made, and all of
//! them are made at once, so that what grows later asks on top of them. A
//! list that grows with what the pass finds (what follows from each literal,
//! which can be the square of the formula; the groups; the rows of the
//! elimination; the watch lists as watches move) grows only through
//! `room::try_make_room`, and a table made later through `room::ask` and an
//! allocation that may fail. A "no" ends every loop at once (`?` on `End`)
//! and the pass ends as `no-room`. No allocation of the pass ends the run.

use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::sync::atomic::{AtomicBool, Ordering};

/// A literal as a number: 2 * variable + (1 when negative), as in the tool.
type Lit = u32;

/// A literal that excludes more than this many others is not looked at.
const MAX_NEIGHBOURS: usize = 4000;
// the ranking of a literal's neighbours packs a place among them into 12 bits
const _: () = assert!(MAX_NEIGHBOURS <= 4096);
/// Orders tried for one literal.
const PASSES: usize = 4;
/// Rounds of failed-literal probing.
const ROUNDS: usize = 5;
/// Work between two looks at the stop flag, in units.
pub(crate) const STEP: u64 = 4096;
/// Units of the pass's work to a tick of the solver's work clock.
///
/// The tool counts only the watched clauses it looks at (its `work`). The
/// pass has to pay for every loop, so it also counts the literals looked at
/// inside long clauses and the entries of its own lists, and on the ten
/// weighing formulas and their renamed copies that comes to 3 to 8 units
/// for each of the tool's. Eight units a tick keep the pass's work at or
/// under the tool's number there (0.4 to 1.0 of it), so the limit of the
/// tool's write-up, 100 million, keeps its margin. It is also about what a
/// tick of the search is worth: the tool's times there come to 3 to 4 ns a
/// unit, and a tick of the search takes 22 to 78 ns on the 400 formulas of
/// 2025 (median 37; log/pair-pass-2026-12-02/NOTES.md has the arithmetic).
/// The weighing pass and the free-choice reading count 16 units a tick.
pub const UNITS_PER_TICK: u64 = 8;

// A watch entry and a reason are one number. With the top bit set it stands
// for a two-literal clause and the rest is that clause's other literal;
// without it, it is where a longer clause starts in the clause store.
const BIN: u32 = 1 << 31;
const ASSUMED: u32 = u32::MAX; // reason: the literal was set by us, on trial
const AT_ROOT: u32 = u32::MAX - 1; // reason: a unit of the formula, or a fact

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
// the pass's work, counted in one place
// ---------------------------------------------------------------------------

/// Why the pass ended before its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Why {
    /// The work limit does not cover the next piece of work.
    Limit,
    /// The stop flag is up: a time limit or a signal.
    Stopped,
    /// A question about memory was answered "no", or the stop flag went up
    /// because the process came into its reserve.
    NoRoom,
    /// The formula is larger than the pass's numbers hold.
    Size,
    /// The pass's own check of its result failed. It never should.
    Check,
    /// A line of the proof could not be written.
    Proof,
}

/// The pass must end now. Why, and in which step, is in the clock.
#[derive(Debug)]
pub(crate) struct End;

pub(crate) struct Clock<'a> {
    /// The solver's work clock.
    ticks: &'a mut u64,
    stop: &'a AtomicBool,
    /// Whether the stop flag went up for lack of memory (`room::Pass::short`).
    short: &'a dyn Fn() -> bool,
    /// The clock's value when the pass started.
    base: u64,
    /// The most work the pass may do, in units.
    pub(crate) room: u64,
    /// The pass's own work so far, in units. Never more than `room`.
    pub(crate) work: u64,
    /// A charge that brings the work to this value or past it goes the slow
    /// way: the limit, the stop flag, and the solver's clock is written.
    pub(crate) next: u64,
    pub(crate) over: Option<Why>,
    /// The step that runs now, and the one the pass ended in.
    pub(crate) step: &'static str,
    pub(crate) at: &'static str,
    /// The steps so far and the work when each began, for the report that
    /// SAT_STRUCT_DEBUG asks for (ten entries at the most: it never grows).
    pub(crate) began: Vec<(&'static str, u64)>,
    /// Of the work: literals looked at inside long clauses.
    looks: u64,
    /// For tests: the stop flag goes up at this `poll` (0: never).
    #[cfg(test)]
    pub(crate) trip_at: u64,
    #[cfg(test)]
    pub(crate) polls: u64,
}

impl<'a> Clock<'a> {
    /// `budget` is the value the solver's clock may reach.
    pub(crate) fn new(ticks: &'a mut u64, stop: &'a AtomicBool, short: &'a dyn Fn() -> bool, budget: u64) -> Clock<'a> {
        let base = *ticks;
        let room = budget.saturating_sub(base).saturating_mul(UNITS_PER_TICK);
        Clock { ticks, stop, short, base, room, work: 0, next: STEP.min(room.saturating_add(1)), over: None, step: "start", at: "", began: Vec::with_capacity(16), looks: 0, #[cfg(test)] trip_at: 0, #[cfg(test)] polls: 0 }
    }

    /// The stop flag alone, for work that is paid for already: nothing is
    /// charged, and the pass ends when the flag is up.
    pub(crate) fn poll(&mut self) -> Result<(), End> {
        #[cfg(test)]
        {
            self.polls += 1;
            if self.polls == self.trip_at {
                self.stop.store(true, Ordering::Relaxed);
            }
        }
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
        let w = self.work.saturating_add(n);
        if w < self.next {
            self.work = w;
            Ok(())
        } else {
            self.pay_slowly(n)
        }
    }

    #[cold]
    #[inline(never)]
    fn pay_slowly(&mut self, n: u64) -> Result<(), End> {
        if self.over.is_some() {
            return Err(End);
        }
        if self.stop.load(Ordering::Relaxed) {
            let why = if (self.short)() { Why::NoRoom } else { Why::Stopped };
            return Err(self.end(why));
        }
        let w = self.work.saturating_add(n);
        if w > self.room {
            return Err(self.end(Why::Limit));
        }
        self.work = w;
        *self.ticks = self.base.saturating_add(w / UNITS_PER_TICK);
        self.next = w.saturating_add(STEP).min(self.room.saturating_add(1));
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

    /// A step of the pass begins.
    pub(crate) fn step(&mut self, name: &'static str) {
        self.step = name;
        if self.began.len() < self.began.capacity() {
            self.began.push((name, self.work));
        }
    }

    /// Not in kissat. A limit of its own for what is left of the pass: from
    /// here on it may do `allowance` ticks of work more, and the solver's
    /// clock may not pass `cap` (the run's own limit). The work done so far
    /// stays done and counted; a pass that has ended stays ended. For the
    /// matching pass's tight sets (src/structmatch.rs), whose limit is
    /// counted from where its matching ended.
    pub(crate) fn limit_from_here(&mut self, allowance: u64, cap: u64) {
        let now = self.base.saturating_add(self.ticks_done());
        let budget = now.saturating_add(allowance).min(cap);
        self.room = budget.saturating_sub(self.base).saturating_mul(UNITS_PER_TICK).max(self.work);
        self.next = if self.over.is_some() { 0 } else { self.work.saturating_add(STEP).min(self.room.saturating_add(1)) };
    }

    /// Not in kissat. `limit_from_here` in units: from here on the pass may do
    /// `n` units of work more, and the solver's clock may not pass `cap`. For
    /// the step of option `structmatchlift` in the matching pass's tight sets
    /// (src/structmatch.rs): its own work gets a room of its own, and the
    /// tight sets get theirs back after it, moved on by what it did.
    pub(crate) fn room_from_here(&mut self, n: u64, cap: u64) {
        let most = cap.saturating_sub(self.base).saturating_mul(UNITS_PER_TICK);
        self.room = self.work.saturating_add(n).min(most).max(self.work);
        self.next = if self.over.is_some() { 0 } else { self.work.saturating_add(STEP).min(self.room.saturating_add(1)) };
    }

    /// The solver's clock shows all of the pass's work.
    pub(crate) fn publish(&mut self) {
        *self.ticks = self.base.saturating_add(self.ticks_done());
    }

    /// The pass's work in ticks: what it has added to the solver's clock
    /// once that is written.
    pub(crate) fn ticks_done(&self) -> u64 {
        self.work / UNITS_PER_TICK
    }
}

// ---------------------------------------------------------------------------
// tables
// ---------------------------------------------------------------------------

/// A table of the pass: a list that is given back small.
///
/// The system's allocator gives a block of 128 KB or more a mapping of its
/// own, but every time such a block is freed it raises that mark to the
/// block's size, and tables of the solver below the mark then sit in its
/// heap and cost more address space (src/structweigh.rs has the measurement).
/// So a table is first cut down to a page, which is done in place, and only
/// then freed.
pub(crate) struct Table<T>(Vec<T>);

/// What a table is cut down to before it is freed, in bytes.
const GIVEN_BACK: usize = 4096;

impl<T> Table<T> {
    pub(crate) fn new() -> Table<T> {
        Table(Vec::new())
    }

    /// Give back what the table holds past its length, but never all of it:
    /// a table that came out empty keeps a page, so that it is not freed
    /// whole here (`shrink_to_fit` on an empty list frees the block, however
    /// large, and that is the free the cutting-down in `drop` is there to
    /// avoid).
    fn fit(&mut self) {
        let keep = (GIVEN_BACK / std::mem::size_of::<T>().max(1)).max(1);
        let len = self.0.len();
        self.0.shrink_to(len.max(keep));
    }
}

impl<T> std::ops::Deref for Table<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Table<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0
    }
}

impl<T> Drop for Table<T> {
    fn drop(&mut self) {
        let keep = (GIVEN_BACK / std::mem::size_of::<T>().max(1)).max(1);
        if self.0.capacity() > keep {
            self.0.clear();
            self.0.shrink_to(keep);
        }
    }
}

/// The watch lists, by literal: a table of lists. Each list of more than a
/// page is cut down before it is freed, as a `Table` is (one literal can be
/// watched by a hundred thousand clauses), and then the table itself.
pub(crate) struct Watches(Vec<Vec<u32>>);

impl std::ops::Deref for Watches {
    type Target = Vec<Vec<u32>>;
    fn deref(&self) -> &Vec<Vec<u32>> {
        &self.0
    }
}

impl std::ops::DerefMut for Watches {
    fn deref_mut(&mut self) -> &mut Vec<Vec<u32>> {
        &mut self.0
    }
}

impl Drop for Watches {
    fn drop(&mut self) {
        let keep = GIVEN_BACK / std::mem::size_of::<u32>();
        for list in self.0.iter_mut() {
            if list.capacity() > keep {
                list.clear();
                list.shrink_to(keep);
            }
        }
        let keep = GIVEN_BACK / std::mem::size_of::<Vec<u32>>();
        if self.0.capacity() > keep {
            self.0.clear();
            self.0.shrink_to(keep);
        }
    }
}

/// One empty watch list for each of `n` literals, by an allocation that may
/// fail.
pub(crate) fn watches(n: usize) -> Option<Watches> {
    let mut w = Watches(Vec::new());
    w.0.try_reserve_exact(n).ok()?;
    w.0.resize_with(n, Vec::new);
    Some(w)
}

/// An empty table with room for `n` entries, by an allocation that may fail.
/// The caller has asked the memory guard. What is put into it stays within
/// `n`, or the caller makes room first (`grow`).
fn made<T>(n: usize) -> Option<Table<T>> {
    let mut table: Table<T> = Table::new();
    table.0.try_reserve_exact(n).ok()?;
    Some(table)
}

/// `n` entries of `value`, made as `made` makes a table.
fn filled<T: Clone>(n: usize, value: T) -> Option<Table<T>> {
    let mut table = made(n)?;
    table.0.resize(n, value);
    Some(table)
}

/// A table whose size comes from what the pass found: paid (a unit for 64
/// bytes), asked of the memory guard, then made.
pub(crate) fn table<T>(clock: &mut Clock, n: usize) -> Result<Table<T>, End> {
    let bytes = (n as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    clock.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    made(n).ok_or_else(|| clock.end(Why::NoRoom))
}

/// `table`, with `n` entries of `value`.
pub(crate) fn table_of<T: Clone>(clock: &mut Clock, n: usize, value: T) -> Result<Table<T>, End> {
    let mut t = table(clock, n)?;
    t.0.resize(n, value);
    Ok(t)
}

/// Room for `more` entries in a list that grows with what the pass finds.
/// It grows through the memory guard: by doubling with room for that, by
/// less without, and not at all when the memory is not there. Then the pass
/// ends as `no-room`.
#[inline]
pub(crate) fn grow<T>(clock: &mut Clock, list: &mut Vec<T>, more: usize) -> Result<(), End> {
    if crate::room::try_make_room(list, more) {
        Ok(())
    } else {
        Err(clock.end(Why::NoRoom))
    }
}

// ---------------------------------------------------------------------------
// unit propagation over the input clauses
// ---------------------------------------------------------------------------

/// What a round of propagation ended with.
#[derive(Clone, Copy)]
enum Hit {
    /// nothing: every clause still has a literal that is not false
    Quiet,
    /// a clause of three or more literals is all false (where it starts)
    Long(u32),
    /// a two-literal clause is all false (its two literals)
    Pair(Lit, Lit),
}

/// The tables whose size comes from the formula and that the steps after
/// the propagation use. They are made with the propagator's, in one go.
struct Later {
    /// by literal: where its list starts in the list of what follows from it
    /// (and, while the clauses are loaded, how many clauses watch it)
    imp_start: Table<u32>,
    /// by literal: set in the last round without failing; later: the literal
    /// can be in an exclusion
    tried: Table<bool>,
    back_start: Table<u32>,
    fill: Table<u32>,
    excl_start: Table<u32>,
    above_start: Table<u32>,
    /// by literal: 1 + its place among the neighbours of the literal at hand
    place: Table<u32>,
    /// by literal: the last group it was put in (1 + its place in `cells`)
    member: Table<u32>,
    /// the failed literals' opposites, in the order found
    facts: Table<Lit>,
    /// by variable: its column in the elimination
    column: Table<u32>,
    /// by highest column: the stored row
    pivot_at: Table<u32>,
    /// the row at hand, as bits
    row: Table<u64>,
    /// by variable: an odd number of times among the picked groups
    times: Table<bool>,
}

/// Unit propagation with two watched literals, a trail, and the reason of
/// every literal. It visits clauses in the order the tool does, so the two
/// find the same conflicts and the same reasons.
struct Prop<'c, 'a> {
    nv: usize,
    val: Table<i8>,          // by literal: 1 true, -1 false, 0 open
    watch: Watches,          // by literal: the clauses that watch it
    store: Table<u32>,       // clauses: length, literals; the first two are the watched ones
    trail: Table<Lit>,
    reason: Table<u32>,      // by variable
    pos: Table<u32>,         // by variable: its place on the trail
    qhead: usize,
    ok: bool,
    root: usize,             // the trail up to here holds for good
    /// watch entries looked at: the tool's `work`
    watched: u64,
    clock: &'c mut Clock<'a>,
    // scratch for causes() and demand()
    seen_var: Table<u32>,
    seen_stamp: u32,
    in_order: Table<u32>,
    order_stamp: u32,
    stack: Table<Lit>,
    /// the clause `demand` found
    found: Table<Lit>,
}

/// The bytes of the tables whose size comes from the formula: `vars`
/// variables, `clauses` clauses and `lits` literals in them. Asked of the
/// memory guard in one question before the first table is made.
fn fixed_bytes(vars: u64, clauses: u64, lits: u64) -> u64 {
    let nl = 2 * vars + 2;
    // by literal: its value, its watch list's head, eight tables of numbers
    // and one of flags (the propagator's and `Later`'s), four bytes to spare
    let by_literal = nl.saturating_mul(1 + 24 + 9 * 4 + 1);
    // by variable: reason, place on the trail, the trail, a stamp, the
    // facts, a column, a row's place; a flag and a bit
    let by_variable = (vars + 2).saturating_mul(7 * 4 + 2);
    // the clause store and the units (4 bytes a literal and a clause), two
    // watch entries a clause, and the allocator's own share of every watch
    // list that is not empty
    let formula = 4u64.saturating_mul(lits + clauses).saturating_add(8 * clauses).saturating_add(32 * nl.min(2 * clauses));
    by_literal.saturating_add(by_variable).saturating_add(formula)
}

/// Make every table whose size comes from the formula, and put the clauses
/// in. Returns the tables, the unit clauses in the order of the file, and
/// whether the formula has a clause with no literal.
fn load(f: &Formula, clock: &mut Clock) -> Result<(Loaded, Later, Table<Lit>, bool), End> {
    clock.step("tables");
    let nv = f.vars.max(0) as usize;
    let nl = 2 * nv + 2;
    let (clauses, lits) = (f.len(), f.lits.len());
    // a literal has to fit in 31 bits, and so has a place in the store
    if nv > (1 << 30) - 2 || lits + clauses >= (BIN as usize) - 1 {
        return Err(clock.end(Why::Size));
    }
    let bytes = fixed_bytes(nv as u64, clauses as u64, lits as u64);
    clock.pay(bytes / 64 + 1)?;
    if crate::room::ask(bytes).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    // (the question was answered "yes"; the allocation itself may still fail)
    macro_rules! get {
        ($made:expr) => {
            match $made {
                Some(t) => t,
                None => return Err(clock.end(Why::NoRoom)),
            }
        };
    }
    let mut tables = Loaded {
        val: get!(filled(nl, 0i8)),
        watch: get!(watches(nl)),
        store: Table::new(),
        trail: get!(made::<Lit>(nv + 1)),
        reason: get!(filled(nv + 1, AT_ROOT)),
        pos: get!(filled(nv + 1, 0u32)),
        seen_var: get!(filled(nv + 1, 0u32)),
        in_order: get!(filled(nl, 0u32)),
    };
    let mut later = Later {
        imp_start: get!(filled(nl + 1, 0u32)),
        tried: get!(filled(nl, false)),
        back_start: get!(filled(nl + 1, 0u32)),
        fill: get!(filled(nl, 0u32)),
        excl_start: get!(filled(nl + 1, 0u32)),
        above_start: get!(filled(nl, 0u32)),
        place: get!(filled(nl, 0u32)),
        member: get!(filled(nl, 0u32)),
        facts: get!(made::<Lit>(nv + 1)),
        column: get!(filled(nv + 1, u32::MAX)),
        pivot_at: get!(filled(nv + 1, u32::MAX)),
        row: get!(filled(nv / 64 + 2, 0u64)),
        times: get!(filled(nv + 1, false)),
    };
    // first how many clauses watch each literal, so that every watch list is
    // made once at its size (counted in `imp_start`, which the probing
    // writes anew before it reads it)
    clock.step("loading");
    let count = &mut later.imp_start;
    let (mut stored, mut stored_lits, mut n_units, mut empty) = (0usize, 0usize, 0usize, false);
    for i in 0..clauses {
        clock.pay(1)?;
        if f.taut[i] {
            continue; // a clause with x and not x says nothing
        }
        let c = f.clause(i);
        match c.len() {
            0 => empty = true,
            1 => n_units += 1,
            len => {
                stored += 1;
                stored_lits += len;
                count[code(c[0]) as usize] += 1;
                count[code(c[1]) as usize] += 1;
            }
        }
    }
    tables.store = get!(made::<u32>(stored + stored_lits));
    let mut units = get!(made::<Lit>(n_units));
    clock.pay(nl as u64)?;
    for x in 0..nl {
        if count[x] != 0 && tables.watch[x].try_reserve_exact(count[x] as usize).is_err() {
            return Err(clock.end(Why::NoRoom));
        }
    }
    for i in 0..clauses {
        let c = f.clause(i);
        clock.pay(c.len() as u64 + 1)?;
        if f.taut[i] {
            continue;
        }
        match c.len() {
            0 => {}
            1 => units.push(code(c[0])),
            len => {
                let at = tables.store.len() as u32;
                tables.store.push(len as u32);
                for &l in c {
                    tables.store.push(code(l));
                }
                let (a, b) = (code(c[0]), code(c[1]));
                if len == 2 {
                    tables.watch[a as usize].push(BIN | b);
                    tables.watch[b as usize].push(BIN | a);
                } else {
                    tables.watch[a as usize].push(at);
                    tables.watch[b as usize].push(at);
                }
            }
        }
    }
    Ok((tables, later, units, empty))
}

impl<'c, 'a> Prop<'c, 'a> {
    /// The propagator over the loaded clauses. `empty`: the formula has a
    /// clause with no literal.
    fn over(tables: Loaded, clock: &'c mut Clock<'a>, nv: usize, empty: bool) -> Prop<'c, 'a> {
        let Loaded { val, watch, store, trail, reason, pos, seen_var, in_order } = tables;
        Prop {
            nv,
            val,
            watch,
            store,
            trail,
            reason,
            pos,
            qhead: 0,
            ok: !empty,
            root: 0,
            watched: 0,
            clock,
            seen_var,
            seen_stamp: 0,
            in_order,
            order_stamp: 0,
            stack: Table::new(),
            found: Table::new(),
        }
    }

    /// The formula's own units, in the order of the file, and what follows.
    fn set_units(&mut self, units: &[Lit]) -> Result<(), End> {
        for &u in units {
            self.clock.pay(1)?;
            match self.val[u as usize] {
                -1 => self.ok = false,
                0 => self.set(u, AT_ROOT),
                _ => {}
            }
        }
        if self.ok && !matches!(self.propagate()?, Hit::Quiet) {
            self.ok = false;
        }
        self.root = self.trail.len();
        Ok(())
    }

    #[inline(always)]
    fn set(&mut self, x: Lit, why: u32) {
        self.val[x as usize] = 1;
        self.val[(x ^ 1) as usize] = -1;
        self.pos[(x >> 1) as usize] = self.trail.len() as u32;
        self.reason[(x >> 1) as usize] = why;
        // (the trail has room for every variable: it never grows)
        debug_assert!(self.trail.len() < self.trail.capacity());
        self.trail.push(x);
    }

    /// Follow every literal on the trail that has not been followed yet.
    /// Paid before it is done: a literal's whole watch list when the literal
    /// is taken off the trail, and a look inside a long clause one literal
    /// at a time.
    fn propagate(&mut self) -> Result<Hit, End> {
        while self.qhead < self.trail.len() {
            let fl = self.trail[self.qhead] ^ 1; // this literal has just become false
            let n = self.watch[fl as usize].len();
            self.clock.pay(n as u64 + 1)?;
            let mut ws = std::mem::take(&mut self.watch[fl as usize]);
            self.qhead += 1;
            self.watched += n as u64;
            let (mut i, mut j) = (0, 0);
            let mut hit = Hit::Quiet;
            let mut end = false;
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
                    if self.clock.pay(1).is_err() {
                        end = true;
                        break;
                    }
                    self.clock.looks += 1;
                    if self.val[c[k] as usize] != -1 {
                        // (the list it moves to grows through the memory guard)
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
                    // the pass is over: the clause stays where it was watched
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
            if end {
                return Err(End);
            }
            if !matches!(hit, Hit::Quiet) {
                return Ok(hit);
            }
        }
        Ok(Hit::Quiet)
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
    fn fact(&mut self, x: Lit) -> Result<(), End> {
        debug_assert_eq!(self.trail.len(), self.root);
        if self.val[x as usize] == -1 {
            self.ok = false;
            return Ok(());
        }
        if self.val[x as usize] == 0 {
            self.set(x, AT_ROOT);
            if !matches!(self.propagate()?, Hit::Quiet) {
                self.ok = false;
            }
        }
        self.root = self.trail.len();
        Ok(())
    }

    /// The literals we set on trial that the false literals on `self.stack`
    /// go back to. They are appended to `self.found`. (Every literal is paid
    /// when it is put on the stack, here and by the caller: taking it off
    /// again is in that price.)
    fn causes(&mut self) -> Result<(), End> {
        if self.seen_stamp == u32::MAX {
            self.clock.pay(self.seen_var.len() as u64 / 16 + 1)?;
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
                grow(self.clock, &mut self.found, 1)?;
                let x = self.trail[self.pos[v] as usize];
                self.found.push(x);
            } else if r == AT_ROOT {
                continue;
            } else if r & BIN != 0 {
                self.clock.pay(1)?;
                grow(self.clock, &mut self.stack, 1)?;
                self.stack.push(r & !BIN);
            } else {
                let at = r as usize;
                let len = self.store[at] as usize;
                self.clock.pay(len as u64)?;
                grow(self.clock, &mut self.stack, len)?;
                for k in at + 1..at + 1 + len {
                    let z = self.store[k];
                    if (z >> 1) as usize != v {
                        self.stack.push(z);
                    }
                }
            }
        }
        Ok(())
    }

    /// Put the literals of a clause on the stack, all but `skip`.
    fn push_clause(&mut self, r: u32, skip: Lit) -> Result<(), End> {
        if r & BIN != 0 {
            self.clock.pay(1)?;
            grow(self.clock, &mut self.stack, 1)?;
            self.stack.push(r & !BIN);
        } else {
            let at = r as usize;
            let len = self.store[at] as usize;
            self.clock.pay(len as u64)?;
            grow(self.clock, &mut self.stack, len)?;
            for k in at + 1..at + 1 + len {
                let z = self.store[k];
                if z != skip {
                    self.stack.push(z);
                }
            }
        }
        Ok(())
    }

    /// Set the literals of `order` false one after the other. True when a
    /// clause "at least one of these" shows; it is then in `self.found`, as
    /// literals of `order`. It shows when propagation fails, or when it sets
    /// a literal of `order` true: the ones set false so far then leave that
    /// one as the last.
    fn demand(&mut self, order: &[Lit]) -> Result<bool, End> {
        let base = self.trail.len();
        self.clock.pay(order.len() as u64 + 1)?;
        if self.order_stamp == u32::MAX {
            self.clock.pay(self.in_order.len() as u64 / 16 + 1)?;
            self.in_order.iter_mut().for_each(|s| *s = 0);
            self.order_stamp = 0;
        }
        self.order_stamp += 1;
        for &b in order {
            self.in_order[b as usize] = self.order_stamp;
        }
        self.found.clear();
        let mut shows = false;
        for &b in order {
            if self.val[b as usize] != 0 {
                continue; // false already; or true at the root
            }
            let mark = self.trail.len();
            self.set(b ^ 1, ASSUMED);
            match self.propagate()? {
                Hit::Long(at) => {
                    self.stack.clear();
                    self.push_clause(at, u32::MAX)?;
                    self.causes()?;
                    for x in self.found.iter_mut() {
                        *x ^= 1;
                    }
                    shows = true;
                    break;
                }
                Hit::Pair(x, y) => {
                    self.stack.clear();
                    self.clock.pay(2)?;
                    grow(self.clock, &mut self.stack, 2)?;
                    self.stack.push(x);
                    self.stack.push(y);
                    self.causes()?;
                    for x in self.found.iter_mut() {
                        *x ^= 1;
                    }
                    shows = true;
                    break;
                }
                Hit::Quiet => {
                    // did the ones already false force one of the list true?
                    self.clock.pay((self.trail.len() - mark) as u64)?;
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
                        self.push_clause(r, t)?;
                        self.causes()?;
                        for x in self.found.iter_mut() {
                            *x ^= 1;
                        }
                        grow(self.clock, &mut self.found, 1)?;
                        self.found.push(t);
                        shows = true;
                        break;
                    }
                }
            }
        }
        self.back(base);
        Ok(shows)
    }

    /// Setting the literals of `clause` false runs into a conflict by
    /// propagation alone: the clause is a step the checker can redo. Nothing
    /// stays set.
    fn follows(&mut self, clause: &[Lit]) -> Result<bool, End> {
        let base = self.trail.len();
        let mut conflict = false;
        for &l in clause {
            self.clock.pay(1)?;
            match self.val[l as usize] {
                -1 => continue,
                1 => {
                    conflict = true; // it is true already, and was to be false
                    break;
                }
                _ => {}
            }
            self.set(l ^ 1, ASSUMED);
            if !matches!(self.propagate()?, Hit::Quiet) {
                conflict = true;
                break;
            }
        }
        self.back(base);
        Ok(conflict)
    }
}

/// The propagator's tables on their way into it.
struct Loaded {
    val: Table<i8>,
    watch: Watches,
    store: Table<u32>,
    trail: Table<Lit>,
    reason: Table<u32>,
    pos: Table<u32>,
    seen_var: Table<u32>,
    in_order: Table<u32>,
}

// ---------------------------------------------------------------------------
// the analysis: steps 1 to 4
// ---------------------------------------------------------------------------

/// What the pass found. A field that is None is not printed: it says how far
/// the pass came.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Res {
    pub status: &'static str,
    /// for a pass that ended early: the step it ended in
    pub place: &'static str,
    pub vars: usize,
    pub clauses: usize,
    pub root_units: Option<usize>,
    pub rounds: Option<usize>,
    pub failed: Option<usize>,
    pub exclusions: Option<u64>,
    pub demands: Option<u64>,
    pub groups: Option<usize>,
    pub largest_group: Option<usize>,
    pub picked: Option<usize>,
    pub picked_sizes: Option<(usize, usize)>,
    pub proof_lines: Option<u64>,
    /// watch entries looked at in steps 1 to 3: the tool's `work`
    pub watched: Option<u64>,
    /// the pass's own work in ticks: what it added to the solver's work clock
    pub work: u64,
    /// the same in the pass's units (`UNITS_PER_TICK` to a tick)
    pub units: u64,
}

impl Res {
    /// The pass's line, in the tool's form.
    pub fn line(&self) -> String {
        let mut s = format!("c structpair status={}", self.status);
        let mut add = |k: &str, v: Option<String>| {
            if let Some(v) = v {
                s.push_str(&format!(" {}={}", k, v));
            }
        };
        add("where", (!self.place.is_empty()).then(|| self.place.to_string()));
        add("vars", Some(self.vars.to_string()));
        add("clauses", Some(self.clauses.to_string()));
        add("root_units", self.root_units.map(|v| v.to_string()));
        add("rounds", self.rounds.map(|v| v.to_string()));
        add("failed", self.failed.map(|v| v.to_string()));
        add("exclusions", self.exclusions.map(|v| v.to_string()));
        add("demands", self.demands.map(|v| v.to_string()));
        add("groups", self.groups.map(|v| v.to_string()));
        add("largest_group", self.largest_group.map(|v| v.to_string()));
        add("picked", self.picked.map(|v| v.to_string()));
        add("picked_sizes", self.picked_sizes.map(|(lo, hi)| format!("{}-{}", lo, hi)));
        add("proof_lines", self.proof_lines.map(|v| v.to_string()));
        add("watched", self.watched.map(|v| v.to_string()));
        add("work", Some(self.work.to_string()));
        s
    }
}

/// The groups found, one after the other: group g is
/// `lits[start[g]..start[g + 1]]`, its literals in rising order.
struct Groups {
    lits: Table<Lit>,
    start: Table<u32>,
    /// a table of group numbers by what the group's literals hash to (1 +
    /// the group; 0: empty), so that a group found twice is kept once. Its
    /// size is a power of two, and it is never walked.
    slots: Table<u32>,
    hash: Table<u64>,
    /// for every literal of every group: (the group, the entry before it for
    /// the same literal as 1 + its place here; 0: none)
    cells: Table<(u32, u32)>,
}

impl Groups {
    fn len(&self) -> usize {
        self.start.len() - 1
    }

    fn group(&self, g: usize) -> &[Lit] {
        &self.lits[self.start[g] as usize..self.start[g + 1] as usize]
    }

    /// What the literals of a group hash to (FNV-1a over their numbers: the
    /// same in every run).
    fn hash_of(d: &[Lit]) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for &x in d {
            for b in x.to_le_bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
        h
    }

    /// Keep the group `d` (sorted) unless it is there already. True when it
    /// is new.
    fn insert(&mut self, d: &[Lit], member: &mut [u32], clock: &mut Clock) -> Result<bool, End> {
        clock.pay(2 * d.len() as u64 + 1)?;
        let h = Groups::hash_of(d);
        let mask = self.slots.len() - 1;
        let mut at = (h as usize) & mask;
        loop {
            let s = self.slots[at];
            if s == 0 {
                break;
            }
            clock.pay(1)?;
            let g = s as usize - 1;
            if self.hash[g] == h && self.group(g) == d {
                return Ok(false);
            }
            at = (at + 1) & mask;
        }
        let g = self.len();
        // a group's number and a literal's place have to fit in 32 bits
        if g >= u32::MAX as usize - 1 || self.lits.len() + d.len() >= u32::MAX as usize - 1 {
            return Err(clock.end(Why::Size));
        }
        grow(clock, &mut self.lits, d.len())?;
        grow(clock, &mut self.start, 1)?;
        grow(clock, &mut self.hash, 1)?;
        grow(clock, &mut self.cells, d.len())?;
        self.lits.extend_from_slice(d);
        self.start.push(self.lits.len() as u32);
        self.hash.push(h);
        self.slots[at] = g as u32 + 1;
        for &x in d {
            self.cells.push((g as u32, member[x as usize]));
            member[x as usize] = self.cells.len() as u32;
        }
        // the table of numbers stays at most half full
        if 2 * (g + 1) > self.slots.len() {
            let size = 2 * self.slots.len();
            let mut slots = table_of(clock, size, 0u32)?;
            clock.pay(g as u64 + 1)?;
            for k in 0..=g {
                let mut at = (self.hash[k] as usize) & (size - 1);
                while slots[at] != 0 {
                    // (a place that is taken is a step of work here too)
                    clock.pay(1)?;
                    at = (at + 1) & (size - 1);
                }
                slots[at] = k as u32 + 1;
            }
            self.slots = slots;
        }
        Ok(true)
    }
}

/// How many numbers are in the sorted lists `a` or `b`; with `out` they are
/// written there too, in rising order (`out` has room for them).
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
            debug_assert!(o.len() < o.capacity());
            o.push(x);
        }
    }
    n
}

/// What steps 1 to 4 ended with.
enum Verdict {
    /// the formula's units, or failed literals, refute it
    RootConflict,
    /// no contradiction among the groups
    Nothing,
    /// these groups (by number, rising) use every variable an even number of
    /// times and ask for an odd number of ones
    Picked(Groups, Table<u32>),
}

/// Steps 1 to 4, as `analyse` of `tools/pair-parity/src/main.rs`.
fn analyse(p: &mut Prop, t: &mut Later, res: &mut Res) -> Result<Verdict, End> {
    res.root_units = Some(p.root);
    if !p.ok {
        return Ok(Verdict::RootConflict);
    }
    let n = 2 * p.nv + 2;

    // 1 and 2: every open literal set once; rounds until no literal fails
    // any more. What followed from x in the last round is kept:
    // imp[imp_start[x] .. imp_start[x + 1]].
    p.clock.step("probing");
    let mut imp: Table<u32> = Table::new();
    for round in 1..=ROUNDS {
        let mut changed = false;
        p.clock.pay(n as u64 / 64 + 1)?;
        imp.clear();
        t.tried.iter_mut().for_each(|x| *x = false);
        for x in 2..n {
            p.clock.pay(1)?;
            t.imp_start[x] = imp.len() as u32;
            if p.val[x] != 0 {
                continue;
            }
            let base = p.trail.len();
            p.set(x as Lit, ASSUMED);
            match p.propagate()? {
                Hit::Quiet => {
                    let out = p.trail.len() - base - 1;
                    // (a place in the list has to fit in 32 bits)
                    if imp.len() + out >= u32::MAX as usize {
                        return Err(p.clock.end(Why::Size));
                    }
                    p.clock.pay(out as u64)?;
                    grow(p.clock, &mut imp, out)?;
                    imp.extend_from_slice(&p.trail[base + 1..]);
                    t.tried[x] = true;
                    p.back(base);
                }
                Hit::Long(_) | Hit::Pair(..) => {
                    // x fails: its opposite is a fact
                    p.back(base);
                    let fact = x as Lit ^ 1;
                    // (one fact a variable at the most: the list has room)
                    debug_assert!(t.facts.len() < t.facts.capacity());
                    t.facts.push(fact);
                    p.fact(fact)?;
                    changed = true;
                    if !p.ok {
                        res.failed = Some(t.facts.len());
                        return Ok(Verdict::RootConflict);
                    }
                }
            }
        }
        t.imp_start[n] = imp.len() as u32;
        res.rounds = Some(round);
        if !changed {
            break;
        }
    }
    res.failed = Some(t.facts.len());

    // "x excludes b": setting x made propagation set b false, or the other
    // way round. Only literals that are open at the end and did not fail in
    // the last round count.
    p.clock.step("exclusions");
    p.clock.pay(n as u64)?;
    for x in 2..n {
        if p.val[x] != 0 {
            t.tried[x] = false;
        }
    }
    let counts = &t.tried; // from here on: the literal can be in an exclusion
    // the lists as probing gave them, one direction: keep what counts, sorted
    let mut w = 0usize;
    let mut s = t.imp_start[2] as usize;
    for x in 2..n {
        let e = t.imp_start[x + 1] as usize;
        t.imp_start[x] = w as u32;
        p.clock.pay((e - s) as u64 + 1)?;
        if counts[x] {
            let from = w;
            for i in s..e {
                let b = imp[i] ^ 1;
                if counts[b as usize] {
                    imp[w] = b;
                    w += 1;
                }
            }
            p.clock.pay((w - from) as u64)?;
            imp[from..w].sort_unstable();
        }
        s = e;
    }
    t.imp_start[n] = w as u32;
    imp.truncate(w);
    imp.fit();
    // the other direction: for b, every x whose list holds b (they come out
    // sorted). `back_start` was made full of zeros and is used this once.
    p.clock.pay(imp.len() as u64 + n as u64)?;
    for &b in imp.iter() {
        t.back_start[b as usize + 1] += 1;
    }
    for x in 0..n {
        t.back_start[x + 1] += t.back_start[x];
    }
    let mut back: Table<u32> = table_of(p.clock, imp.len(), 0u32)?;
    p.clock.pay(n as u64 / 16 + 1)?;
    t.fill.copy_from_slice(&t.back_start[..n]);
    for x in 2..n {
        let list = &imp[t.imp_start[x] as usize..t.imp_start[x + 1] as usize];
        p.clock.pay(list.len() as u64 + 1)?;
        for &b in list {
            back[t.fill[b as usize] as usize] = x as u32;
            t.fill[b as usize] += 1;
        }
    }
    // both directions together: first count, so that the list is made once
    let mut total = 0usize;
    for x in 2..n {
        let a = &imp[t.imp_start[x] as usize..t.imp_start[x + 1] as usize];
        let b = &back[t.back_start[x] as usize..t.back_start[x + 1] as usize];
        p.clock.pay((a.len() + b.len()) as u64 + 1)?;
        total += if b.is_empty() { a.len() } else { union_sorted(a, b, None) };
    }
    if total >= u32::MAX as usize {
        return Err(p.clock.end(Why::Size));
    }
    let mut excl: Table<u32> = table(p.clock, total)?;
    for x in 2..n {
        t.excl_start[x] = excl.len() as u32;
        let a = &imp[t.imp_start[x] as usize..t.imp_start[x + 1] as usize];
        let b = &back[t.back_start[x] as usize..t.back_start[x + 1] as usize];
        p.clock.pay((a.len() + b.len()) as u64 + 1)?;
        union_sorted(a, b, Some(&mut excl.0));
    }
    t.excl_start[n] = excl.len() as u32;
    drop(imp);
    drop(back);
    res.exclusions = Some(total as u64 / 2);
    // by literal: where in its list the literals above itself start
    // ("excludes" goes both ways, so every pair is in two lists, and step 3
    // looks at it from the smaller literal)
    for x in 0..n {
        let list = &excl[t.excl_start[x] as usize..t.excl_start[x + 1] as usize];
        p.clock.pay(1 + (usize::BITS - list.len().leading_zeros()) as u64)?;
        t.above_start[x] = t.excl_start[x] + list.partition_point(|&u| u <= x as u32) as u32;
    }

    // 3: groups. For a literal a: first all it excludes, set false in rising
    // order (no clause shows: nothing to find near a). Then sets of literals
    // that exclude each other two by two (cliques), a first, grown greedily
    // and so that each new one holds literals no group of a has yet; the
    // clause that shows inside such a set is a group.
    p.clock.step("groups");
    let mut groups = Groups {
        lits: Table::new(),
        start: table(p.clock, 16)?,
        slots: table_of(p.clock, 64, 0u32)?,
        hash: Table::new(),
        cells: Table::new(),
    };
    groups.start.push(0);
    let mut demands = 0u64;
    // (lists as long as one literal's neighbours, 4,000 at the most)
    let mut order: Table<Lit> = table(p.clock, MAX_NEIGHBOURS + 1)?;
    let mut d: Table<Lit> = table(p.clock, MAX_NEIGHBOURS + 1)?;
    let mut ranked: Table<u64> = table(p.clock, MAX_NEIGHBOURS)?;
    let mut near: Table<u32> = table(p.clock, MAX_NEIGHBOURS)?;
    let mut fresh: Table<u32> = table(p.clock, MAX_NEIGHBOURS)?;
    let mut taken: Table<u32> = table(p.clock, MAX_NEIGHBOURS)?;
    let max_words = (MAX_NEIGHBOURS + 63) / 64;
    let mut covered: Table<u64> = table_of(p.clock, max_words, 0u64)?;
    let mut fits: Table<u64> = table_of(p.clock, max_words, 0u64)?;
    // who excludes whom among the neighbours, as bits (it grows to the
    // largest neighbourhood met: 2 MB at the most)
    let mut rows: Table<u64> = Table::new();
    for a in 2..n {
        p.clock.pay(1)?;
        if !counts[a] {
            continue;
        }
        let (from, to) = (t.excl_start[a] as usize, t.excl_start[a + 1] as usize);
        let k = to - from;
        if k == 0 || k > MAX_NEIGHBOURS {
            continue;
        }
        // (the neighbours are walked four times before the first question:
        // their places set and taken back, "all covered?", the list made)
        p.clock.pay(4 * k as u64)?;
        let words = (k + 63) / 64;
        for i in 0..k {
            t.place[excl[from + i] as usize] = i as u32 + 1;
        }
        // covered: the neighbours that a group of a holds already
        covered[..words].iter_mut().for_each(|c| *c = 0);
        let mut cell = t.member[a];
        while cell != 0 {
            let (g, before) = groups.cells[cell as usize - 1];
            let lits = groups.group(g as usize);
            p.clock.pay(lits.len() as u64 + 1)?;
            for &x in lits {
                let i = t.place[x as usize];
                if i != 0 {
                    covered[(i as usize - 1) >> 6] |= 1 << ((i - 1) & 63);
                }
            }
            cell = before;
        }
        let all_covered = |covered: &[u64]| (0..k).all(|i| covered[i >> 6] >> (i & 63) & 1 == 1);
        let mut first_shows = false;
        if !all_covered(&covered) {
            order.clear();
            order.push(a as Lit);
            order.extend_from_slice(&excl[from..to]);
            first_shows = p.demand(&order)?;
            demands += 1;
        }
        if first_shows {
            // who excludes whom among the neighbours: row i has bit j when
            // they exclude each other. A pair found from one side is written
            // for both. A short list is walked, and only its part above its
            // own literal; a long list is asked for each neighbour instead.
            p.clock.pay((k * words) as u64 / 8 + 1)?;
            if rows.len() < k * words {
                let more = k * words - rows.len();
                grow(p.clock, &mut rows, more)?;
                rows.resize(k * words, 0);
            }
            rows[..k * words].iter_mut().for_each(|r| *r = 0);
            for i in 0..k {
                let v = excl[from + i] as usize;
                let ev = &excl[t.excl_start[v] as usize..t.excl_start[v + 1] as usize];
                if ev.len() <= 16 * k {
                    let above = &excl[t.above_start[v] as usize..t.excl_start[v + 1] as usize];
                    p.clock.pay(above.len() as u64 + 1)?;
                    for &u in above {
                        let j = t.place[u as usize] as usize;
                        if j != 0 {
                            rows[i * words + ((j - 1) >> 6)] |= 1 << ((j - 1) & 63);
                            rows[(j - 1) * words + (i >> 6)] |= 1 << (i & 63);
                        }
                    }
                } else {
                    p.clock.pay(16 * k as u64 + 1)?;
                    for j in 0..k {
                        if ev.binary_search(&excl[from + j]).is_ok() {
                            rows[i * words + (j >> 6)] |= 1 << (j & 63);
                            rows[j * words + (i >> 6)] |= 1 << (i & 63);
                        }
                    }
                }
            }
            p.clock.pay((k * words) as u64)?;
            near.clear();
            near.extend((0..k).map(|i| rows[i * words..(i + 1) * words].iter().map(|w| w.count_ones()).sum::<u32>()));
            for _ in 0..PASSES {
                if all_covered(&covered) {
                    break;
                }
                // (two walks over the table of bits, and four over the
                // neighbours: ranked, the first one, the clique, "all covered?")
                p.clock.pay((k * words) as u64 * 2 + 4 * k as u64)?;
                let open_bit = |i: usize| covered[i >> 6] >> (i & 63) & 1 == 0; // not covered yet
                // for each neighbour: how many not yet covered ones it excludes
                fresh.clear();
                fresh.extend((0..k).map(|i| (0..words).map(|w| (rows[i * words + w] & !covered[w]).count_ones()).sum::<u32>()));
                // the order to try them in: most uncovered ones excluded
                // first, then most neighbours excluded, then the uncovered
                // before the covered, then the smaller literal. The four are
                // packed into one number so that sorting is cheap.
                ranked.clear();
                ranked.extend((0..k).map(|i| (4095 - fresh[i] as u64) << 25 | (4095 - near[i] as u64) << 13 | (!open_bit(i) as u64) << 12 | i as u64));
                ranked.sort_unstable();
                // start from the uncovered one that excludes the most uncovered ones
                let first = (0..k).filter(|&i| open_bit(i)).min_by_key(|&i| (std::cmp::Reverse(fresh[i]), i)).unwrap();
                // the clique: a, then every neighbour in ranked order that all taken so far exclude
                fits[..words].iter_mut().for_each(|f| *f = u64::MAX);
                order.clear();
                order.push(a as Lit);
                taken.clear();
                for i in std::iter::once(first).chain(ranked.iter().map(|&key| (key & 4095) as usize)) {
                    if fits[i >> 6] >> (i & 63) & 1 == 1 {
                        order.push(excl[from + i]);
                        taken.push(i as u32);
                        for w in 0..words {
                            fits[w] &= rows[i * words + w];
                        }
                    }
                }
                let shows = p.demand(&order)?;
                demands += 1;
                if shows && p.found.len() >= 2 {
                    d.clear();
                    d.extend_from_slice(&p.found);
                    d.sort_unstable();
                    groups.insert(&d, &mut t.member, p.clock)?;
                }
                for &i in taken.iter() {
                    covered[(i >> 6) as usize] |= 1 << (i & 63);
                }
            }
        }
        for i in 0..k {
            t.place[excl[from + i] as usize] = 0;
        }
    }
    res.demands = Some(demands);
    res.groups = Some(groups.len());
    p.clock.pay(groups.len() as u64 + 1)?;
    res.largest_group = Some((0..groups.len()).map(|g| groups.group(g).len()).max().unwrap_or(0));

    // 4: even and odd.
    p.clock.step("elimination");
    match eliminate(&groups, p.nv, t, p.clock)? {
        None => Ok(Verdict::Nothing),
        Some(ids) => Ok(Verdict::Picked(groups, ids)),
    }
}

/// A stored row of the elimination: the variables of some groups added up,
/// even and odd. Kept as a list of columns (`bits` false: `len` numbers from
/// `at` on in the list store) or as bits when that is smaller (`len` words
/// from `at` on in the bit store, the first of them word `low_word` of the
/// working row).
struct Pivot {
    at: usize,
    len: usize,
    bits: bool,
    low_word: usize, // the lowest word of the working row it can touch
    odd: bool,       // the sum of its variables is odd
    group: u32,      // the group this row started from
    chain: usize,    // where its list of earlier rows starts in `chains`
}

/// Step 4. A group "exactly one of l1..lk" says: its variables add up to an
/// odd number when the count of negated literals is even, to an even number
/// otherwise. The groups are taken one by one; each is added to the stored
/// row that has the same highest variable until its highest variable is new
/// (then it is stored) or nothing is left. Nothing left and "odd": the
/// groups that went into it are the contradiction.
///
/// Which groups went into a row is not carried along. Every stored row
/// remembers the earlier rows that were added to it, and the picked groups
/// are counted back from that at the end.
fn eliminate(groups: &Groups, nv: usize, t: &mut Later, clock: &mut Clock) -> Result<Option<Table<u32>>, End> {
    // columns: the variables that occur in a group, in rising order
    // (`column` and `pivot_at` were made full of "none", `row` full of zeros)
    let column = &mut t.column;
    clock.pay(groups.lits.len() as u64 + nv as u64 + 1)?;
    for &x in groups.lits.iter() {
        column[(x >> 1) as usize] = 0;
    }
    let mut columns = 0u32;
    for c in column.iter_mut() {
        if *c == 0 {
            *c = columns;
            columns += 1;
        }
    }
    let work = &mut t.row;
    let pivot_at = &mut t.pivot_at;
    let mut pivots: Table<Pivot> = Table::new();
    let mut chains: Table<u32> = Table::new();
    let mut used: Table<u32> = Table::new(); // the stored rows added to the row at hand
    let mut lists: Table<u32> = Table::new();
    let mut bits: Table<u64> = Table::new();
    for gi in 0..groups.len() {
        let g = groups.group(gi);
        clock.pay(g.len() as u64 + 1)?;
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
        let mut w = hi as isize;
        let mut stored = false;
        loop {
            while w >= lo as isize && work[w as usize] == 0 {
                clock.pay(1)?;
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
                let span = wu - lo + 1;
                clock.pay(span as u64 + used.len() as u64 + 1)?;
                let ones: usize = work[lo..=wu].iter().map(|x| x.count_ones() as usize).sum();
                if pivots.len() >= u32::MAX as usize - 1 {
                    return Err(clock.end(Why::Size));
                }
                grow(clock, &mut pivots, 1)?;
                grow(clock, &mut chains, used.len())?;
                let pivot = if 4 * ones <= 8 * span {
                    clock.pay(ones as u64)?;
                    grow(clock, &mut lists, ones)?;
                    let from = lists.len();
                    for k in lo..=wu {
                        let mut b = work[k];
                        while b != 0 {
                            lists.push((k * 64) as u32 + b.trailing_zeros());
                            b &= b - 1;
                        }
                    }
                    Pivot { at: from, len: ones, bits: false, low_word: lo, odd, group: gi as u32, chain: chains.len() }
                } else {
                    grow(clock, &mut bits, span)?;
                    let from = bits.len();
                    bits.extend_from_slice(&work[lo..=wu]);
                    Pivot { at: from, len: span, bits: true, low_word: lo, odd, group: gi as u32, chain: chains.len() }
                };
                pivot_at[top] = pivots.len() as u32;
                pivots.push(pivot);
                chains.extend_from_slice(&used);
                stored = true;
                break;
            }
            let pv = &pivots[at as usize];
            clock.pay(pv.len as u64 + 1)?;
            if pv.bits {
                for (k, &x) in bits[pv.at..pv.at + pv.len].iter().enumerate() {
                    work[pv.low_word + k] ^= x;
                }
            } else {
                for &c in &lists[pv.at..pv.at + pv.len] {
                    work[(c >> 6) as usize] ^= 1 << (c & 63);
                }
            }
            lo = lo.min(pv.low_word);
            odd ^= pv.odd;
            grow(clock, &mut used, 1)?;
            used.push(at);
        }
        clock.pay((hi - lo) as u64 / 8 + 1)?;
        for x in work[lo..=hi].iter_mut() {
            *x = 0;
        }
        if !stored && odd {
            // count back which groups are in: a stored row is in when it was
            // added an odd number of times, and then so are the rows that
            // were added to it
            let mut times = table_of(clock, pivots.len(), false)?;
            let mut picked = table_of(clock, groups.len(), false)?;
            clock.pay((used.len() + pivots.len() + chains.len() + 3 * groups.len()) as u64 + 1)?;
            for &at in used.iter() {
                times[at as usize] ^= true;
            }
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
            let count = picked.iter().filter(|&&x| x).count();
            let mut ids: Table<u32> = table(clock, count)?;
            ids.extend((0..groups.len()).filter(|&i| picked[i]).map(|i| i as u32));
            return Ok(Some(ids));
        }
    }
    Ok(None)
}

/// The claim itself, counted directly: among the picked groups every
/// variable occurs an even number of times and the ones asked for are odd.
/// A slip in the elimination must never come out as "refuted".
fn adds_up(groups: &Groups, ids: &[u32], times: &mut [bool], clock: &mut Clock) -> Result<bool, End> {
    let lits: usize = ids.iter().map(|&i| groups.group(i as usize).len()).sum();
    clock.pay(2 * lits as u64 + ids.len() as u64 + 1)?;
    let mut odd = false;
    for &i in ids {
        odd ^= true;
        for &x in groups.group(i as usize) {
            times[(x >> 1) as usize] ^= true;
            odd ^= x & 1 == 1;
        }
    }
    // every variable an even number of times: looked at where the groups are
    let mut even = true;
    for &i in ids {
        for &x in groups.group(i as usize) {
            even &= !times[(x >> 1) as usize];
            times[(x >> 1) as usize] = false;
        }
    }
    Ok(odd && even)
}

// ---------------------------------------------------------------------------
// the check and the proof: steps 5 and 6
// ---------------------------------------------------------------------------

/// Step 5: every clause the proof will state for the picked groups, tried
/// by propagation the way the checker will try it: "at least one of the
/// group" (all false: a conflict) and "not both" for every two (both true:
/// a conflict). The facts are in the propagator already, each found by a
/// conflict. Returns where the check failed, or None.
fn recheck(p: &mut Prop, groups: &Groups, ids: &[u32]) -> Result<Option<&'static str>, End> {
    debug_assert_eq!(p.trail.len(), p.root);
    for &g in ids {
        let lits = groups.group(g as usize);
        if lits.len() < 2 {
            return Ok(Some("group-size"));
        }
        if !p.follows(lits)? {
            return Ok(Some("at-least-one"));
        }
        for i in 0..lits.len() {
            let a = lits[i];
            p.clock.pay((lits.len() - i) as u64)?;
            let base = p.trail.len();
            if p.val[a as usize] != 0 {
                return Ok(Some("group-literal-set"));
            }
            p.set(a, ASSUMED);
            if !matches!(p.propagate()?, Hit::Quiet) {
                // a alone fails: "not a" follows, and so does every pair with a
                p.back(base);
                continue;
            }
            for &b in &lits[i + 1..] {
                match p.val[b as usize] {
                    -1 => continue, // a made b false
                    1 => {
                        p.back(base);
                        return Ok(Some("not-both"));
                    }
                    _ => {}
                }
                // a did not set b: then b must fail beside a
                let mark = p.trail.len();
                p.set(b, ASSUMED);
                let conflict = !matches!(p.propagate()?, Hit::Quiet);
                p.back(mark);
                if !conflict {
                    p.back(base);
                    return Ok(Some("not-both"));
                }
            }
            p.back(base);
        }
    }
    Ok(None)
}

/// The terms the proof of step 6 writes: literals, line numbers and
/// operators. Paid in one piece before the first line, so that the limit
/// cannot cut the proof in the middle.
fn proof_terms(facts: usize, groups: &Groups, ids: &[u32]) -> u64 {
    let mut terms = 2 * facts as u64;
    for &g in ids {
        let k = groups.group(g as usize).len() as u64;
        // "at least one": k literals; "not both": k (k - 1) / 2 lines of two
        // literals; "at most one": k - 2 lines, the one for the first i + 1
        // literals with 2 i + 5 terms
        terms = terms.saturating_add(k + 1).saturating_add((3 * k).saturating_mul(k.saturating_sub(1)) / 2).saturating_add(k.saturating_sub(2).saturating_mul(k + 6));
    }
    terms.saturating_add(4 * ids.len() as u64 + 8)
}

/// Step 6, as `write_proof` of `tools/pair_parity.py`. Returns the lines
/// written and the line number of the empty clause. `line` and `clause` are
/// buffers with room for the longest line.
fn write_proof(w: &mut Writer, facts: &[Lit], groups: &Groups, ids: &[u32], line: &mut String, clause: &mut Vec<i32>, sums: &mut (Table<u64>, Table<u64>)) -> std::io::Result<(u64, u64)> {
    use std::fmt::Write as _;
    let broken = || std::io::Error::other("the proof's line numbers do not run on");
    let mut lines = 0u64;
    for &f in facts {
        w.rup(&[dimacs(f)])?;
        lines += 1;
    }
    let (alo, amo) = (&mut sums.0, &mut sums.1);
    alo.clear();
    amo.clear();
    for &g in ids {
        let lits = groups.group(g as usize);
        let k = lits.len() as u64;
        clause.clear();
        clause.extend(lits.iter().map(|&l| dimacs(l)));
        alo.push(w.rup(clause)?);
        lines += 1;
        // "not both" for every two, in the order (0,1) (0,2) .. (1,2) ..:
        // the line of the pair (i, j) is `first` + i k - i (i + 1) / 2 + j - i - 1
        let first = w.next_id();
        let pair = |i: u64, j: u64| first + i * k - i * (i + 1) / 2 + (j - i - 1);
        for i in 0..lits.len() {
            for j in i + 1..lits.len() {
                let id = w.rup(&[-dimacs(lits[i]), -dimacs(lits[j])])?;
                lines += 1;
                if id != pair(i as u64, j as u64) {
                    return Err(broken());
                }
            }
        }
        // at most one of the first i + 1, from the first i
        let mut cur = pair(0, 1);
        for i in 2..k {
            line.clear();
            let _ = write!(line, "{} {} *", cur, i - 1);
            for j in 0..i {
                let _ = write!(line, " {} +", pair(j, i));
            }
            let _ = write!(line, " {} d", i);
            cur = w.pol(line)?;
            lines += 1;
        }
        amo.push(cur);
    }
    // both sums over the picked groups, halved, and the two added
    let mut halved = [0u64; 2];
    for (which, list) in [&*alo, &*amo].into_iter().enumerate() {
        line.clear();
        for (n, id) in list.iter().enumerate() {
            let _ = write!(line, "{}{}{}", if n == 0 { "" } else { " " }, id, if n == 0 { "" } else { " +" });
        }
        let _ = write!(line, " 2 d");
        halved[which] = w.pol(line)?;
        lines += 1;
    }
    line.clear();
    let _ = write!(line, "{} {} +", halved[0], halved[1]);
    w.pol(line)?;
    let id = w.rup(&[])?;
    lines += 2;
    // a line that only sits in the writer's buffer is not written yet
    w.flush()?;
    Ok((lines, id))
}

// ---------------------------------------------------------------------------
// the pass
// ---------------------------------------------------------------------------

/// The pass on the formula `f`, up to the tick count `budget`. `short` says
/// whether the stop flag went up for lack of memory. Returns what it found;
/// when that is `refuted`, the empty clause is in `derived` and every line
/// of its proof is in the stage's stream.
pub fn work(f: &Formula, derived: &mut Derived, budget: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> Res {
    let mut clock = Clock::new(ticks, stop, short, budget);
    go(f, derived, &mut clock)
}

/// `work`, on a clock that is already made.
fn go(f: &Formula, derived: &mut Derived, clock: &mut Clock) -> Res {
    let mut res = Res { status: "none", vars: f.vars.max(0) as usize, clauses: f.len(), ..Res::default() };
    let started = std::time::Instant::now(); // for the debug report alone
    let outcome = match load(f, clock) {
        Err(End) => Err(End),
        Ok((tables, mut later, units, empty)) => {
            let mut p = Prop::over(tables, clock, res.vars, empty);
            let mut outcome = p.set_units(&units);
            drop(units);
            if outcome.is_ok() {
                outcome = steps(&mut p, &mut later, &mut res, derived);
            }
            if res.watched.is_none() {
                res.watched = Some(p.watched);
            }
            outcome
        }
    };
    clock.publish();
    if outcome.is_err() {
        ended(clock, &mut res);
    }
    // exactly what the pass added to the solver's work clock
    res.work = clock.ticks_done();
    res.units = clock.work;
    if std::env::var_os("SAT_STRUCT_DEBUG").is_some() {
        // where the work went, step by step
        let mut text = String::new();
        for (i, &(name, at)) in clock.began.iter().enumerate() {
            let end = clock.began.get(i + 1).map_or(clock.work, |next| next.1);
            text.push_str(&format!(" {}={}", name, end - at));
        }
        eprintln!("structpair: units by step:{} (of all {} units: watched {}, looks inside clauses {}); ms {}", text, clock.work, res.watched.unwrap_or(0), clock.looks, started.elapsed().as_millis());
    }
    res
}

/// The status of a pass that ended early.
fn ended(clock: &Clock, res: &mut Res) {
    res.status = match clock.over {
        Some(Why::Limit) | Some(Why::Size) => "limit",
        Some(Why::Stopped) => "stopped",
        Some(Why::NoRoom) => "no-room",
        Some(Why::Check) => "check-failed",
        Some(Why::Proof) => "proof-failed",
        None => "limit",
    };
    res.place = if clock.over == Some(Why::Size) { "size" } else { clock.at };
}

/// Steps 1 to 6 on the loaded formula.
fn steps(p: &mut Prop, t: &mut Later, res: &mut Res, derived: &mut Derived) -> Result<(), End> {
    let verdict = analyse(p, t, res);
    // (the tool's `work`: what steps 1 to 3 looked at, before the check below)
    res.watched = Some(p.watched);
    let (groups, ids) = match verdict? {
        Verdict::RootConflict => {
            res.status = "root-conflict";
            return Ok(());
        }
        Verdict::Nothing => return Ok(()),
        Verdict::Picked(groups, ids) => (groups, ids),
    };
    // 5: the pass's own check of what it is about to claim
    p.clock.step("check");
    if !adds_up(&groups, &ids, &mut t.times, p.clock)? {
        p.clock.step = "sum";
        return Err(p.clock.end(Why::Check));
    }
    if let Some(at) = recheck(p, &groups, &ids)? {
        p.clock.step = at;
        return Err(p.clock.end(Why::Check));
    }
    let sizes = ids.iter().map(|&g| groups.group(g as usize).len());
    let (lo, hi) = (sizes.clone().min().unwrap_or(0), sizes.max().unwrap_or(0));
    // 6: the proof. Paid in one piece and its buffers made first, so that
    // from the first line on only a failed write can end it.
    p.clock.step("proof");
    let mut lines = 0u64;
    let mut id = 0u64;
    // (paid, and the buffers made, with a proof file or without one: the
    // pass's verdict and its work are the same whether a proof was asked
    // for or not)
    p.clock.pay(proof_terms(t.facts.len(), &groups, &ids))?;
    // (a line number has 20 digits at the most, with an operator 23 characters)
    let longest = 24 * (hi.max(ids.len()) + 4);
    let mut line = String::new();
    let mut clause: Table<i32> = table(p.clock, hi)?;
    let mut sums: (Table<u64>, Table<u64>) = (table(p.clock, ids.len())?, table(p.clock, ids.len())?);
    if crate::room::ask(longest as u64).is_err() || line.try_reserve_exact(longest).is_err() {
        return Err(p.clock.end(Why::NoRoom));
    }
    // the room for the empty clause and its kept line, before the first
    // line of the refutation (bead 8e2)
    if !derived.room_for(1) {
        return Err(p.clock.end(Why::NoRoom));
    }
    if let Some(w) = derived.proof.as_mut() {
        if w.failed {
            return Err(p.clock.end(Why::Proof));
        }
        match write_proof(w, &t.facts, &groups, &ids, &mut line, &mut clause, &mut sums) {
            Ok((n, empty)) => {
                lines = n;
                id = empty;
            }
            Err(_) => {
                w.failed = true;
                return Err(p.clock.end(Why::Proof));
            }
        }
    }
    // the empty clause, handed over as the counting pass hands it over
    derived.add(&[], id);
    res.status = "refuted";
    res.picked = Some(ids.len());
    res.picked_sizes = Some((lo, hi));
    res.proof_lines = Some(lines);
    derived.notes.push(format!(
        "pairs: {} groups \"exactly one\", {} of them (sizes {} to {}) use every variable an even number of times and ask for an odd number of ones, refuted",
        groups.len(),
        ids.len(),
        lo,
        hi
    ));
    Ok(())
}

/// The pass as the stage calls it: `work`, and its line.
pub fn run(f: &Formula, derived: &mut Derived, budget: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) {
    let res = work(f, derived, budget, ticks, stop, short);
    if res.status != "refuted" {
        // what the pass cost where it refuted nothing, for the reports
        derived.notes.push(format!("pairs: nothing refuted ({}), work {}K", res.status, res.work / 1000));
    }
    println!("{}", res.line());
}

// ---------------------------------------------------------------------------
// the propagator for another pass's own check (bead SAT-playground-d96.47)
// ---------------------------------------------------------------------------

/// Unit propagation over every clause of a formula, for another pass's own
/// check of the clauses its proof is about to state as `rup` steps: the
/// matching pass's "not both" clauses that unit propagation implies (option
/// `structexcl`, src/structexcl.rs). It is this pass's propagator, loaded as
/// `load` loads it but without the tables of this pass's later steps, and it
/// knows nothing of how the clauses to check were found.
pub(crate) struct Checker<'c, 'a> {
    p: Prop<'c, 'a>,
}

/// The bytes of the checker's tables: those of `fixed_bytes` that the
/// propagator holds, and the count of watches by literal.
fn checker_bytes(vars: u64, clauses: u64, lits: u64) -> u64 {
    let nl = 2 * vars + 2;
    // by literal: its value, its watch list's head, a count
    let by_literal = nl.saturating_mul(1 + 24 + 4);
    // by variable: reason, place on the trail, the trail
    let by_variable = (vars + 2).saturating_mul(3 * 4);
    let formula = 4u64.saturating_mul(lits + clauses).saturating_add(8 * clauses).saturating_add(32 * nl.min(2 * clauses));
    by_literal.saturating_add(by_variable).saturating_add(formula)
}

/// `load` for the checker: every clause of `f`, no table of the later steps.
fn load_checker(f: &Formula, clock: &mut Clock) -> Result<(Loaded, Table<Lit>, bool), End> {
    clock.step("check-tables");
    let nv = f.vars.max(0) as usize;
    let nl = 2 * nv + 2;
    let (clauses, lits) = (f.len(), f.lits.len());
    if nv > (1 << 30) - 2 || lits + clauses >= (BIN as usize) - 1 {
        return Err(clock.end(Why::Size));
    }
    let bytes = checker_bytes(nv as u64, clauses as u64, lits as u64);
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
    let mut tables = Loaded {
        val: get!(filled(nl, 0i8)),
        watch: get!(watches(nl)),
        store: Table::new(),
        trail: get!(made::<Lit>(nv + 1)),
        reason: get!(filled(nv + 1, AT_ROOT)),
        pos: get!(filled(nv + 1, 0u32)),
        // (used by `causes` and `demand` alone, which the checker never calls)
        seen_var: Table::new(),
        in_order: Table::new(),
    };
    let mut count: Table<u32> = get!(filled(nl, 0u32));
    clock.step("check-loading");
    let (mut stored, mut stored_lits, mut n_units, mut empty) = (0usize, 0usize, 0usize, false);
    for i in 0..clauses {
        clock.pay(1)?;
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        match c.len() {
            0 => empty = true,
            1 => n_units += 1,
            len => {
                stored += 1;
                stored_lits += len;
                count[code(c[0]) as usize] += 1;
                count[code(c[1]) as usize] += 1;
            }
        }
    }
    tables.store = get!(made::<u32>(stored + stored_lits));
    let mut units = get!(made::<Lit>(n_units));
    clock.pay(nl as u64)?;
    for x in 0..nl {
        if count[x] != 0 && tables.watch[x].try_reserve_exact(count[x] as usize).is_err() {
            return Err(clock.end(Why::NoRoom));
        }
    }
    drop(count);
    for i in 0..clauses {
        let c = f.clause(i);
        clock.pay(c.len() as u64 + 1)?;
        if f.taut[i] {
            continue;
        }
        match c.len() {
            0 => {}
            1 => units.push(code(c[0])),
            len => {
                let at = tables.store.len() as u32;
                tables.store.push(len as u32);
                for &l in c {
                    tables.store.push(code(l));
                }
                let (a, b) = (code(c[0]), code(c[1]));
                if len == 2 {
                    tables.watch[a as usize].push(BIN | b);
                    tables.watch[b as usize].push(BIN | a);
                } else {
                    tables.watch[a as usize].push(at);
                    tables.watch[b as usize].push(at);
                }
            }
        }
    }
    Ok((tables, units, empty))
}

impl<'c, 'a> Checker<'c, 'a> {
    /// Every clause of `f` loaded, and its unit clauses set and propagated at
    /// the root. None when the units alone, or a clause with no literal, run
    /// into a conflict: then every clause follows by propagation, and the
    /// caller steps aside, as this pass does (`root-conflict`).
    pub(crate) fn new(f: &Formula, clock: &'c mut Clock<'a>) -> Result<Option<Checker<'c, 'a>>, End> {
        let (tables, units, empty) = load_checker(f, clock)?;
        let mut p = Prop::over(tables, clock, f.vars.max(0) as usize, empty);
        if p.ok {
            p.set_units(&units)?;
        }
        drop(units);
        Ok(if p.ok { Some(Checker { p }) } else { None })
    }

    /// "Not both a and b" follows by propagation alone for every b of
    /// `others`, as the checker of a `rup` step tries it: setting a true runs
    /// into a conflict, or sets b false, or b set true beside it runs into
    /// one. Literals as numbers (2 * variable, + 1 when negative). Nothing
    /// stays set. (This pass's step 5 tries its "not both" clauses so.)
    pub(crate) fn excludes(&mut self, a: Lit, others: &[Lit]) -> Result<bool, End> {
        let p = &mut self.p;
        debug_assert_eq!(p.trail.len(), p.root);
        p.clock.pay(others.len() as u64 + 1)?;
        let base = p.trail.len();
        match p.val[a as usize] {
            // false at the root: a alone runs into a conflict
            -1 => return Ok(true),
            // true at the root: every b has to be false, or fail, on its own
            1 => {}
            _ => {
                p.set(a, ASSUMED);
                if !matches!(p.propagate()?, Hit::Quiet) {
                    p.back(base);
                    return Ok(true);
                }
            }
        }
        for &b in others {
            match p.val[b as usize] {
                -1 => continue,
                1 => {
                    p.back(base);
                    return Ok(false);
                }
                _ => {}
            }
            let mark = p.trail.len();
            p.set(b, ASSUMED);
            let conflict = !matches!(p.propagate()?, Hit::Quiet);
            p.back(mark);
            if !conflict {
                p.back(base);
                return Ok(false);
            }
        }
        p.back(base);
        Ok(true)
    }

    /// The clock the checker counts its work on, for the caller's own work
    /// while the checker lives (src/structrelax.rs).
    pub(crate) fn clock(&mut self) -> &mut Clock<'a> {
        self.p.clock
    }

    /// How many literals are set now: the place `back_to` returns to.
    pub(crate) fn mark(&self) -> usize {
        self.p.trail.len()
    }

    /// Set every literal of `lits` true on trial, on top of what is set, and
    /// propagate. True: a conflict (a literal of `lits` is false already, or
    /// propagation runs into an all-false clause). What was set stays set
    /// until `back_to`; a caller that goes on after "false" has a state in
    /// which propagation is complete. (src/structrelax.rs: a pattern of a row
    /// is several literals, and two patterns are tried one on top of the
    /// other.)
    pub(crate) fn assume(&mut self, lits: &[Lit]) -> Result<bool, End> {
        let p = &mut self.p;
        p.clock.pay(lits.len() as u64 + 1)?;
        for &l in lits {
            match p.val[l as usize] {
                -1 => return Ok(true),
                0 => p.set(l, ASSUMED),
                _ => {}
            }
        }
        Ok(!matches!(p.propagate()?, Hit::Quiet))
    }

    /// Take back everything set since `mark` was read.
    pub(crate) fn back_to(&mut self, mark: usize) {
        debug_assert!(mark >= self.p.root && mark <= self.p.trail.len());
        self.p.back(mark);
    }

    /// "Not a" follows by propagation alone: setting a true runs into a
    /// conflict.
    pub(crate) fn fails(&mut self, a: Lit) -> Result<bool, End> {
        let p = &mut self.p;
        debug_assert_eq!(p.trail.len(), p.root);
        p.clock.pay(1)?;
        match p.val[a as usize] {
            -1 => Ok(true),
            1 => Ok(false),
            _ => {
                let base = p.trail.len();
                p.set(a, ASSUMED);
                let conflict = !matches!(p.propagate()?, Hit::Quiet);
                p.back(base);
                Ok(conflict)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structure::build_formula;

    fn formula(clauses: &[Vec<i32>]) -> Formula {
        let max_var = clauses.iter().flatten().map(|l| l.abs()).max().unwrap_or(0);
        let mut lits: Vec<i32> = Vec::new();
        for c in clauses {
            lits.extend_from_slice(c);
            lits.push(0);
        }
        build_formula(&lits, max_var)
    }

    fn nothing_derived(proof: Option<Writer>) -> Derived {
        Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: 0 }
    }

    /// A perfect matching on n points where every two may pair (the tool's
    /// toy): a variable for every two points, every point in exactly one
    /// pair. `counter` writes "at most one" with helper variables.
    fn toy(counter: bool, n: usize) -> Vec<Vec<i32>> {
        let mut var = std::collections::BTreeMap::new();
        for i in 0..n {
            for j in i + 1..n {
                var.insert((i, j), var.len() as i32 + 1);
            }
        }
        let mut nv = var.len() as i32;
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        for i in 0..n {
            let star: Vec<i32> = (0..n).filter(|&j| j != i).map(|j| var[&(i.min(j), i.max(j))]).collect();
            clauses.push(star.clone());
            if !counter {
                for a in 0..star.len() {
                    for b in a + 1..star.len() {
                        clauses.push(vec![-star[a], -star[b]]);
                    }
                }
            } else if star.len() > 1 {
                let s: Vec<i32> = (0..star.len() as i32 - 1).map(|k| nv + 1 + k).collect();
                nv += star.len() as i32 - 1;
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
        clauses
    }

    /// The pass on `clauses` with `room` units of work at the most.
    fn pass_units(clauses: &[Vec<i32>], room: u64, proof: Option<Writer>) -> (Res, Derived) {
        let f = formula(clauses);
        let mut derived = nothing_derived(proof);
        let stop = AtomicBool::new(false);
        let mut ticks = 1000u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.room = room;
        clock.next = STEP.min(room.saturating_add(1));
        let res = go(&f, &mut derived, &mut clock);
        assert_eq!(ticks, 1000 + res.work, "the solver's clock shows the pass's work and nothing else");
        assert_eq!(res.work, res.units / UNITS_PER_TICK);
        assert!(res.units <= room, "{} units of work past a limit of {}", res.units, room);
        (res, derived)
    }

    fn pass(clauses: &[Vec<i32>]) -> (Res, Derived) {
        pass_units(clauses, u64::MAX, None)
    }

    #[test]
    fn matching_toys() {
        for counter in [false, true] {
            for (n, want) in [(3, "root-conflict"), (4, "none"), (5, "refuted"), (6, "none"), (7, "refuted"), (8, "none"), (9, "refuted")] {
                let (res, derived) = pass(&toy(counter, n));
                assert_eq!(res.status, want, "counter={} n={}", counter, n);
                assert_eq!(derived.refuted, want == "refuted");
                if want == "refuted" {
                    // n points, each in one group of n - 1 pairs
                    assert_eq!(res.picked, Some(n));
                    assert_eq!(res.picked_sizes, Some((n - 1, n - 1)));
                    assert_eq!(derived.clauses, vec![Vec::<i32>::new()], "the empty clause and nothing else");
                } else {
                    assert!(derived.clauses.is_empty(), "nothing is derived unless the pass refutes");
                    assert_eq!((res.picked, res.proof_lines), (None, None));
                }
            }
        }
    }

    #[test]
    fn the_line_is_the_tool_s_line() {
        // `tools/pair-parity` on the same toy: status=refuted vars=10
        // clauses=35 root_units=0 rounds=1 failed=0 exclusions=30 demands=9
        // groups=5 largest_group=4 picked=5 picked_sizes=4-4 work=262
        let (res, _) = pass(&toy(false, 5));
        let line = res.line();
        assert!(line.starts_with("c structpair status=refuted vars=10 clauses=35 root_units=0 rounds=1 failed=0 exclusions=30 demands=9 groups=5 largest_group=4 picked=5 picked_sizes=4-4 proof_lines=0 watched=262 work="), "{}", line);
        // a pass that ended early says where, and only how far it came
        let (res, _) = pass_units(&toy(false, 5), 1000, None);
        let line = res.line();
        assert!(line.starts_with("c structpair status=limit where="), "{}", line);
        assert!(!line.contains(" picked=") && !line.contains(" groups="), "{}", line);
    }

    #[test]
    fn units_and_empty_clauses() {
        assert_eq!(pass(&[vec![1], vec![-1, 2], vec![-2]]).0.status, "root-conflict");
        assert_eq!(pass(&[vec![]]).0.status, "root-conflict");
        // a clause with x and not x says nothing; a literal twice counts once
        assert_eq!(pass(&[vec![1, -1], vec![1, 2, 2]]).0.status, "none");
        // a failed literal: 1 gives 2 and not 2
        let (res, derived) = pass(&[vec![-1, 2], vec![-1, -2], vec![1, 3]]);
        assert_eq!((res.status, res.failed), ("none", Some(1)));
        assert!(derived.clauses.is_empty() && derived.notes.is_empty());
        // no clause at all
        let (res, _) = pass(&[]);
        assert_eq!((res.status, res.vars, res.clauses), ("none", 0, 0));
    }

    #[test]
    fn a_charge_past_the_limit_is_refused_whole() {
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 100u64;
        let mut clock = Clock::new(&mut ticks, &stop, &short, 110);
        assert_eq!(clock.room, 10 * UNITS_PER_TICK);
        assert!(clock.pay(10 * UNITS_PER_TICK - 1).is_ok());
        assert!(clock.pay(2).is_err(), "one unit past the limit");
        assert_eq!((clock.work, clock.over), (10 * UNITS_PER_TICK - 1, Some(Why::Limit)), "not paid");
        assert!(clock.pay(0).is_err() && clock.pay(1).is_err(), "and the pass stays ended");
        assert_eq!(ticks, 109, "whole ticks only");
        // a large piece without room: refused, though smaller ones would fit
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &stop, &short, 1000);
        assert!(clock.pay(1000 * UNITS_PER_TICK + 1).is_err());
        assert_eq!(clock.work, 0);
        // the stop flag is read every STEP units, and at once by a large piece
        let raised = AtomicBool::new(true);
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &raised, &short, u64::MAX);
        assert!(clock.pay(STEP - 1).is_ok());
        assert!(clock.pay(1).is_err());
        assert_eq!(clock.over, Some(Why::Stopped));
        // ... and it is "no room" when the memory guard raised it
        let memory = || true;
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &raised, &memory, u64::MAX);
        assert!(clock.pay(STEP).is_err());
        assert_eq!(clock.over, Some(Why::NoRoom));
    }

    #[test]
    fn a_raised_stop_flag_ends_the_pass_with_nothing_derived() {
        let f = formula(&toy(true, 7));
        for (memory, want) in [(false, "stopped"), (true, "no-room")] {
            let mut derived = nothing_derived(None);
            let stop = AtomicBool::new(true);
            let mut ticks = 0u64;
            let short = move || memory;
            let res = work(&f, &mut derived, u64::MAX, &mut ticks, &stop, &short);
            assert_eq!(res.status, want);
            assert!(!derived.refuted && derived.clauses.is_empty());
            assert!(res.units <= 2 * STEP, "ended {} units after the flag went up", res.units);
        }
    }

    /// Every limit from nothing to the pass's whole work, `stride` units
    /// apart: the pass says `limit` and has derived nothing, or it says what
    /// it says with no limit, with every count the same.
    fn sweep(clauses: &[Vec<i32>], stride: u64, what: &str) {
        let (full, _) = pass(clauses);
        assert!(matches!(full.status, "refuted" | "none" | "root-conflict"), "{}: {}", what, full.status);
        let mut whole_from = None;
        let mut room = 0u64;
        loop {
            let (res, derived) = pass_units(clauses, room, None);
            if res.status == "limit" {
                assert!(whole_from.is_none(), "{}: cut at {} units after {:?} sufficed", what, room, whole_from);
                assert!(!derived.refuted && derived.clauses.is_empty(), "{}: something derived at a limit of {}", what, room);
                assert!(room < full.units, "{}: cut with room for all of it ({} of {})", what, room, full.units);
            } else {
                assert_eq!(res, full, "{}: a limit of {} units", what, room);
                assert!(room >= full.units, "{}: the whole result with {} units of {}", what, room, full.units);
                whole_from.get_or_insert(room);
            }
            if room > full.units + stride {
                break;
            }
            room += stride;
        }
        assert!(whole_from.is_some(), "{}", what);
    }

    #[test]
    fn every_limit_gives_the_limit_or_the_whole_result() {
        // unit by unit on the smallest toys of each kind and outcome
        sweep(&toy(false, 5), 1, "five points");
        sweep(&toy(false, 4), 1, "four points");
        sweep(&toy(false, 3), 1, "three points");
        sweep(&toy(true, 3), 1, "three points, counters");
        // in steps on larger ones (the steps share no factor with 8 or 4,096)
        sweep(&toy(true, 5), 7, "five points, counters");
        sweep(&toy(false, 7), 5, "seven points");
        sweep(&toy(true, 6), 37, "six points, counters");
        sweep(&toy(true, 7), 61, "seven points, counters");
    }

    #[test]
    fn large_pieces_of_work_are_paid_before_they_are_done() {
        // the kinds of formula a limit can be slipped past: one clause of
        // 100,000 literals and a unit that makes it be walked; 100,000
        // copies of one two-literal clause; a toy whose variables are
        // numbered from 300,001 (huge tables, little formula)
        let mut long: Vec<i32> = (1..=100_000).collect();
        long.push(100_001);
        let wide = vec![long, vec![-1], vec![-2, 100_001], vec![-100_001, 3]];
        let copies: Vec<Vec<i32>> = std::iter::repeat(vec![1, 2]).take(100_000).chain([vec![-1, -2], vec![1, 3], vec![2, 3]]).collect();
        let high: Vec<Vec<i32>> = toy(true, 5).iter().map(|c| c.iter().map(|&l| if l > 0 { l + 300_000 } else { l - 300_000 }).collect()).collect();
        for (clauses, what) in [(&wide, "one long clause"), (&copies, "many copies"), (&high, "high variable numbers")] {
            let (full, _) = pass(clauses);
            assert!(matches!(full.status, "refuted" | "none"), "{}: {}", what, full.status);
            for step in 0..=40u64 {
                // from nothing to a little past the whole work
                let room = full.units / 39 * step;
                let (res, derived) = pass_units(clauses, room, None);
                if res.status == "limit" {
                    assert!(!derived.refuted && derived.clauses.is_empty(), "{}", what);
                    assert!(room < full.units, "{}: cut with room for all of it", what);
                } else {
                    assert_eq!(res, full, "{}: a limit of {} units of {}", what, room, full.units);
                }
            }
        }
        // the high numbers do not change what is found
        let (plain, _) = pass(&toy(true, 5));
        let (moved, _) = pass(&high);
        assert_eq!((moved.status, moved.picked, moved.groups, moved.exclusions), (plain.status, plain.picked, plain.groups, plain.exclusions));
    }

    #[test]
    fn the_same_formula_costs_the_same_every_time() {
        let clauses = toy(true, 7);
        let (first, _) = pass(&clauses);
        for _ in 0..3 {
            assert_eq!(pass(&clauses).0, first);
        }
    }

    fn scratch_file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("sat13-structpair-{}-{}.pbp", std::process::id(), name))
    }

    #[test]
    fn the_proof_is_written_only_for_a_refutation() {
        // refuted: the tool's lines (`pair_parity.py` writes 53 for five
        // points: these 49, its heading and its three closing lines)
        let path = scratch_file("refuted");
        let clauses = toy(false, 5);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (res, mut derived) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!((res.status, res.proof_lines), ("refuted", Some(49)));
        assert!(derived.refuted);
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count(), 1 + 49, "every line is in the file before the pass says refuted:\n{}", text);
        assert_eq!(text.lines().nth(1), Some("rup 1 x1 1 x2 1 x3 1 x4 >= 1 ;"));
        assert_eq!(text.lines().nth(2), Some("rup 1 ~x1 1 ~x2 >= 1 ;"));
        assert_eq!(text.lines().last(), Some("rup >= 1 ;"));
        // the group's six "not both" lines are 37 to 42; "at most one" of
        // the first three is line 43, of all four line 44
        assert!(text.contains("\npol 37 1 * 38 + 40 + 2 d ;\npol 43 2 * 39 + 41 + 42 + 3 d ;\n"), "at most one, built up:\n{}", text);
        drop(derived.proof.take());
        // nothing found, and every limit short of the whole work: only the
        // stage's heading is in the file
        let (full, _) = pass(&clauses);
        for (clauses, room) in [(toy(false, 4), u64::MAX), (toy(false, 3), u64::MAX), (toy(false, 5), full.units - 1), (toy(false, 5), full.units / 2)] {
            let path = scratch_file("not-refuted");
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (res, mut derived) = pass_units(&clauses, room, Some(w));
            assert_ne!(res.status, "refuted");
            assert!(!derived.refuted && derived.clauses.is_empty());
            drop(derived.proof.take());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "status {}", res.status);
            let _ = std::fs::remove_file(&path);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_proof_line_that_cannot_be_written_means_no_refutation() {
        // a file that takes no byte: the lines sit in the writer's buffer
        // until the pass sends them, and that fails
        let clauses = toy(false, 5);
        let w = Writer::create("/dev/full", clauses.len() as u64).expect("/dev/full opens");
        let (res, derived) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!((res.status, res.place), ("proof-failed", "proof"), "{}", res.line());
        assert!(!derived.refuted && derived.clauses.is_empty(), "no empty clause without its proof");
        assert!(derived.proof.as_ref().unwrap().failed, "and the stage is told");
        assert_eq!((res.picked, res.proof_lines), (None, None));
        // a writer that failed before the pass: nothing is tried
        let mut w = Writer::create("/dev/full", clauses.len() as u64).unwrap();
        w.failed = true;
        let (res, derived) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!(res.status, "proof-failed");
        assert!(!derived.refuted && derived.clauses.is_empty());
    }

    #[test]
    fn two_sorted_lists_as_one() {
        let mut out = Vec::with_capacity(8);
        assert_eq!(union_sorted(&[2, 5, 9], &[1, 5, 9, 12], Some(&mut out)), 5);
        assert_eq!(out, vec![1, 2, 5, 9, 12]);
        assert_eq!(union_sorted(&[], &[4], None), 1);
        assert_eq!(union_sorted(&[4, 6], &[], None), 2);
    }

    /// Step 4 as the Python tool writes it: a row is one number with a bit
    /// for every variable, and the groups that went into it are carried
    /// along as a second number.
    fn eliminate_plainly(groups: &[Vec<Lit>]) -> Option<Vec<u32>> {
        let mut pivots: std::collections::BTreeMap<u32, (u64, bool, u128)> = std::collections::BTreeMap::new();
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
                return Some((0..groups.len() as u32).filter(|&i| comb >> i & 1 == 1).collect());
            }
        }
        None
    }

    #[test]
    fn elimination_picks_the_groups_the_plain_way_picks() {
        // many small random systems: groups of two to five literals over a
        // few variables
        let mut seed = 12345u64;
        let mut next = move |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let stop = AtomicBool::new(false);
        let short = || false;
        let (mut with, mut without) = (0, 0);
        for round in 0..3000 {
            let nv = 4 + next(40) as usize;
            let count = 1 + next(100) as usize;
            let mut lists: Vec<Vec<Lit>> = Vec::new();
            for _ in 0..count {
                let mut g: Vec<Lit> = Vec::new();
                for _ in 0..2 + next(4) {
                    let v = 1 + next(nv as u64) as u32;
                    if !g.iter().any(|&x| x >> 1 == v) {
                        g.push(2 * v + next(2) as u32);
                    }
                }
                g.sort_unstable();
                // (the pass keeps a group once: so here)
                if !lists.contains(&g) {
                    lists.push(g);
                }
            }
            let mut ticks = 0u64;
            let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            // the tables of a formula with `nv` variables and no clause
            let (_, mut later, _, _) = load(&build_formula(&[], nv as i32), &mut clock).ok().unwrap();
            let mut groups = Groups { lits: Table::new(), start: Table::new(), slots: Table(vec![0; 64]), hash: Table::new(), cells: Table::new() };
            groups.start.push(0);
            for g in &lists {
                assert!(groups.insert(g, &mut later.member, &mut clock).ok().unwrap(), "round {}: a new group", round);
                assert!(!groups.insert(g, &mut later.member, &mut clock).ok().unwrap(), "round {}: the same group again", round);
            }
            assert_eq!(groups.len(), lists.len());
            let got = eliminate(&groups, nv, &mut later, &mut clock).ok().unwrap().map(|ids| ids.to_vec());
            assert_eq!(got, eliminate_plainly(&lists), "round {}", round);
            if let Some(ids) = &got {
                assert!(adds_up(&groups, ids, &mut later.times, &mut clock).ok().unwrap(), "round {}", round);
                with += 1;
            } else {
                without += 1;
            }
        }
        assert!(with > 300 && without > 300, "{} with a contradiction, {} without", with, without);
    }

    /// Whether some assignment of `vars` variables satisfies every clause.
    fn has_model(vars: usize, clauses: &[Vec<i32>]) -> bool {
        (0u32..1 << vars).any(|m| clauses.iter().all(|c| c.iter().any(|&l| (m >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0))))
    }

    #[test]
    fn what_the_pass_refutes_has_no_model() {
        // Small random formulas made of the pass's own material: groups
        // "exactly one of these literals", each written as one clause and a
        // "not both" clause for every two. Every formula the pass says it
        // refutes (by the pairing argument, or by failed literals) is tried
        // on all its assignments. Two kinds, three of the first to one of
        // the second:
        //   - four to seven points and a variable for a link between two of
        //     them (at least four links a point), a group for every point, a
        //     quarter of the variables flipped: every variable is in two
        //     groups, so an odd number of points has no model;
        //   - loose groups over a few variables, and sometimes one more
        //     clause: most have a model, the rest fall to failed literals.
        let mut seed = 0x5eed_1234_abcd_0001u64;
        let mut next = move |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let exactly_one = |g: &[i32], clauses: &mut Vec<Vec<i32>>| {
            clauses.push(g.to_vec());
            for a in 0..g.len() {
                for b in a + 1..g.len() {
                    clauses.push(vec![-g[a], -g[b]]);
                }
            }
        };
        let (mut refuted, mut root, mut none, mut with_model) = (0, 0, 0, 0);
        for round in 0..4000 {
            let mut clauses: Vec<Vec<i32>> = Vec::new();
            let vars;
            if round % 4 != 3 {
                let points = 4 + next(4) as usize;
                let mut links: Vec<(usize, usize)> = Vec::new();
                let mut degree = vec![0; points];
                while links.len() < 16 {
                    let Some(a) = (0..points).find(|&a| degree[a] < 4) else { break };
                    let b = (a + 1 + next(points as u64 - 1) as usize) % points;
                    links.push((a, b));
                    degree[a] += 1;
                    degree[b] += 1;
                }
                vars = links.len();
                let sign: Vec<i32> = (0..vars).map(|_| if next(4) == 0 { -1 } else { 1 }).collect();
                for point in 0..points {
                    let g: Vec<i32> = (0..vars).filter(|&e| links[e].0 == point || links[e].1 == point).map(|e| sign[e] * (e as i32 + 1)).collect();
                    exactly_one(&g, &mut clauses);
                }
            } else {
                vars = 4 + next(8) as usize;
                for _ in 0..2 + next(7) {
                    let mut g: Vec<i32> = Vec::new();
                    for _ in 0..2 + next(3) {
                        let v = 1 + next(vars as u64) as i32;
                        if !g.iter().any(|&x| x.abs() == v) {
                            g.push(if next(4) == 0 { -v } else { v });
                        }
                    }
                    exactly_one(&g, &mut clauses);
                }
                if next(3) == 0 {
                    let (a, b) = (1 + next(vars as u64) as i32, 1 + next(vars as u64) as i32);
                    clauses.push(if a == b { vec![a] } else { vec![a, -b] });
                }
            }
            let (res, derived) = pass(&clauses);
            let model = has_model(vars, &clauses);
            with_model += model as u32;
            match res.status {
                "refuted" => {
                    assert!(!model, "round {}: refuted, and the formula has a model: {:?}", round, clauses);
                    assert!(derived.refuted);
                    refuted += 1;
                }
                "root-conflict" => {
                    assert!(!model, "round {}: root-conflict, and the formula has a model: {:?}", round, clauses);
                    assert!(!derived.refuted && derived.clauses.is_empty());
                    root += 1;
                }
                "none" => {
                    assert!(!derived.refuted && derived.clauses.is_empty());
                    none += 1;
                }
                other => panic!("round {}: status {}", round, other),
            }
        }
        assert!(refuted > 100 && root > 100 && none > 100 && with_model > 500, "{} refuted, {} root-conflict, {} none; {} with a model", refuted, root, none, with_model);
        eprintln!("{} refuted, {} root-conflict, {} none; {} with a model", refuted, root, none, with_model);
    }

    #[test]
    fn the_count_of_the_claim_catches_a_wrong_pick() {
        // three groups over the pairs of three points: every variable twice,
        // three ones. Two of them are no contradiction, and neither are the
        // three with one literal negated (an even number of ones)
        let stop = AtomicBool::new(false);
        let short = || false;
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        let (_, mut later, _, _) = load(&build_formula(&[], 3), &mut clock).ok().unwrap();
        let mut groups = Groups { lits: Table::new(), start: Table::new(), slots: Table(vec![0; 64]), hash: Table::new(), cells: Table::new() };
        groups.start.push(0);
        for g in [[code(1), code(2)], [code(1), code(3)], [code(2), code(3)], [code(2), code(-3)]] {
            groups.insert(&g, &mut later.member, &mut clock).ok().unwrap();
        }
        assert!(adds_up(&groups, &[0, 1, 2], &mut later.times, &mut clock).ok().unwrap());
        assert!(!adds_up(&groups, &[0, 1], &mut later.times, &mut clock).ok().unwrap());
        assert!(!adds_up(&groups, &[0, 1, 3], &mut later.times, &mut clock).ok().unwrap());
        assert!(later.times.iter().all(|&t| !t), "the scratch table is left clean");
    }

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: the room for the empty clause and its kept line is asked
        // before the first line of the refutation; a "no" ends the pass as
        // no-room, with nothing in the proof and nothing handed over
        use crate::structure::RefuseRoomFor;
        let path = scratch_file("no-room-for-the-empty-clause");
        for counter in [false, true] {
            let clauses = toy(counter, 5);
            for proof in [false, true] {
                let w = proof.then(|| Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap());
                let refuse = RefuseRoomFor::from(1);
                let (res, mut derived) = pass_units(&clauses, u64::MAX, w);
                assert_eq!(refuse.asked(), 1);
                drop(refuse);
                assert_eq!((res.status, res.place), ("no-room", "proof"), "counter={}: {}", counter, res.line());
                assert!(!derived.refuted && derived.clauses.is_empty());
                if let Some(w) = derived.proof.take() {
                    assert!(!w.refuted && w.core.is_empty());
                    drop(w);
                    assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "only the stage's heading");
                }
                // with the room there, refuted with the same work
                let (again, _) = pass_units(&clauses, u64::MAX, None);
                assert_eq!((again.status, again.units), ("refuted", res.units), "counter={}", counter);
            }
        }
        let _ = std::fs::remove_file(&path);
    }
}
