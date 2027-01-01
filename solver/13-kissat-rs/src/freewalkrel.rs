//! Not in kissat (bead SAT-playground-d96.102; README, "A walk over
//! equivalence relations"; CONVENTIONS, "The walk over equivalence
//! relations"; option `freewalkrel`, on by default since 2026-12-24): a local
//! search before the search for formulas whose choices are equivalence relations.
//!
//! The free-choice walk (src/freewalk.rs) moves members of exactly-one
//! constraints. Some formulas hold no such choice: they say which elements
//! belong together. For every two elements a and b of a set there is one
//! variable e(a, b), "a and b are in the same class", and for every three
//! elements the three clauses "two of the three pairs together give the
//! third" (transitivity), so the true variables are an equivalence relation.
//! The social golfer formulas of the 2023 track named `ContextModel` are
//! written that way: a relation a week over the players, clauses "this pair
//! is not together in both of these weeks" between the relations, and a
//! counter per player that fixes the size of its class.
//!
//! What the step does, on the input as parsed:
//!
//! 1. *The reading* finds the relations by their transitivity clauses alone:
//!    three variables with all three clauses (-x -y z), (-x -z y), (-y -z x)
//!    are a triangle; the variables connected through triangles are one
//!    relation; with C(n, 2) of them the n elements are the n sets of n - 1
//!    variables that share an element. Every clause over pair variables only
//!    must be a transitivity clause, a clause (-e -e') between two relations
//!    (a *cross clause*: not both pairs), a unit e (the pair is fixed
//!    together) or the clause of all the pairs of one element. Any other
//!    such clause, and the step reads nothing. The reading goes by literal
//!    (bead SAT-playground-d96.124): a pair may be written as "apart" (x' =
//!    -x: (x' -y z), (x' -z y), (-y -z -x')). Its literal "together" is the
//!    sign it has less often in the clauses of three literals, a triangle's
//!    clauses hold one such literal each, and the other clauses' kinds go by
//!    those literals; where the triangles make no relation, the candidates in
//!    none are turned the other way once and read again, when a test on the
//!    first try's triangles and counts leaves room for relations to come of
//!    it (`second_can_read`). (Until 2026-12-31 only clauses with exactly one
//!    positive literal were read, and a pair written as "apart" hid its
//!    relation.)
//! 2. *The class size* is not read from an encoding. For the divisors s of
//!    n, the least first, the reading puts the elements of every relation
//!    into classes of s, sets every pair variable accordingly, and runs unit
//!    propagation over the clauses that hold another variable. The size is
//!    the least s that gives no conflict and a value to every variable: the
//!    other variables are then computed from the relations, and in the
//!    walk's states the clauses that are false are cross clauses. (A larger
//!    size may pass the test too: the social golfer formulas count "at
//!    least s - 1 partners", which a class of s + 1 meets.)
//! 3. *The walk* keeps classes of exactly s in every relation. A move
//!    exchanges two elements of two classes of one relation; its price is
//!    the change in the number of false cross clauses, read off a table of
//!    how many cross partners of each pair are true. A step takes a false
//!    cross clause at random, tries the exchanges of the elements of its two
//!    pairs in their two relations, and takes the best that is not tabu (an
//!    exchange of the same two elements in the same relation is tabu for
//!    some steps after it was made, unless it leaves fewer false clauses
//!    than ever); one step in twenty takes a random one. After 2,000 steps
//!    without a new best the walk goes back to its best state and makes
//!    three random exchanges. This is the search of `tools/golfer-swap`.
//! 4. With no false cross clause left, the other variables are computed by
//!    unit propagation again and the assignment is checked against every
//!    clause of the input. Only then is it a model (`solver.freewalk.model`,
//!    the slot of the free-choice walk's models).
//!
//! The step derives nothing and writes no proof line: where it finds no
//! model the run goes on as without it, with the work clock higher by the
//! step's work. Soundness rests on the last check alone.
//!
//! Work: one clock; every pass over the formula is paid before it runs
//! (`UNITS_PER_TICK` units a tick), every step of the walk before it is made
//! (`STEP_UNITS_PER_TICK`). The reading has a limit of its own
//! (`freewalkrelreadticks`); the walk has a budget of its own
//! (`freewalkrelticks`, 7.2G ticks, about five minutes: the owner's decision
//! of 2026-12-24, bead SAT-playground-d96.121; with 0 it is the budget of a
//! free-choice walk that read a table, `freewalkswapticks`, or
//! `freewalkticks` when that is 0 too, which it was until then), and what
//! follows a find, the propagation and the check, is paid out of that
//! budget too. The walk leaves a part of it untouched for them
//! (`kept=` on the step's line: four times what the propagation took when
//! the class size was tried, and the check); a propagation that needs more
//! than the budget has left ends the step with no model (`status=walked
//! end=budget at=values`). A signal that ends the run while the step is at
//! work finds the step's counters in `solver.relwalk`, and the exit path
//! prints them (`status=interrupted during=reading|walk|values`). Memory: every table is asked of the memory guard before it is made
//! (`room::would_fit`, which counts no "no": a counted one would raise the
//! stage's stop flag and end the free-choice reading that follows); no table
//! grows. Without room the step ends as `no-room` and the run goes on.

use crate::internal::Solver;
use crate::structure::Formula;
use std::sync::atomic::{AtomicBool, Ordering};

/// Units of the reading's work (one item read or written each) to a tick. At
/// 16 the reading took 13 to 14 ns a tick on the two target formulas, where
/// a tick of the free-choice walk's swap moves on the same puzzle written as
/// tables takes 43 ns on the same core (2026-12-23). 32 leaves the reading's
/// tick at two thirds of that on these small formulas; in large tables an
/// access costs more.
pub const UNITS_PER_TICK: u64 = 32;
/// Units of the walk's work to a tick. At 8 the walk made 44.1 million ticks
/// a second on `ContextModel_output_8_4_8`, where the swap moves make 23.3
/// million on `TableModel_output_8_4_8` on the same core. With 16 a tick of
/// the two walks costs the same, so a budget in ticks is the same time for
/// both (they shared `freewalkswapticks` until 2026-12-24; the walk here has
/// `freewalkrelticks` since).
pub const STEP_UNITS_PER_TICK: u64 = 16;

const NONE: u32 = u32::MAX;
/// The mark in step 1's table of signs (`read_with`) of a variable whose two
/// counts both stopped at the counters' limit and that `Over` lost, until
/// `exact_ties` decides it.
const TIED: u8 = 3;
/// Step 1's table of the counts past the counters' limit (`Over`): its slots,
/// the variables it keeps at the most (half of the slots, so that a free slot
/// is near), and the slots it looks at for one variable at the most.
const OVER_BITS: u32 = 9;
const OVER_SLOTS: usize = 1 << OVER_BITS;
const OVER_KEEP: usize = OVER_SLOTS / 2;
const OVER_PROBE: usize = 16;
/// The most elements a relation may have (its tables hold n * n entries).
const MAX_ELEMENTS: usize = 2048;
/// The largest count the test before the second try tells apart: a pair of
/// a relation of the most elements has its literal "apart" in 2 (n - 2)
/// clauses (`second_can_read`).
const LESSER_CAP: usize = 2 * (MAX_ELEMENTS - 2);
/// Steps without a new best before the walk goes back to its best state.
const STABLE: u64 = 2000;
/// Random exchanges after going back.
const PERTURB: usize = 3;
/// Steps in a thousand that take a random exchange.
const NOISE: u64 = 50;

/// The step's place in the solver (`solver.relwalk`).
#[derive(Default)]
pub struct RelWalk {
    /// A model was built and checked; it is in `solver.freewalk.model`.
    pub built: bool,
    pub status: &'static str,
    /// The step's work, in ticks: the reading, and the walk when there was one.
    pub work: u64,
    /// What the step's line says. It is kept here, as plain numbers, because
    /// a signal can end the run while the step is at work, and the exit path
    /// then prints the line of a step that never returned (`report`).
    told: Told,
    /// The solver's tick count and the time when the step began.
    begin: u64,
    started: Option<std::time::Instant>,
}

/// What a run of the step did so far, for its line.
#[derive(Default)]
struct Told {
    /// 0: the step did not begin; 1: the reading; 2: the walk; 3: the values
    /// of the other variables and the check; 4: the step ended and printed
    /// its line.
    phase: u8,
    /// The reading's fields; `relations` is 0 until a relation was read.
    relations: u64,
    elements: u64,
    class: u64,
    pairs: u64,
    cross: u64,
    fixed: u64,
    read_work: u64,
    read_ms: u64,
    /// What became of the reading's second try (`read_with`); printed only
    /// when not 0.
    second: Second,
    /// What the walk leaves of its budget for the values and the check.
    kept: u64,
    /// The walk began; its counters, as of its last 256th step or its end.
    walked: bool,
    steps: u64,
    trials: u64,
    swaps: u64,
    perturbs: u64,
    start_false: u64,
    best: u64,
    falses: u64,
    /// The walk reached a state with no false cross clause.
    zero: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Why {
    /// The formula holds no relations the step reads; where the reading stopped.
    Not(&'static str),
    Budget,
    Stopped,
    NoRoom,
}

struct Clock<'a> {
    ticks: &'a mut u64,
    budget: u64,
    stop: &'a AtomicBool,
    per_tick: u64,
    units: u64,
    last: u64,
}

impl<'a> Clock<'a> {
    fn new(ticks: &'a mut u64, budget: u64, stop: &'a AtomicBool, per_tick: u64) -> Clock<'a> {
        let last = *ticks;
        Clock { ticks, budget, stop, per_tick, units: 0, last }
    }

    /// Pay for `n` units before they are done. A charge the budget does not
    /// cover is refused whole; the stop flag is read at every large charge
    /// and every 512 ticks.
    #[inline]
    fn pay(&mut self, n: u64) -> Result<(), Why> {
        let u = self.units.saturating_add(n);
        let t = self.ticks.saturating_add(u / self.per_tick);
        if t > self.budget {
            return Err(Why::Budget);
        }
        *self.ticks = t;
        self.units = u % self.per_tick;
        if n >= 4096 || t - self.last >= 512 {
            self.last = t;
            if self.stop.load(Ordering::Relaxed) {
                return Err(Why::Stopped);
            }
        }
        Ok(())
    }

    /// Pay for `bytes` of a table that is about to be made: a tick a cache
    /// line.
    fn pay_bytes(&mut self, bytes: u64) -> Result<(), Why> {
        self.pay(bytes.saturating_mul(self.per_tick) / 64 + 1)
    }
}

/// A table of the step: a list that never grows and is given back small
/// (cut down to a page before it is freed, so that the allocator's mark for
/// "a block with a mapping of its own" stays where it was; src/structweigh.rs
/// has the measurement).
struct Table<T>(Vec<T>);

const GIVEN_BACK: usize = 4096;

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

#[cfg(test)]
thread_local! {
    /// Tests: how many memory questions are still answered by the memory
    /// guard; the next one is answered "no" (None: every one is asked).
    static ROOM_LEFT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// The memory guard's answer for `bytes` more, without a "no" being counted
/// (a counted one would raise the stop flag of the stage around the step).
fn fits(bytes: u64) -> bool {
    #[cfg(test)]
    {
        let refused = ROOM_LEFT.with(|c| match c.get() {
            Some(0) => true,
            Some(k) => {
                c.set(Some(k - 1));
                false
            }
            None => false,
        });
        if refused {
            return false;
        }
    }
    crate::room::would_fit(bytes)
}

/// An empty table with room for `n` entries. In this order: its bytes are
/// paid (a tick a cache line: it will be filled), the memory guard is asked,
/// the table is made. So a budget that is used up makes no table and asks no
/// question (Codex review round 2: with no budget left the walk still made
/// and filled its ten tables before its first charge refused the work).
fn room_for<T>(n: usize, ck: &mut Clock) -> Result<Table<T>, Why> {
    let bytes = (n as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    ck.pay_bytes(bytes)?;
    if !fits(bytes) {
        return Err(Why::NoRoom);
    }
    let mut v: Vec<T> = Vec::new();
    if v.try_reserve_exact(n).is_err() {
        return Err(Why::NoRoom);
    }
    Ok(Table(v))
}

/// Room for one more entry in a table that grows as it is filled: when it is
/// full, a table twice its size (1024 entries at the least) is paid and asked
/// of the memory guard before it is taken, as `room_for` does for a table of
/// its own.
fn grow<T>(t: &mut Table<T>, ck: &mut Clock) -> Result<(), Why> {
    if t.len() < t.capacity() {
        return Ok(());
    }
    let want = (2 * t.capacity()).max(1024);
    let bytes = (want as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    ck.pay_bytes(bytes)?;
    if !fits(bytes) {
        return Err(Why::NoRoom);
    }
    if t.0.try_reserve_exact(want - t.len()).is_err() {
        return Err(Why::NoRoom);
    }
    Ok(())
}

fn filled<T: Clone>(n: usize, value: T, ck: &mut Clock) -> Result<Table<T>, Why> {
    let mut t = room_for(n, ck)?;
    t.resize(n, value);
    Ok(t)
}

/// The index of the pair (a, b), a != b, among the C(n, 2) pairs of n elements.
#[inline]
fn tri(n: usize, a: usize, b: usize) -> usize {
    let (a, b) = if a < b { (a, b) } else { (b, a) };
    a * (2 * n - a - 1) / 2 + (b - a - 1)
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03);
        r.next();
        r.next();
        r
    }
    #[inline]
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    #[inline]
    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 11) % n.max(1) as u64) as usize
    }
}

/// What the reading found.
struct Rel {
    nv: usize,
    /// Elements of every relation.
    n: usize,
    nrel: usize,
    /// C(n, 2), the pairs of one relation.
    npairs: usize,
    /// The class size.
    s: usize,
    /// [relation * npairs + tri(a, b)] -> the pair's literal "a and b are
    /// together": its variable, with the sign the transitivity clauses give
    /// it (negative where the formula writes the pair as "apart").
    pair_lit: Table<i32>,
    /// [tri(a, b)] -> a and b.
    ends: Table<[u32; 2]>,
    /// The cross clauses of each pair: [pair] -> the first entry of `cross`.
    cross_start: Table<u32>,
    /// (the other pair, the clause's number).
    cross: Table<[u32; 2]>,
    /// [clause number] -> its two pairs.
    cross_pairs: Table<[u32; 2]>,
    /// [relation * n + element] -> the least element fixed together with it
    /// by units (itself when none).
    pin_root: Table<u32>,
    /// [relation * n + element]: fixed together with another; never moved.
    pinned: Table<bool>,
    /// Per clause: 1 when the propagation does not read it (a clause over
    /// pair variables only, or a tautology's empty slot).
    skip: Table<u8>,
    /// Per variable: it occurs in a clause.
    seen: Table<u8>,
    /// The literals of the clauses the propagation reads.
    active_lits: u64,
    /// Units on pair variables.
    pins: usize,
    /// The most cross clauses of one pair.
    maxdeg: usize,
    /// The ticks the propagation took when the class size was tried.
    trial: u64,
}

impl Rel {
    #[inline]
    fn pair(&self, rel: usize, a: usize, b: usize) -> usize {
        rel * self.npairs + tri(self.n, a, b)
    }
}

/// The clauses of three literals, in order.
fn each_ternary(f: &Formula, mut g: impl FnMut(&[i32])) {
    for i in 0..f.len() {
        let c = f.clause(i);
        if c.len() == 3 {
            g(c);
        }
    }
}

/// A bucket for a set of three variables (no seed: the same in every run).
#[inline]
fn set_bucket(r: &[u32; 4], mask: usize) -> usize {
    let h = (r[0] as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (r[1] as u64).wrapping_mul(0xC2B2_AE3D_27D4_EB4F) ^ (r[2] as u64).wrapping_mul(0x1656_67B1_9E37_79F9);
    ((h ^ (h >> 29)) as usize) & mask
}

/// The two other pairs of a triangle.
#[inline]
fn others(t: &[u32; 4], pid: &[u32], p: usize) -> (usize, usize) {
    let (a, b, c) = (pid[t[0] as usize] as usize, pid[t[1] as usize] as usize, pid[t[2] as usize] as usize);
    if a == p {
        (b, c)
    } else if b == p {
        (a, c)
    } else {
        (a, b)
    }
}

#[cfg(test)]
thread_local! {
    /// Tests: the parent links `find` followed.
    static LINKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The root of `x` in a forest of parent links, the path halved on the way.
/// Two units a link, paid as it is followed: a long path costs what it
/// takes, and the clock's look at the stop flag is reached. (Codex review
/// round 3: 200,000 repeated units over a chain of fixed pairs followed 25
/// million links that no charge covered.)
fn find(root: &mut [u32], mut x: usize, ck: &mut Clock) -> Result<usize, Why> {
    loop {
        ck.pay(2)?;
        #[cfg(test)]
        LINKS.with(|c| c.set(c.get() + 1));
        let p = root[x] as usize;
        if p == x {
            return Ok(x);
        }
        let g = root[p] as usize;
        root[x] = g as u32;
        x = g;
    }
}

/// Step 1's counts past the two-byte counters' limit (`read_with`): for a
/// variable whose count of a sign has reached 65,535, its occurrences of
/// that sign after it, in a table on the stack of `OVER_SLOTS` slots that
/// keeps `OVER_KEEP` variables at the most, each in one of the `OVER_PROBE`
/// slots from its own, so that an occurrence looks at `OVER_PROBE` slots at
/// the most, whatever the formula. So the two counts of a variable that both
/// reach the limit are known in full after the one pass of step 1, and a
/// formula with no count at the limit does nothing more than before. The
/// occurrences are literals of that pass, which is paid for every literal;
/// the table asks no memory. A variable that finds the table full, or no free
/// slot among its `OVER_PROBE`, is not kept (`get` says None), and if both its
/// counts reach the limit it is counted again in full (`exact_ties`).
struct Over {
    /// [slot] -> its variable, or 0 for a free slot (open addressing, the
    /// next slot after a taken one)
    key: [u32; OVER_SLOTS],
    /// [slot] -> the occurrences of the positive and of the negative literal
    /// past the limit
    past: [[u64; 2]; OVER_SLOTS],
    /// The variables it keeps at the most (`OVER_KEEP`, fewer in tests).
    cap: usize,
    used: usize,
}

#[cfg(test)]
thread_local! {
    /// Tests: how many variables `Over` keeps at the most.
    static OVER_CAP: std::cell::Cell<usize> = const { std::cell::Cell::new(OVER_KEEP) };
}

impl Over {
    fn new() -> Over {
        #[cfg(test)]
        let cap = OVER_CAP.with(|c| c.get()).min(OVER_KEEP);
        #[cfg(not(test))]
        let cap = OVER_KEEP;
        Over { key: [0; OVER_SLOTS], past: [[0; 2]; OVER_SLOTS], cap, used: 0 }
    }

    #[inline]
    fn home(v: u32) -> usize {
        ((v as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - OVER_BITS)) as usize
    }

    /// One more occurrence of sign `s` (0 positive, 1 negative) of `v` past
    /// the limit.
    #[cold]
    #[inline(never)]
    fn add(&mut self, v: u32, s: usize) {
        let mut i = Self::home(v);
        for _ in 0..OVER_PROBE {
            if self.key[i] == v {
                self.past[i][s] += 1;
                return;
            }
            if self.key[i] == 0 {
                if self.used < self.cap {
                    self.key[i] = v;
                    self.past[i] = [0, 0];
                    self.past[i][s] = 1;
                    self.used += 1;
                }
                return;
            }
            i = (i + 1) % OVER_SLOTS;
        }
    }

    /// The occurrences of each sign of `v` past the limit, or None for a
    /// variable the table does not keep.
    fn get(&self, v: u32) -> Option<[u64; 2]> {
        let mut i = Self::home(v);
        for _ in 0..OVER_PROBE {
            if self.key[i] == v {
                return Some(self.past[i]);
            }
            if self.key[i] == 0 {
                return None;
            }
            i = (i + 1) % OVER_SLOTS;
        }
        None
    }
}

#[cfg(test)]
thread_local! {
    /// Tests: the variables whose two counts both reached the limit, decided
    /// from `Over` and by `exact_ties`.
    static TIES_SEEN: std::cell::Cell<[u64; 2]> = const { std::cell::Cell::new([0, 0]) };
}

/// Step 1 of the reading (`read_with`) for the variables `tv` (in increasing
/// order, each marked `TIED` in `ori`) whose two counts both stopped at the
/// two-byte counters' limit and that `Over` does not keep: both counts again,
/// in full, over the clauses of three literals. A variable whose two counts differ is a candidate, its
/// literal "together" the sign it has less often (both counts are 65,535 or
/// more, so the other conditions hold); with both as often it is none.
/// Returns how many became candidates. Its tables hold an entry for each
/// tied variable only: a variable's place among them is found by halving,
/// paid at each literal of one.
fn exact_ties(f: &Formula, tv: &[u32], ori: &mut [u8], n3: u64, ck: &mut Clock) -> Result<usize, Why> {
    #[cfg(test)]
    TIES_AT.with(|c| c.set([*ck.ticks, 0, 0]));
    let mut exact: Table<[u64; 2]> = filled(tv.len(), [0, 0], ck)?;
    let halving = (usize::BITS - tv.len().leading_zeros()) as u64 + 1;
    ck.pay(2 * f.len() as u64 + 8 * n3 + 1)?;
    for i in 0..f.len() {
        let c = f.clause(i);
        if c.len() != 3 {
            continue;
        }
        for &l in c {
            let v = l.unsigned_abs();
            if ori[v as usize] == TIED {
                ck.pay(halving)?;
                if let Ok(s) = tv.binary_search(&v) {
                    exact[s][(l < 0) as usize] += 1;
                }
            }
        }
    }
    ck.pay(tv.len() as u64 + 1)?;
    let mut added = 0usize;
    for (s, &v) in tv.iter().enumerate() {
        let [p, q] = exact[s];
        ori[v as usize] = if p < q {
            1
        } else if q < p {
            2
        } else {
            0
        };
        added += (p != q) as usize;
    }
    #[cfg(test)]
    TIES_AT.with(|c| c.set([c.get()[0], *ck.ticks, added as u64]));
    Ok(added)
}

#[cfg(test)]
thread_local! {
    /// Tests: the ticks when `exact_ties` began and ended, and how many
    /// candidates it made.
    static TIES_AT: std::cell::Cell<[u64; 3]> = const { std::cell::Cell::new([0, 0, 0]) };
}

/// Step 2 of the reading (`read_with`): the triangles over the candidates of
/// `ori` (step 1), each as its three variables in order and a 0. With `near`
/// (the pair numbers of the triangles a first try found, NONE for a variable
/// in none) only the clauses with a variable in one of those are read: a
/// pair variable turned the other way has its triangles with pairs found
/// already. The records are made in one pass, into a list that grows as it
/// is filled. With the triangles, without `near`, the number of sets whose
/// records are exactly one that agrees three times and two at two places
/// (the test before a second try reads it: `second_can_read`).
fn triangles(f: &Formula, ori: &[u8], near: Option<&[u32]>, n3: u64, ck: &mut Clock) -> Result<(Table<[u32; 4]>, u64), Why> {
    // the clauses over three candidates whose literals agree with the
    //    candidates' signs "together" once (a clause of a triangle: one
    //    literal "together" and two "apart") or three times (the fourth
    //    clause of a parity constraint over the three variables: the set is
    //    then no triangle). A record holds the three variables in order and
    //    the place of the agreeing literal, or 3 where all three agree. Three
    //    records of one set with the agreeing literal at its three places,
    //    and no fourth, are a triangle. One pass: the list grows as it is
    //    filled, each size paid and asked of the memory guard before it is
    //    taken (`grow`)
    let nc = f.len();
    ck.pay(2 * nc as u64 + 8 * n3 + 1)?;
    let mut recs: Table<[u32; 4]> = room_for(0, ck)?;
    for i in 0..nc {
        let c = f.clause(i);
        if c.len() != 3 {
            continue;
        }
        // (each variable looked up only when the ones before it are candidates)
        let o0 = ori[c[0].unsigned_abs() as usize];
        if o0 == 0 {
            continue;
        }
        let o1 = ori[c[1].unsigned_abs() as usize];
        if o1 == 0 {
            continue;
        }
        let o2 = ori[c[2].unsigned_abs() as usize];
        if o2 == 0 {
            continue;
        }
        if let Some(pid) = near {
            ck.pay(3)?;
            if pid[c[0].unsigned_abs() as usize] == NONE && pid[c[1].unsigned_abs() as usize] == NONE && pid[c[2].unsigned_abs() as usize] == NONE {
                continue;
            }
        }
        let o = [o0, o1, o2];
        let agree = |j: usize| (c[j] > 0) == (o[j] == 1);
        let k = agree(0) as u32 + agree(1) as u32 + agree(2) as u32;
        if k != 1 && k != 3 {
            continue;
        }
        let mut r = [(c[0].unsigned_abs(), agree(0)), (c[1].unsigned_abs(), agree(1)), (c[2].unsigned_abs(), agree(2))];
        r.sort_unstable();
        // (a variable twice in one clause cannot be: the formula's clauses hold each once)
        let which = if k == 3 { 3 } else { r.iter().position(|x| x.1).unwrap() as u32 };
        ck.pay(4)?;
        grow(&mut recs, ck)?;
        recs.push([r[0].0, r[1].0, r[2].0, which]);
    }
    let m3c = recs.len();
    if m3c < 12 {
        return Err(Why::Not("triangles"));
    }
    // a triangle is three clauses over one set of three variables: a table
    // of buckets counts the records of the sets that fall in each, and the
    // records whose bucket holds fewer than three are left out before the
    // sort (a record of a set with three is never left out)
    let nbuckets = (2 * m3c).next_power_of_two();
    let mut bucket: Table<u8> = filled(nbuckets, 0, ck)?;
    ck.pay(8 * m3c as u64 + 1)?;
    for r in recs.iter() {
        let h = set_bucket(r, nbuckets - 1);
        bucket[h] = bucket[h].saturating_add(1);
    }
    let mut kept = 0usize;
    for i in 0..recs.len() {
        let r = recs[i];
        if bucket[set_bucket(&r, nbuckets - 1)] >= 3 {
            recs[kept] = r;
            kept += 1;
        }
    }
    recs.truncate(kept);
    drop(bucket);
    if kept < 12 {
        return Err(Why::Not("triangles"));
    }
    let log = (usize::BITS - kept.leading_zeros()) as u64;
    ck.pay(4 * kept as u64 * (log + 2) + 1)?;
    recs.sort_unstable();
    let mut nt = 0usize;
    let mut i = 0usize;
    // the sets that become a triangle when the two variables at two of its
    // places are turned the other way and the third is not: their clauses
    // agree with the literals "together" once at each place after the turn
    // and never three times, which before it is three times once and once
    // at each of the two places (`second_can_read`; counted, at no charge:
    // the sort pays for this pass over the records)
    let mut nsig = 0u64;
    while i < recs.len() {
        let key = [recs[i][0], recs[i][1], recs[i][2]];
        let mut mask = 0u32;
        let mut j = i;
        while j < recs.len() && recs[j][0] == key[0] && recs[j][1] == key[1] && recs[j][2] == key[2] {
            mask |= 1 << recs[j][3];
            j += 1;
        }
        if mask == 0b0111 {
            recs[nt] = [key[0], key[1], key[2], 0];
            nt += 1;
        } else if near.is_none() && (mask == 0b1011 || mask == 0b1101 || mask == 0b1110) {
            nsig += 1;
        }
        i = j;
    }
    recs.truncate(nt);
    if nt < 4 {
        return Err(Why::Not("triangles"));
    }
    Ok((recs, nsig))
}

/// What the first try of the reading leaves for the test before the second
/// try (`second_can_read`).
struct FirstTry {
    /// Pairs, triangles and relations of the first try.
    np: u64,
    nt: u64,
    nrel: u64,
    /// The largest relation, in pairs; the most triangles of a pair.
    smax: u64,
    tmax: u64,
    /// The least, over the pairs, of the lesser of a pair's two counts of
    /// step 1 and half the greater.
    t1min: u64,
    /// The sets `triangles` counted at the first try.
    nsig: u64,
    /// Relations of four elements pass their own test (`read_with`).
    four: bool,
}

#[cfg(test)]
thread_local! {
    /// Tests: the test before the second try says yes to every formula.
    static SECOND_ALWAYS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether turning the candidates that are in no triangle (step 4) and
/// reading again can end in relations of one size whose elements step 5
/// reads; `avail[c]`: the candidates turned whose lesser count of step 1 is
/// c or more (c up to the table's last place, which holds those with more
/// too). Every part follows from such relations, so where the answer is
/// "no" the second try reads none (bead SAT-playground-d96.124).
///
/// The second try reads the clauses with a pair of the first try, so every
/// triangle of the first try is read again; a new triangle holds one or two
/// pairs of the first try (three pairs of the first try read alike in both
/// tries) and the others among J candidates turned, J >= 1 (with none the
/// triangles are the first try's); every relation of the second try holds a
/// relation of the first try. For relations of n elements, nrel2 of them,
/// each with C(n, 2) pairs, a pair in n - 2 triangles: n - 2 >= tmax;
/// C(n, 2) >= smax; np + J = nrel2 C(n, 2), 1 <= nrel2 <= nrel. The pairs of
/// the first try lack D = (n - 2) np - 3 nt triangles; with N1 new triangles
/// of one pair of the first try and N2 of two, N1 + 2 N2 = D and 2 N1 + N2 =
/// J (n - 2), so D <= 2 J (n - 2) and J (n - 2) <= 2 D. A triangle has its
/// pair's literal "together" in one clause and "apart" in two: a pair of the
/// first try (not turned: "together" is the sign it has less often) has a
/// lesser count of n - 2 or more and a greater one of 2 (n - 2) or more, so
/// n <= 2 + t1min; a turned candidate of a relation (now "apart" is the sign
/// it has less often) has a lesser count of 2 (n - 2) or more, so J <=
/// avail[2 (n - 2)]. At the first try the clauses of a new triangle of one
/// pair of the first try agree with the literals "together" three times
/// once and once at each of the two turned places, and in no other way (a
/// clause that agrees once, at the pair's place, would agree three times
/// after the turn): it is one of the sets `triangles` counted, so N1 =
/// (2 J (n - 2) - D) / 3 <= nsig. These parts use only what the shape of
/// step 4 checks (the counts of pairs and triangles); four elements have a
/// test of their own (`FirstTry::four`), which uses what step 5 checks.
fn second_can_read(t: &FirstTry, avail: &[u64], ck: &mut Clock) -> Result<bool, Why> {
    #[cfg(test)]
    if SECOND_ALWAYS.with(|c| c.get()) {
        return Ok(true);
    }
    let lo = (t.tmax + 2).max(4);
    let hi = (t.t1min + 2).min(MAX_ELEMENTS as u64);
    if lo > hi {
        return Ok(false);
    }
    ck.pay(hi - lo + 1)?;
    for n in lo..=hi {
        if n == 4 {
            if t.four {
                return Ok(true);
            }
            continue;
        }
        let p2 = n * (n - 1) / 2;
        if p2 < t.smax {
            continue;
        }
        let m = n - 2;
        let d = (m * t.np).saturating_sub(3 * t.nt);
        let jlo = d.div_ceil(2 * m).max(1);
        let jhi = avail[(2 * m) as usize].min(2 * d / m).min((d + 3 * t.nsig) / (2 * m));
        if jlo > jhi {
            continue;
        }
        let rlo = (t.np + jlo).div_ceil(p2).max(1);
        let rhi = ((t.np + jhi) / p2).min(t.nrel);
        if rlo <= rhi {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(test)]
fn read(f: &Formula, seed: u64, ck: &mut Clock) -> Result<Rel, Why> {
    read_with(f, seed, ck, &mut Second::default())
}

/// What became of the reading's second try (step 4 of `read_with`).
#[derive(Default, Clone, Copy, Debug, PartialEq)]
struct Second {
    /// The candidates turned the other way and read again.
    turned: u64,
    /// The candidates in no triangle, not turned: the test before the
    /// second try (`second_can_read`) showed that no relations can come of
    /// turning them.
    untried: u64,
}

/// The reading: the relations, their cross clauses and fixed pairs, and the class
/// size, or why not; `second` gets what became of the second try of step 4.
fn read_with(f: &Formula, seed: u64, ck: &mut Clock, second: &mut Second) -> Result<Rel, Why> {
    let nc = f.len();
    let nv = f.vars.max(0) as usize;
    // 0. the cheapest test: twelve clauses of three literals (four elements
    //    have four triangles of three clauses). The clause lengths only.
    ck.pay(nc as u64 + 1)?;
    let mut n3 = 0u64;
    for i in 0..nc {
        n3 += (f.start[i + 1] - f.start[i] == 3) as u64;
    }
    if n3 < 12 {
        return Err(Why::Not("ternary"));
    }
    // 1. a pair variable of n >= 4 elements is in n - 2 >= 2 triangles: its
    //    literal "together" is in one clause of each and its literal "apart"
    //    in two. Read by literal, not by sign (bead SAT-playground-d96.124): a
    //    formula may write a pair as "apart". Over every clause of three
    //    literals, the sign a variable has less often is its sign "together";
    //    it is a candidate when that sign is in two or more such clauses and
    //    the other in four or more, and a variable with both signs as often
    //    has no sign "together" and is no candidate. With every sign of a
    //    variable exchanged its counts are exchanged, and so is its sign
    //    "together": the reading of a formula and of a copy with signs
    //    exchanged is the same. (Two-byte counts: a pair of up to
    //    `MAX_ELEMENTS` elements is in fewer clauses than they hold, unless
    //    clauses are repeated; a variable whose two counts both reach the
    //    limit is decided by `Over`, or else by `exact_ties`.)
    ck.pay(2 * nc as u64 + 8 * n3 + nv as u64 + 1)?;
    // [variable] -> its positive and its negative count (side by side, and
    // the sign an index and no branch: the signs of a formula's literals
    // follow no pattern the processor can predict)
    let mut cnt: Table<[u16; 2]> = filled(nv + 1, [0, 0], ck)?;
    // (and past the limit, the occurrences after it: `Over`)
    let mut over = Over::new();
    each_ternary(f, |c| {
        for &l in c {
            let (v, s) = (l.unsigned_abs(), (l < 0) as usize);
            let k = &mut cnt[v as usize][s];
            if *k == u16::MAX {
                over.add(v, s);
            } else {
                *k += 1;
            }
        }
    });
    // [variable] -> 0: no candidate; 1: a candidate whose literal "together"
    // is positive; 2: one whose literal "together" is negative (and `TIED`
    // until `exact_ties` decides a variable whose two counts both stopped at
    // the counters' limit)
    let mut ori: Table<u8> = filled(nv + 1, 0, ck)?;
    let mut ncand = 0usize;
    // the variables whose two counts both stopped at the counters' limit, in
    // order (the list is made at the first of them: a formula with none
    // pays nothing for it)
    let mut tied: Option<Table<u32>> = None;
    for v in 1..=nv {
        let [p, q] = cnt[v];
        let (together, apart, sign) = if p < q { (p, q, 1) } else { (q, p, 2) };
        if p != q && together >= 2 && apart >= 4 {
            ori[v] = sign;
            ncand += 1;
        } else if p == u16::MAX && q == u16::MAX {
            ck.pay(1)?;
            if let Some([a, b]) = over.get(v as u32) {
                // both counts in full: the limit and the occurrences past it
                #[cfg(test)]
                TIES_SEEN.with(|c| c.set([c.get()[0] + 1, c.get()[1]]));
                if a != b {
                    ori[v] = if a < b { 1 } else { 2 };
                    ncand += 1;
                }
                continue;
            }
            #[cfg(test)]
            TIES_SEEN.with(|c| c.set([c.get()[0], c.get()[1] + 1]));
            if tied.is_none() {
                tied = Some(room_for(0, ck)?);
            }
            let tv = tied.as_mut().unwrap();
            grow(tv, ck)?;
            tv.push(v as u32);
            ori[v] = TIED;
        }
    }
    // Two counts that both stopped at the counters' limit do not say which
    // sign is the rarer (Codex review round 8: the 60 transitivity clauses
    // of six elements, each written 16,384 times more, give a pair 65,540
    // and 131,080). `Over` has the rest of them; a variable it does not keep
    // is counted again in full, and where there is none, nothing more is
    // done or paid
    if let Some(tv) = tied {
        ncand += exact_ties(f, &tv, &mut ori, n3, ck)?;
    }
    // (the counts are kept for the test before a second try, step 4; a
    // count that stopped at the limit is below the true one and still
    // 65,535 or more, above every bound the test reads)
    if ncand < 6 {
        return Err(Why::Not("candidates"));
    }
    // 2. the triangles (`triangles`); when those make no relation, once more
    //    with the candidates that are in none of them turned the other way
    //    (step 4)
    let (mut recs, nsig) = triangles(f, &ori, None, n3, ck)?;
    let mut tried = false;
    let (nt, pid, np, pvar, psign, tstart, tlist, prel, nrel, npairs, n, first) = loop {
    let nt = recs.len();
    // 3. the pair variables, and the triangles of each; the sign of a pair
    //    variable's literal "together" is its sign from step 1
    ck.pay(nv as u64 + 24 * nt as u64 + 1)?;
    let mut pid: Table<u32> = filled(nv + 1, NONE, ck)?;
    let mut np = 0usize;
    for t in recs.iter() {
        for &v in &t[..3] {
            if pid[v as usize] == NONE {
                pid[v as usize] = np as u32;
                np += 1;
            }
        }
    }
    let mut pvar: Table<u32> = filled(np, 0, ck)?;
    for v in 1..=nv {
        if pid[v] != NONE {
            pvar[pid[v] as usize] = v as u32;
        }
    }
    // [pair] -> 1: its literal "together" is positive, 2: negative
    let mut psign: Table<u8> = filled(np, 0, ck)?;
    ck.pay(np as u64 + 1)?;
    for p in 0..np {
        psign[p] = ori[pvar[p] as usize];
    }
    let mut tstart: Table<u32> = filled(np + 2, 0, ck)?;
    for t in recs.iter() {
        for &v in &t[..3] {
            tstart[pid[v as usize] as usize + 2] += 1;
        }
    }
    for p in 0..np {
        tstart[p + 2] += tstart[p + 1];
    }
    // (tstart[p + 1] is now the cursor of pair p and ends as its end)
    let mut tlist: Table<u32> = filled(3 * nt, 0, ck)?;
    for (ti, t) in recs.iter().enumerate() {
        for &v in &t[..3] {
            let p = pid[v as usize] as usize;
            tlist[tstart[p + 1] as usize] = ti as u32;
            tstart[p + 1] += 1;
        }
    }
    // 4. the relations: pairs connected through triangles
    ck.pay(4 * np as u64 + 8 * nt as u64 + 1)?;
    let mut root: Table<u32> = room_for(np, ck)?;
    root.extend(0..np as u32);
    for t in recs.iter() {
        let a = find(&mut root, pid[t[0] as usize] as usize, ck)?;
        let b = find(&mut root, pid[t[1] as usize] as usize, ck)?;
        let c = find(&mut root, pid[t[2] as usize] as usize, ck)?;
        root[b] = a as u32;
        root[c] = a as u32;
    }
    let mut prel: Table<u32> = filled(np, NONE, ck)?;
    let mut nrel = 0usize;
    for p in 0..np {
        let r = find(&mut root, p, ck)?;
        if prel[r] == NONE {
            prel[r] = nrel as u32;
            nrel += 1;
        }
        prel[p] = prel[r];
    }
    drop(root);
    // the relations' shape: C(n, 2) pairs each, n - 2 triangles a pair
    let shape = 'shape: {
        if np % nrel != 0 {
            break 'shape None;
        }
        let npairs = np / nrel;
        // C(n, 2) = npairs
        let n = (1 + (1 + 8 * npairs).isqrt()) / 2;
        if n * (n - 1) / 2 != npairs || !(4..=MAX_ELEMENTS).contains(&n) {
            break 'shape None;
        }
        if nt != nrel * (n * (n - 1) * (n - 2) / 6) || np > (u32::MAX / 2) as usize {
            break 'shape None;
        }
        let mut first: Table<u32> = filled(nrel, NONE, ck)?;
        let mut size: Table<u32> = filled(nrel, 0, ck)?;
        for p in 0..np {
            let r = prel[p] as usize;
            if first[r] == NONE {
                first[r] = p as u32;
            }
            size[r] += 1;
            if (tstart[p + 1] - tstart[p]) as usize != n - 2 {
                break 'shape None;
            }
        }
        if size.iter().any(|&x| x as usize != npairs) {
            break 'shape None;
        }
        Some((npairs, n, first))
    };
    if let Some((npairs, n, first)) = shape {
        break (nt, pid, np, pvar, psign, tstart, tlist, prel, nrel, npairs, n, first);
    }
    // The triangles make no relation. A pair variable whose literal
    // "together" is the sign it has more often in the clauses of three
    // literals (repeated copies of a clause, or clauses of other kinds that
    // hold its literal "together", can make it so) was given the other
    // literal in step 1, and the clauses of its triangles then agree with
    // the literals "together" no times or twice: it is in no triangle, and
    // its relation lacks pairs. Once, the candidates that are in no triangle
    // are turned the other way and the triangles are read again, from the
    // clauses with a variable of a triangle found (Codex review round 3:
    // six copies of one transitivity clause of a relation of nine elements
    // hid the relation), when the test before it leaves room for relations
    // to come of it (`second_can_read`; where none can, that second pass
    // over the formula found nothing on the five tracks and cost up to twice
    // the first try)
    if tried {
        return Err(Why::Not("relations"));
    }
    tried = true;
    // the candidates in no triangle, turned the other way (as they are
    // counted: where the test below says no, `ori` is not read again)
    ck.pay(nv as u64 + 1)?;
    let mut alone = 0u64;
    for v in 1..=nv {
        if ori[v] != 0 && pid[v] == NONE {
            ori[v] = 3 - ori[v];
            alone += 1;
        }
    }
    if alone == 0 {
        return Err(Why::Not("relations"));
    }
    // the test's counts (`second_can_read`): the relations' sizes, the most
    // triangles of a pair and the least count of a pair; the candidates
    // turned, by their lesser count of step 1, up to twice that least count
    ck.pay(4 * np as u64 + 4 * nrel as u64 + 1)?;
    let mut size: Table<u32> = filled(nrel, 0, ck)?;
    let (mut tmax, mut t1min) = (0u64, u64::MAX);
    for p in 0..np {
        size[prel[p] as usize] += 1;
        tmax = tmax.max((tstart[p + 1] - tstart[p]) as u64);
        let [a, b] = cnt[pvar[p] as usize];
        t1min = t1min.min((a.min(b) as u64).min(a.max(b) as u64 / 2));
    }
    // (a pair is a candidate: its counts are 2 and 4 or more, so t1min >= 2)
    let cap = (2 * t1min as usize).clamp(4, LESSER_CAP);
    ck.pay(nv as u64 + cap as u64 + 3)?;
    let mut avail: Table<u64> = filled(cap + 2, 0, ck)?;
    for v in 1..=nv {
        if ori[v] != 0 && pid[v] == NONE {
            let [a, b] = cnt[v];
            avail[(a.min(b) as usize).min(cap)] += 1;
        }
    }
    for c in (0..=cap).rev() {
        avail[c] += avail[c + 1];
    }
    // four elements, which step 5 reads as the four triangles of four
    // elements, any two of which share a pair: a relation of the first try
    // lies whole in one of the second, so nrel2 = nrel, and it is one
    // triangle (3 pairs), two (5) or all four (6); the pairs it lacks are
    // turned candidates, each in two triangles, so with a lesser count of 4
    // or more; and each pair of a relation of one triangle is in a triangle
    // with two turned candidates, a set that `triangles` counted (three for
    // each such relation, one for each of its pairs)
    let ones = size.iter().filter(|&&x| x == 3).count() as u64;
    let four = size.iter().all(|&x| x == 3 || x == 5 || x == 6)
        && {
            let j = (6 * nrel as u64).saturating_sub(np as u64);
            j >= 1 && j <= avail[4]
        }
        && nsig >= 3 * ones;
    let smax = size.iter().copied().max().unwrap_or(0) as u64;
    drop(size);
    let test = FirstTry { np: np as u64, nt: nt as u64, nrel: nrel as u64, smax, tmax, t1min, nsig, four };
    if !second_can_read(&test, &avail, ck)? {
        second.untried = alone;
        return Err(Why::Not("relations"));
    }
    drop(avail);
    drop(std::mem::replace(&mut cnt, Table(Vec::new())));
    second.turned = alone;
    recs = match triangles(f, &ori, Some(&pid), n3, ck) {
        Ok(r) => r.0,
        Err(Why::Not(_)) => return Err(Why::Not("relations")),
        Err(e) => return Err(e),
    };
    };
    drop(ori);
    drop(cnt);
    // 5. the elements of each relation. Around a first pair e0 = {0, 1}, the
    //    pairs that share a triangle with it fall into those that hold
    //    element 0 and those that hold element 1; a pair {0, x} and its
    //    partner {1, x} name element x; a triangle of {0, x} and {0, y} names
    //    the pair {x, y}.
    ck.pay(32 * np as u64 + 16 * nt as u64 + 1)?;
    let tris = |p: usize| &tlist[tstart[p] as usize..tstart[p + 1] as usize];
    let mut partner: Table<u32> = filled(np, NONE, ck)?;
    let mut mark: Table<u32> = filled(np, 0, ck)?;
    let mut vx: Table<u32> = filled(np, NONE, ck)?;
    let mut pe: Table<[u32; 2]> = filled(np, [NONE, NONE], ck)?;
    let mut nb: Table<u32> = room_for(2 * (n - 2), ck)?;
    let mut side: Table<u32> = room_for(n - 2, ck)?;
    for r in 0..nrel {
        let e0 = first[r] as usize;
        nb.clear();
        side.clear();
        for &ti in tris(e0) {
            let (a, b) = others(&recs[ti as usize], &pid, e0);
            partner[a] = b as u32;
            partner[b] = a as u32;
            nb.push(a as u32);
            nb.push(b as u32);
        }
        let f0 = nb[0] as usize;
        for &ti in tris(f0) {
            let (a, b) = others(&recs[ti as usize], &pid, f0);
            mark[a] = r as u32 + 1;
            mark[b] = r as u32 + 1;
        }
        side.push(f0 as u32);
        for &x in nb.iter() {
            let x = x as usize;
            if x != f0 && x != partner[f0] as usize && mark[x] == r as u32 + 1 {
                if side.len() == n - 2 {
                    return Err(Why::Not("elements"));
                }
                side.push(x as u32);
            }
        }
        if side.len() != n - 2 {
            return Err(Why::Not("elements"));
        }
        for (k, &x) in side.iter().enumerate() {
            vx[x as usize] = k as u32 + 2;
        }
        pe[e0] = [0, 1];
        for &x in side.iter() {
            let (x, g) = (x as usize, partner[x as usize] as usize);
            if vx[g] != NONE || pe[g][0] != NONE {
                return Err(Why::Not("elements"));
            }
            pe[x] = [0, vx[x]];
            pe[g] = [1, vx[x]];
        }
        for &x in side.iter() {
            let x = x as usize;
            for &ti in tris(x) {
                let (a, b) = others(&recs[ti as usize], &pid, x);
                if a == e0 || b == e0 {
                    continue;
                }
                let (y, h) = if vx[a] != NONE { (a, b) } else { (b, a) };
                if vx[y] == NONE || vx[h] != NONE {
                    return Err(Why::Not("elements"));
                }
                let want = [vx[x].min(vx[y]), vx[x].max(vx[y])];
                if pe[h][0] == NONE {
                    pe[h] = want;
                } else if pe[h] != want {
                    return Err(Why::Not("elements"));
                }
            }
        }
    }
    drop(partner);
    drop(mark);
    drop(vx);
    drop(nb);
    drop(side);
    let mut pair_lit: Table<i32> = filled(nrel * npairs, 0, ck)?;
    let mut pidx: Table<u32> = filled(np, NONE, ck)?;
    for p in 0..np {
        let [a, b] = pe[p];
        if a == NONE || a >= b || b as usize >= n {
            return Err(Why::Not("elements"));
        }
        let ix = prel[p] as usize * npairs + tri(n, a as usize, b as usize);
        if pair_lit[ix] != 0 {
            return Err(Why::Not("elements"));
        }
        // (a variable's number fits an i32: the formula's literals are i32)
        pair_lit[ix] = if psign[p] == 1 { pvar[p] as i32 } else { -(pvar[p] as i32) };
        pidx[p] = ix as u32;
    }
    // every triangle is three pairs of three elements: with as many
    // triangles as triples of elements, every triple has its three clauses
    let proper = |a: [u32; 2], b: [u32; 2], c: [u32; 2]| {
        let mut v = [a[0], a[1], b[0], b[1], c[0], c[1]];
        v.sort_unstable();
        v[0] == v[1] && v[2] == v[3] && v[4] == v[5] && v[1] < v[2] && v[3] < v[4]
    };
    for t in recs.iter() {
        let (a, b, c) = (pid[t[0] as usize] as usize, pid[t[1] as usize] as usize, pid[t[2] as usize] as usize);
        if !proper(pe[a], pe[b], pe[c]) {
            return Err(Why::Not("elements"));
        }
    }
    drop(recs);
    drop(tlist);
    drop(tstart);
    let mut ends: Table<[u32; 2]> = room_for(npairs, ck)?;
    for a in 0..n {
        for b in a + 1..n {
            ends.push([a as u32, b as u32]);
        }
    }
    // 6. every clause: over pair variables only (one of four kinds, or the
    //    step reads nothing), or read by the propagation. The kinds go by
    //    the literals "together" (`psign`), not by the signs as written
    ck.pay(2 * nc as u64 + 8 * f.lits.len() as u64 + 1)?;
    let mut skip: Table<u8> = filled(nc, 0, ck)?;
    let mut seen: Table<u8> = filled(nv + 1, 0, ck)?;
    let mut cross_start: Table<u32> = filled(nrel * npairs + 2, 0, ck)?;
    let mut ncross = 0usize;
    let mut pins = 0usize;
    let mut active_lits = 0u64;
    for i in 0..nc {
        let c = f.clause(i);
        if c.is_empty() {
            if !f.taut[i] {
                // an empty clause of the input: no model
                return Err(Why::Not("empty-clause"));
            }
            // a tautology's slot
            skip[i] = 1;
            continue;
        }
        let mut k = 0usize;
        for &l in c {
            let v = l.unsigned_abs() as usize;
            seen[v] = 1;
            k += (pid[v] != NONE) as usize;
        }
        if k < c.len() {
            active_lits += c.len() as u64;
            continue;
        }
        skip[i] = 1;
        let p = |j: usize| pid[c[j].unsigned_abs() as usize] as usize;
        // the literals "together": a unit is a pair fixed together, a cross
        // clause holds two literals "apart", a transitivity clause one
        // literal "together", and the clause of one element only such
        let npos = c.iter().filter(|&&l| (l > 0) == (psign[pid[l.unsigned_abs() as usize] as usize] == 1)).count();
        let ok = match (c.len(), npos) {
            (1, 1) => {
                pins += 1;
                true
            }
            (2, 0) if prel[p(0)] != prel[p(1)] => {
                cross_start[pidx[p(0)] as usize + 2] += 1;
                cross_start[pidx[p(1)] as usize + 2] += 1;
                ncross += 1;
                true
            }
            (3, 1) => prel[p(0)] == prel[p(1)] && prel[p(1)] == prel[p(2)] && proper(pe[p(0)], pe[p(1)], pe[p(2)]),
            (len, pos) if len == pos && len == n - 1 => {
                // all the pairs of one element: true whenever a class has two
                let [a, b] = pe[p(0)];
                let rel = prel[p(0)];
                let all = |x: u32| c.iter().all(|&l| {
                    let q = pid[l.unsigned_abs() as usize] as usize;
                    prel[q] == rel && (pe[q][0] == x || pe[q][1] == x)
                });
                all(a) || all(b)
            }
            _ => false,
        };
        if !ok {
            return Err(Why::Not("pair-clause"));
        }
    }
    if ncross > (u32::MAX / 4) as usize {
        return Err(Why::Not("pair-clause"));
    }
    // the cross lists, the fixed sets and the pairs' ends
    ck.pay(3 * nc as u64 + 5 * (nrel * npairs) as u64 + 4 * (nrel * n) as u64 + 16 * ncross as u64 + 8 * pins as u64 + 1)?;
    for p in 0..nrel * npairs {
        cross_start[p + 2] += cross_start[p + 1];
    }
    let mut cross: Table<[u32; 2]> = filled(2 * ncross, [0, 0], ck)?;
    let mut cross_pairs: Table<[u32; 2]> = room_for(ncross, ck)?;
    let mut pin_root: Table<u32> = room_for(nrel * n, ck)?;
    for _ in 0..nrel {
        pin_root.extend(0..n as u32);
    }
    let mut pinned: Table<bool> = filled(nrel * n, false, ck)?;
    for i in 0..nc {
        let c = f.clause(i);
        if skip[i] == 0 || c.is_empty() || c.len() > 2 {
            continue;
        }
        let p0 = pid[c[0].unsigned_abs() as usize] as usize;
        if c.len() == 1 {
            // fixed together: the two elements share a class from the start
            // and are never moved
            let rel = prel[p0] as usize;
            let [a, b] = pe[p0];
            pinned[rel * n + a as usize] = true;
            pinned[rel * n + b as usize] = true;
            // (the root of a set is its least element: `place` goes by that)
            let set = &mut pin_root[rel * n..(rel + 1) * n];
            let (ra, rb) = (find(set, a as usize, ck)?, find(set, b as usize, ck)?);
            set[ra.max(rb)] = ra.min(rb) as u32;
        } else {
            let (x, y) = (pidx[p0] as usize, pidx[pid[c[1].unsigned_abs() as usize] as usize] as usize);
            let id = cross_pairs.len() as u32;
            cross_pairs.push([x as u32, y as u32]);
            cross[cross_start[x + 1] as usize] = [y as u32, id];
            cross_start[x + 1] += 1;
            cross[cross_start[y + 1] as usize] = [x as u32, id];
            cross_start[y + 1] += 1;
        }
    }
    for rel in 0..nrel {
        let set = &mut pin_root[rel * n..(rel + 1) * n];
        for a in 0..n {
            let r = find(set, a, ck)?;
            set[a] = r as u32;
        }
    }
    drop(pid);
    drop(pvar);
    drop(psign);
    drop(prel);
    drop(pe);
    drop(pidx);
    let maxdeg = (0..nrel * npairs).map(|p| (cross_start[p + 1] - cross_start[p]) as usize).max().unwrap_or(0);
    let mut m = Rel { nv, n, nrel, npairs, s: 0, pair_lit, ends, cross_start, cross, cross_pairs, pin_root, pinned, skip, seen, active_lits, pins, maxdeg, trial: 0 };
    // 7. the class size: the least divisor of n for which a state of the
    //    walk gives every other variable a value by unit propagation (a
    //    larger one may do so too: a counter "at least s - 1 partners" is
    //    met by a class of s + 1; smaller classes make fewer pairs true, and
    //    a cross clause is false only when both of its pairs are true)
    let mut val: Table<i8> = filled(nv + 1, 0, ck)?;
    let mut slot_el: Table<u32> = filled(nrel * n, 0, ck)?;
    let mut slot_of: Table<u32> = filled(nrel * n, 0, ck)?;
    let mut rng = Rng::new(seed);
    let mut fit = 0usize;
    for s in 2..=n / 2 {
        if n % s != 0 {
            continue;
        }
        m.s = s;
        ck.pay(8 * (nrel * n) as u64 + 1)?;
        if !place(&m, &mut rng, &mut slot_el, &mut slot_of) {
            continue;
        }
        let at = *ck.ticks;
        if computes(f, &mut m, &slot_of, &mut val, ck)? {
            fit = s;
            m.trial = *ck.ticks - at;
            break;
        }
    }
    if fit == 0 {
        return Err(Why::Not("class-size"));
    }
    m.s = fit;
    Ok(m)
}

/// A start for the walk: in every relation the elements fixed together
/// first, each set in a class of its own, then the others in random order.
/// False when the fixed sets do not fit classes of `m.s`.
fn place(m: &Rel, rng: &mut Rng, slot_el: &mut [u32], slot_of: &mut [u32]) -> bool {
    let (n, s) = (m.n, m.s);
    for rel in 0..m.nrel {
        let base = rel * n;
        let row = &mut slot_el[base..base + n];
        row.iter_mut().for_each(|x| *x = NONE);
        let mut class = 0usize;
        for a in 0..n {
            if !m.pinned[base + a] || m.pin_root[base + a] as usize != a {
                continue;
            }
            if class == n / s {
                return false;
            }
            let mut k = 0usize;
            for b in a..n {
                if m.pin_root[base + b] as usize == a {
                    if k == s {
                        return false;
                    }
                    row[class * s + k] = b as u32;
                    k += 1;
                }
            }
            class += 1;
        }
        // the open slots are listed in the row of `slot_of`, which is
        // written last
        let open = &mut slot_of[base..base + n];
        let mut no = 0usize;
        for slot in 0..n {
            if row[slot] == NONE {
                open[no] = slot as u32;
                no += 1;
            }
        }
        let mut k = 0usize;
        for a in 0..n {
            if !m.pinned[base + a] {
                row[open[k] as usize] = a as u32;
                k += 1;
            }
        }
        debug_assert!(k == no);
        for i in (1..no).rev() {
            let j = rng.below(i + 1);
            row.swap(open[i] as usize, open[j] as usize);
        }
        for slot in 0..n {
            open[row[slot] as usize] = slot as u32;
        }
    }
    true
}

/// Every pair variable from the classes (`slot_of`), then unit propagation
/// over the clauses that hold another variable, in passes over the formula
/// until nothing changes. True when there was no conflict and every variable
/// that occurs has a value; `val` then holds the assignment.
fn computes(f: &Formula, m: &mut Rel, slot_of: &[u32], val: &mut [i8], ck: &mut Clock) -> Result<bool, Why> {
    let (n, s, nc) = (m.n, m.s, f.len());
    ck.pay(3 * m.nv as u64 + 6 * (m.nrel * m.npairs) as u64 + nc as u64 + 1)?;
    val.iter_mut().for_each(|x| *x = 0);
    for rel in 0..m.nrel {
        for (t, &[a, b]) in m.ends.iter().enumerate() {
            let together = slot_of[rel * n + a as usize] as usize / s == slot_of[rel * n + b as usize] as usize / s;
            let l = m.pair_lit[rel * m.npairs + t];
            val[l.unsigned_abs() as usize] = if together == (l > 0) { 1 } else { -1 };
        }
    }
    // 2 on a clause: found true in this run
    for x in m.skip.iter_mut() {
        if *x == 2 {
            *x = 0;
        }
    }
    let mut open = m.active_lits;
    loop {
        ck.pay(nc as u64 + 2 * open + 1)?;
        let mut changed = false;
        for i in 0..nc {
            if m.skip[i] != 0 {
                continue;
            }
            let c = f.clause(i);
            let (mut unknown, mut last, mut sat) = (0usize, 0i32, false);
            for &l in c {
                let v = val[l.unsigned_abs() as usize];
                if v == 0 {
                    unknown += 1;
                    last = l;
                } else if (v > 0) == (l > 0) {
                    sat = true;
                    break;
                }
            }
            if sat {
                m.skip[i] = 2;
                open -= c.len() as u64;
            } else if unknown == 0 {
                return Ok(false);
            } else if unknown == 1 {
                val[last.unsigned_abs() as usize] = if last > 0 { 1 } else { -1 };
                m.skip[i] = 2;
                open -= c.len() as u64;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok((1..=m.nv).all(|v| val[v] != 0 || m.seen[v] == 0))
}

/// The walk's state.
struct Walk<'m> {
    m: &'m Rel,
    /// [relation * n + slot] -> element; the class of a slot is slot / s.
    slot_el: Table<u32>,
    /// [relation * n + element] -> slot.
    slot_of: Table<u32>,
    /// [pair]: the two elements share a class.
    truth: Table<bool>,
    /// [pair] -> how many of its cross partners are true.
    tc: Table<u32>,
    /// The false cross clauses, and [clause] -> its place in that list.
    flist: Table<u32>,
    fpos: Table<u32>,
    /// [pair] -> the step until which exchanging its two elements is tabu.
    tabu: Table<u64>,
    best_slots: Table<u32>,
    cands: Table<[u32; 3]>,
    /// Relations with two elements that can be exchanged.
    open: Table<u32>,
    rng: Rng,
    tmin: usize,
    tspan: usize,
    steps: u64,
    swaps: u64,
    trials: u64,
    perturbs: u64,
    best: usize,
    start_false: usize,
    last_best: u64,
    /// Slots copied to keep the best state.
    copied: u64,
}

impl<'m> Walk<'m> {
    fn new(m: &'m Rel, seed: u64, tenure: usize, ck: &mut Clock) -> Result<Walk<'m>, Why> {
        let (n, total) = (m.n, m.nrel * m.npairs);
        let mut w = Walk {
            m,
            slot_el: filled(m.nrel * n, 0, ck)?,
            slot_of: filled(m.nrel * n, 0, ck)?,
            truth: filled(total, false, ck)?,
            tc: filled(total, 0, ck)?,
            flist: room_for(m.cross_pairs.len(), ck)?,
            fpos: filled(m.cross_pairs.len(), NONE, ck)?,
            tabu: filled(total, 0, ck)?,
            best_slots: filled(m.nrel * n, 0, ck)?,
            cands: room_for(4 * n, ck)?,
            open: room_for(m.nrel, ck)?,
            rng: Rng::new(seed ^ 0x5DEE_CE66_D1CE_4E5B),
            tmin: tenure / 2,
            tspan: tenure + 1,
            steps: 0,
            swaps: 0,
            trials: 0,
            perturbs: 0,
            best: 0,
            start_false: 0,
            last_best: 0,
            copied: 0,
        };
        // (each table above was paid before it was made) the start, and
        // the relations with a move
        ck.pay(2 * total as u64 + 8 * (m.nrel * n) as u64 + 1)?;
        let placed = place(m, &mut w.rng, &mut w.slot_el, &mut w.slot_of);
        debug_assert!(placed);
        for rel in 0..m.nrel {
            // an exchange needs two free elements in two classes
            let base = rel * n;
            let free = |slot: usize| !m.pinned[base + w.slot_el[base + slot] as usize];
            let first = (0..n).find(|&x| free(x));
            if let Some(a) = first {
                if (0..n).any(|b| b / m.s != a / m.s && free(b)) {
                    w.open.push(rel as u32);
                }
            }
        }
        w.recount(ck)?;
        w.best = w.flist.len();
        w.start_false = w.best;
        w.best_slots.copy_from_slice(&w.slot_el);
        Ok(w)
    }

    /// The state of now is the best: kept, paid first (every slot of every
    /// relation is copied, however small the step that led here).
    fn keep_best(&mut self, ck: &mut Clock) -> Result<(), Why> {
        ck.pay(self.slot_el.len() as u64 / 4 + 1)?;
        self.best_slots.copy_from_slice(&self.slot_el);
        self.copied += self.slot_el.len() as u64;
        Ok(())
    }

    /// Everything from the slots: which pairs are together, the cross
    /// partners true, the false cross clauses.
    fn recount(&mut self, ck: &mut Clock) -> Result<(), Why> {
        let m = self.m;
        let (n, s) = (m.n, m.s);
        ck.pay(2 * (m.nrel * m.npairs) as u64 + 2 * m.cross.len() as u64 + m.cross_pairs.len() as u64 + 2 * (m.nrel * n) as u64 + 1)?;
        for rel in 0..m.nrel {
            for slot in 0..n {
                self.slot_of[rel * n + self.slot_el[rel * n + slot] as usize] = slot as u32;
            }
        }
        self.truth.iter_mut().for_each(|x| *x = false);
        self.tc.iter_mut().for_each(|x| *x = 0);
        self.fpos.iter_mut().for_each(|x| *x = NONE);
        self.flist.clear();
        for rel in 0..m.nrel {
            for class in (0..n).step_by(s) {
                for i in class..class + s {
                    for j in i + 1..class + s {
                        let (a, b) = (self.slot_el[rel * n + i] as usize, self.slot_el[rel * n + j] as usize);
                        self.set(m.pair(rel, a, b), true);
                    }
                }
            }
        }
        Ok(())
    }

    /// A pair comes together or apart: its partners' counts, and the cross
    /// clauses that turn false or true.
    #[inline]
    fn set(&mut self, p: usize, on: bool) {
        let m = self.m;
        debug_assert!(self.truth[p] != on);
        self.truth[p] = on;
        for &[q, id] in &m.cross[m.cross_start[p] as usize..m.cross_start[p + 1] as usize] {
            let (q, id) = (q as usize, id as usize);
            if on {
                self.tc[q] += 1;
                if self.truth[q] {
                    self.fpos[id] = self.flist.len() as u32;
                    self.flist.push(id as u32);
                }
            } else {
                self.tc[q] -= 1;
                if self.truth[q] {
                    let at = self.fpos[id] as usize;
                    let moved = self.flist.pop().unwrap();
                    if at < self.flist.len() {
                        self.flist[at] = moved;
                        self.fpos[moved as usize] = at as u32;
                    }
                    self.fpos[id] = NONE;
                }
            }
        }
    }

    /// The change in false cross clauses when a and b (in two classes of
    /// `rel`) are exchanged. The pairs that change lie in one relation and
    /// their cross partners in others, so the counts of now are exact.
    #[inline]
    fn delta(&self, rel: usize, a: usize, b: usize) -> i64 {
        let m = self.m;
        let (n, s) = (m.n, m.s);
        let (sa, sb) = (self.slot_of[rel * n + a] as usize, self.slot_of[rel * n + b] as usize);
        let (ca, cb) = (sa / s * s, sb / s * s);
        let row = &self.slot_el[rel * n..rel * n + n];
        let mut d = 0i64;
        for slot in ca..ca + s {
            if slot != sa {
                let x = row[slot] as usize;
                d += self.tc[m.pair(rel, b, x)] as i64 - self.tc[m.pair(rel, a, x)] as i64;
            }
        }
        for slot in cb..cb + s {
            if slot != sb {
                let y = row[slot] as usize;
                d += self.tc[m.pair(rel, a, y)] as i64 - self.tc[m.pair(rel, b, y)] as i64;
            }
        }
        d
    }

    fn swap(&mut self, rel: usize, a: usize, b: usize) {
        let m = self.m;
        let (n, s) = (m.n, m.s);
        let (sa, sb) = (self.slot_of[rel * n + a] as usize, self.slot_of[rel * n + b] as usize);
        let (ca, cb) = (sa / s * s, sb / s * s);
        debug_assert!(ca != cb);
        for slot in ca..ca + s {
            if slot != sa {
                let x = self.slot_el[rel * n + slot] as usize;
                self.set(m.pair(rel, a, x), false);
                self.set(m.pair(rel, b, x), true);
            }
        }
        for slot in cb..cb + s {
            if slot != sb {
                let y = self.slot_el[rel * n + slot] as usize;
                self.set(m.pair(rel, b, y), false);
                self.set(m.pair(rel, a, y), true);
            }
        }
        self.slot_el[rel * n + sa] = b as u32;
        self.slot_el[rel * n + sb] = a as u32;
        self.slot_of[rel * n + a] = sb as u32;
        self.slot_of[rel * n + b] = sa as u32;
        self.swaps += 1;
    }

    /// Two free elements of two classes of an open relation, at random.
    fn random_pair(&mut self) -> Option<(usize, usize, usize)> {
        let m = self.m;
        let (n, s) = (m.n, m.s);
        for _ in 0..1000 {
            let rel = self.open[self.rng.below(self.open.len())] as usize;
            let (sa, sb) = (self.rng.below(n), self.rng.below(n));
            if sa / s == sb / s {
                continue;
            }
            let (a, b) = (self.slot_el[rel * n + sa] as usize, self.slot_el[rel * n + sb] as usize);
            if m.pinned[rel * n + a] || m.pinned[rel * n + b] {
                continue;
            }
            return Some((rel, a, b));
        }
        None
    }

    /// The walk's counters into the step's record, for its line.
    fn tell(&self, told: &mut Told) {
        told.steps = self.steps;
        told.trials = self.trials;
        told.swaps = self.swaps;
        told.perturbs = self.perturbs;
        told.start_false = self.start_false as u64;
        told.best = self.best as u64;
        told.falses = self.flist.len() as u64;
        told.walked = true;
    }

    /// Steps until no cross clause is false (Ok), or the budget or the stop
    /// flag ends the walk.
    fn run(&mut self, ck: &mut Clock, told: &mut Told) -> Result<(), Why> {
        let end = self.steps_until(ck, told);
        self.tell(told);
        end
    }

    fn steps_until(&mut self, ck: &mut Clock, told: &mut Told) -> Result<(), Why> {
        let m = self.m;
        let (n, s) = (m.n, m.s);
        // what a step costs at most: the exchanges tried, and the one made
        let pairs = 4 * (s as u64 - 1);
        let made = pairs * (m.maxdeg as u64 + 1) + 16;
        loop {
            if self.steps & 255 == 0 {
                // (a signal's exit path prints these while the walk goes on)
                self.tell(told);
            }
            if self.flist.is_empty() {
                return Ok(());
            }
            if self.open.is_empty() {
                return Err(Why::Not("no-move"));
            }
            ck.pay(4 * (n as u64) * pairs + made)?;
            self.steps += 1;
            let step = self.steps;
            // a false cross clause at random: its two pairs, each in its relation
            let id = self.flist[self.rng.below(self.flist.len())] as usize;
            self.cands.clear();
            for &p in &m.cross_pairs[id] {
                let (rel, t) = (p as usize / m.npairs, p as usize % m.npairs);
                for &x in &m.ends[t] {
                    let x = x as usize;
                    if m.pinned[rel * n + x] {
                        continue;
                    }
                    let cx = self.slot_of[rel * n + x] as usize / s;
                    for slot in 0..n {
                        let y = self.slot_el[rel * n + slot] as usize;
                        if slot / s != cx && !m.pinned[rel * n + y] {
                            self.cands.push([rel as u32, x as u32, y as u32]);
                        }
                    }
                }
            }
            let mut chosen: Option<[u32; 3]> = None;
            if !self.cands.is_empty() {
                if self.rng.next() % 1000 < NOISE {
                    chosen = Some(self.cands[self.rng.below(self.cands.len())]);
                } else {
                    let cost = self.flist.len() as i64;
                    let mut best_d = i64::MAX;
                    let mut ties = 0usize;
                    for k in 0..self.cands.len() {
                        let [rel, x, y] = self.cands[k];
                        let d = self.delta(rel as usize, x as usize, y as usize);
                        self.trials += 1;
                        if d > best_d {
                            continue;
                        }
                        if self.tabu[m.pair(rel as usize, x as usize, y as usize)] > step && cost + d >= self.best as i64 {
                            continue;
                        }
                        if d < best_d {
                            best_d = d;
                            ties = 1;
                            chosen = Some([rel, x, y]);
                        } else {
                            ties += 1;
                            if self.rng.below(ties) == 0 {
                                chosen = Some([rel, x, y]);
                            }
                        }
                    }
                }
            }
            let (rel, a, b) = match chosen {
                Some([rel, x, y]) => (rel as usize, x as usize, y as usize),
                // every exchange of the clause's elements is tabu or fixed
                None => match self.random_pair() {
                    Some(t) => t,
                    None => return Err(Why::Not("no-move")),
                },
            };
            self.swap(rel, a, b);
            self.tabu[m.pair(rel, a, b)] = step + (self.tmin + self.rng.below(self.tspan)) as u64;
            if self.flist.len() < self.best {
                self.best = self.flist.len();
                self.last_best = step;
                if self.best > 0 {
                    // (with no false clause left the walk ends: nothing to keep)
                    self.keep_best(ck)?;
                }
            } else if step - self.last_best > STABLE {
                // back to the best state (the copy is paid with the count
                // from scratch), then a few random exchanges
                self.perturbs += 1;
                ck.pay(self.slot_el.len() as u64 / 4 + 1)?;
                self.slot_el.copy_from_slice(&self.best_slots);
                self.recount(ck)?;
                for _ in 0..PERTURB {
                    if let Some((rel, a, b)) = self.random_pair() {
                        ck.pay(made)?;
                        self.swap(rel, a, b);
                    }
                    if self.flist.len() < self.best {
                        self.best = self.flist.len();
                        if self.best == 0 {
                            break;
                        }
                        self.keep_best(ck)?;
                    }
                }
                self.last_best = step;
            }
        }
    }
}

/// What the step may spend, in ticks.
struct Allow {
    /// The reading's own limit, from where the step begins.
    read: u64,
    /// The walk, the values of the other variables and the check of the
    /// model together, from where the reading ended.
    walk: u64,
    /// What a tick limit of the run leaves when the step begins (u64::MAX
    /// without one).
    slack: u64,
}

/// The whole step without the solver: the reading, the walk, the other
/// variables by propagation and the check against the input (`lits`). No
/// tick is charged past what `allow` gives: a budget is the tick count it
/// may reach, as `structure::cap` computes one (an allowance past the work
/// done so far, within what the run's tick limit leaves).
#[allow(clippy::too_many_arguments)]
fn step(f: &Formula, lits: &[i32], seed: u64, tenure: usize, allow: &Allow, ticks: &mut u64, stop: &AtomicBool, told: &mut Told) -> Result<Vec<bool>, Why> {
    let begin = *ticks;
    let started = std::time::Instant::now();
    let cap = |now: u64, allowance: u64| now.saturating_add(allowance.min(allow.slack.saturating_sub(now - begin)));
    told.phase = 1;
    let mut m = {
        let mut ck = Clock::new(ticks, cap(begin, allow.read), stop, UNITS_PER_TICK);
        read_with(f, seed, &mut ck, &mut told.second)?
    };
    told.elements = m.n as u64;
    told.class = m.s as u64;
    told.pairs = (m.nrel * m.npairs) as u64;
    told.cross = m.cross_pairs.len() as u64;
    told.fixed = m.pins as u64;
    told.read_work = *ticks - begin;
    told.read_ms = started.elapsed().as_millis() as u64;
    told.relations = m.nrel as u64;
    // The walk has its budget (`freewalkrelticks`; `allow.walk`), and
    // what follows a find is paid out of the same budget: every other
    // variable by propagation, and the check against every clause of the
    // input. For those the walk leaves a part untouched: four times what
    // the propagation took when the class size was tried (it can take more
    // passes over the formula in another state), and the check. (Review
    // round 1: with no budget at all for the end, a chain of 10,000
    // auxiliary variables took 94 times the run's tick limit.)
    let whole = cap(*ticks, allow.walk);
    let kept = m.trial.saturating_mul(4).saturating_add(lits.len() as u64 / UNITS_PER_TICK + m.nv as u64 / 16 + 4);
    let walk_end = whole.saturating_sub(kept).max(*ticks);
    told.kept = kept;
    told.phase = 2;
    let mut ck = Clock::new(ticks, walk_end, stop, STEP_UNITS_PER_TICK);
    let slots = {
        let mut w = Walk::new(&m, seed, tenure, &mut ck)?;
        w.run(&mut ck, told)?;
        std::mem::replace(&mut w.slot_of, Table(Vec::new()))
    };
    told.zero = true;
    told.phase = 3;
    ck.per_tick = UNITS_PER_TICK;
    ck.units = 0;
    ck.budget = whole;
    let mut val: Table<i8> = filled(m.nv + 1, 0, &mut ck)?;
    if !computes(f, &mut m, &slots, &mut val, &mut ck)? {
        return Err(Why::Not("not-computed"));
    }
    ck.pay(lits.len() as u64)?;
    ck.pay_bytes(m.nv as u64 + 1)?;
    if !fits(m.nv as u64 + 1) {
        return Err(Why::NoRoom);
    }
    let mut model: Vec<bool> = Vec::new();
    if model.try_reserve_exact(m.nv + 1).is_err() {
        return Err(Why::NoRoom);
    }
    model.extend(val.iter().map(|&x| x > 0));
    if !crate::freewalk::satisfies(&model, lits) {
        return Err(Why::Not("check"));
    }
    Ok(model)
}

/// The step's line without its prefix.
fn line(t: &Told, status: &str, extra: &str, work: u64, ms: u128) -> String {
    let mut s = format!("freewalkrel status={}{}", status, extra);
    if t.relations > 0 {
        s.push_str(&format!(
            " relations={} elements={} class={} pairs={} cross={} fixed={} read_work={} read_ms={} kept={}",
            t.relations, t.elements, t.class, t.pairs, t.cross, t.fixed, t.read_work, t.read_ms, t.kept
        ));
        if t.walked {
            s.push_str(&format!(" steps={} trials={} swaps={} perturbs={} start_false={} best={} false={}", t.steps, t.trials, t.swaps, t.perturbs, t.start_false, t.best, t.falses));
        } else {
            // (a budget smaller than what is kept back: the walk did not start)
            s.push_str(" steps=0");
        }
    }
    if t.second.turned > 0 {
        s.push_str(&format!(" turned={}", t.second.turned));
    }
    if t.second.untried > 0 {
        s.push_str(&format!(" untried={}", t.second.untried));
    }
    s.push_str(&format!(" work={} ms={}", work, ms));
    s
}

/// The step, on the stage's formula `f` and the input as parsed (`lits`,
/// every clause ended by 0). True when it built a model that satisfies every
/// clause of `lits`; the model is then in `solver.freewalk.model`.
pub fn run(solver: &mut Solver, f: &Formula, lits: &[i32], stop: &AtomicBool) -> bool {
    let started = std::time::Instant::now();
    let before = solver.statistics.ticks;
    solver.relwalk.begin = before;
    solver.relwalk.started = Some(started);
    // the walk's budget is its own (`freewalkrelticks`); with 0 it is the
    // one of a free-choice walk that read a table, as it was until 2026-12-24
    let o = &solver.options;
    let walk_k = if o.freewalkrelticks > 0 {
        o.freewalkrelticks
    } else if o.freewalkswapticks > 0 {
        o.freewalkswapticks
    } else {
        o.freewalkticks
    };
    let allow = Allow {
        read: (solver.options.freewalkrelreadticks as u64).saturating_mul(1000),
        walk: (walk_k as u64).saturating_mul(1000),
        slack: if solver.limited.ticks { solver.limits.ticks.saturating_sub(solver.statistics.work_clock()) } else { u64::MAX },
    };
    let seed = solver.options.seed as u64;
    let tenure = solver.options.freewalkswaptenure.max(0) as usize;
    let outcome = step(f, lits, seed, tenure, &allow, &mut solver.statistics.ticks, stop, &mut solver.relwalk.told);
    let work = solver.statistics.ticks - before;
    solver.relwalk.work = work;
    let told = &solver.relwalk.told;
    let read = told.relations > 0;
    let (status, extra): (&'static str, String) = match &outcome {
        Ok(_) => ("found", String::new()),
        Err(Why::Not(at)) if !read => ("none", format!(" at={}", at)),
        Err(Why::Not(at)) => ("unfit", format!(" at={}", at)),
        Err(Why::Budget) if !read => ("budget", String::new()),
        // the walk's budget: it ended in the walk, or (`at=values`) after
        // the walk had no false cross clause left, in the propagation of the
        // other variables or before the check
        Err(Why::Budget) if told.zero => ("walked", " end=budget at=values".to_string()),
        Err(Why::Budget) => ("walked", " end=budget".to_string()),
        Err(Why::Stopped) => ("stopped", String::new()),
        Err(Why::NoRoom) => ("no-room", String::new()),
    };
    let text = line(told, status, &extra, work, started.elapsed().as_millis());
    // (from here the exit path of a signal prints no line of its own)
    solver.relwalk.told.phase = 4;
    solver.relwalk.status = status;
    println!("c {}", text);
    match outcome {
        Ok(model) => {
            solver.relwalk.built = true;
            solver.freewalk.model = Some(model);
            true
        }
        Err(_) => false,
    }
}

/// The `c freewalkrel` line of a run whose step did not print one: it did
/// not run, or a signal ended the run while it was at work (it prints its
/// own line as it ends). Nothing with the option off.
pub fn report(solver: &Solver) {
    if solver.options.freewalkrel == 0 {
        return;
    }
    let rw = &solver.relwalk;
    match rw.told.phase {
        // the step printed its line as it ended
        4 => {}
        0 => {
            let why = if solver.options.freewalk != 1 {
                "freewalk-not-first"
            } else if solver.freewalk.reading.is_empty() {
                "off"
            } else {
                solver.freewalk.reading
            };
            println!("{}freewalkrel status=skipped why={}", solver.prefix, why);
        }
        // a signal ended the run inside the step: what it had done so far
        // (Codex review round 3: the line said "skipped" after millions of
        // the walk's ticks). The walk's counters are those of its last
        // 256th step.
        phase => {
            let during = match phase {
                1 => "reading",
                2 => "walk",
                _ => "values",
            };
            let work = solver.statistics.ticks.saturating_sub(rw.begin);
            let ms = rw.started.map_or(0, |t| t.elapsed().as_millis());
            println!("{}{}", solver.prefix, line(&rw.told, "interrupted", &format!(" during={}", during), work, ms));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The social golfer "context" encoding (tools/golfer_context.py):
    /// `g` groups of `s` players for `w` weeks; the pair variables first,
    /// then the counter cells. `fixed`: the unit "players t and n together
    /// in week t". `defect` 1 drops one transitivity clause, 2 adds a clause
    /// over three pair variables that is none of the kinds, 3 drops the
    /// units that end the counters (any class size then has a model).
    pub(crate) fn context(g: usize, s: usize, w: usize, fixed: bool, defect: u8) -> (usize, Vec<i32>) {
        let n = g * s;
        let np = n * (n - 1) / 2;
        let m = |t: usize, a: usize, b: usize| (1 + t * np + tri(n, a, b)) as i32;
        let c = |t: usize, a: usize, j: usize, k: usize| (1 + w * np + ((t * n + a) * n + j) * s + k) as i32;
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for t in 0..w {
            for a in 0..n {
                cl.push((0..n).filter(|&b| b != a).map(|b| m(t, a, b)).collect());
            }
            if fixed {
                cl.push(vec![m(t, t, n - 1)]);
            }
            for a in 0..n {
                for b in a + 1..n {
                    for d in b + 1..n {
                        let (x, y, z) = (m(t, a, b), m(t, a, d), m(t, b, d));
                        cl.push(vec![-x, -y, z]);
                        cl.push(vec![-x, -z, y]);
                        cl.push(vec![-y, -z, x]);
                    }
                }
            }
            for t2 in t + 1..w {
                for a in 0..n {
                    for b in a + 1..n {
                        cl.push(vec![-m(t, a, b), -m(t2, a, b)]);
                    }
                }
            }
            for a in 0..n {
                if a == 0 {
                    cl.push(vec![c(t, 0, 0, 0)]);
                } else {
                    cl.push(vec![-m(t, 0, a), c(t, a, 0, 1)]);
                    cl.push(vec![m(t, 0, a), c(t, a, 0, 0)]);
                }
                for j in 1..n {
                    if j == a {
                        for k in 0..s {
                            cl.push(vec![-c(t, a, j - 1, k), c(t, a, j, k)]);
                        }
                    } else {
                        for k in 0..s - 1 {
                            cl.push(vec![-m(t, a, j), -c(t, a, j - 1, k), c(t, a, j, k + 1)]);
                        }
                        for k in 0..s {
                            cl.push(vec![m(t, a, j), -c(t, a, j - 1, k), c(t, a, j, k)]);
                        }
                    }
                }
                for j in 0..n {
                    cl.push((0..s).map(|k| c(t, a, j, k)).collect());
                    for k in 0..s {
                        for k2 in k + 1..s {
                            cl.push(vec![-c(t, a, j, k), -c(t, a, j, k2)]);
                        }
                    }
                }
                if defect != 3 {
                    cl.push(vec![c(t, a, n - 1, s - 1)]);
                }
            }
        }
        if defect == 1 {
            let at = cl.iter().position(|x| x.len() == 3 && x[0] < 0 && x[1] < 0 && x[2] > 0 && x[2] <= (w * np) as i32).unwrap();
            cl.remove(at);
        }
        if defect == 2 {
            cl.push(vec![m(0, 0, 1), m(0, 2, 3), -m(0, 1, 2)]);
        }
        let mut lits = Vec::new();
        for x in &cl {
            lits.extend_from_slice(x);
            lits.push(0);
        }
        (w * np + w * n * n * s, lits)
    }

    fn formula(nv: usize, lits: &[i32]) -> Formula {
        crate::structure::build_formula(lits, nv as i32)
    }

    fn read_all(nv: usize, lits: &[i32]) -> (Result<(usize, usize, usize, usize, usize), Why>, u64) {
        let f = formula(nv, lits);
        let mut ticks = 0u64;
        let stop = AtomicBool::new(false);
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        let r = read(&f, 0, &mut ck).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
        (r, ticks)
    }

    /// The whole step without a solver, with `budget` ticks for the walk and
    /// what follows it: a model (checked against the input here too), or
    /// None when the budget ran out.
    fn solve(nv: usize, lits: &[i32], seed: u64, budget: u64) -> Result<Option<Vec<bool>>, Why> {
        let f = formula(nv, lits);
        let mut ticks = 0u64;
        let stop = AtomicBool::new(false);
        let allow = Allow { read: u64::MAX, walk: budget, slack: u64::MAX };
        let mut told = Told::default();
        match step(&f, lits, seed, 10, &allow, &mut ticks, &stop, &mut told) {
            Ok(model) => {
                assert!(crate::freewalk::satisfies(&model, lits), "the walk's model fails the input");
                Ok(Some(model))
            }
            Err(Why::Budget) => Ok(None),
            Err(e) => Err(e),
        }
    }

    #[test]
    fn the_reading_finds_the_relations_the_class_size_and_the_fixed_pairs() {
        // 6 players, 3 groups of 2, 3 weeks: 3 relations of 15 pairs, 45 cross
        // clauses (until 2026-12-31 the first case was 4 players in groups
        // of 2, which the reading no longer takes: see the next test)
        let (nv, lits) = context(3, 2, 3, true, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((3, 6, 2, 45, 3)));
        let (nv, lits) = context(3, 3, 2, false, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((2, 9, 3, 36, 0)));
        let (nv, lits) = context(4, 2, 3, true, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((3, 8, 2, 84, 3)));
        let (nv, lits) = context(2, 4, 1, false, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((1, 8, 4, 0, 0)));
    }

    #[test]
    fn four_players_in_pairs_are_not_read() {
        // in this encoding a pair variable of four players is more often
        // positive than negative in the clauses of three literals (8 against
        // 6 for a pair without player 0: its 2 triangles give 2 against 4,
        // the two counters 4 against 2, and the clauses "this player is with
        // one of the three others", of three literals with four players, 2
        // against 0; 6 against 5 for a pair of player 0): the sign it has
        // less often is "apart", every transitivity clause then agrees with
        // the literals "together" twice, no triangle is read, and the second
        // try, which needs triangles, does not start. The reading before
        // 2026-12-31 took the positive literal and read the relations; with
        // five players or more the counts give the right sign (n - 4 more
        // negative for a pair without player 0)
        for w in [3, 4] {
            let (nv, lits) = context(2, 2, w, w == 3, 0);
            assert_eq!(read_all(nv, &lits).0, Err(Why::Not("triangles")), "2-2-{w}");
        }
    }

    #[test]
    fn a_pair_whose_literal_together_is_the_more_frequent_is_turned_and_read() {
        // (Codex review round 3) nine players in threes for four weeks, with
        // six more copies of the transitivity clause (-1 -2 9) of week 0:
        // pair variable 9 is then positive in 13 + 6 = 19 clauses of three
        // literals and negative in 18, so step 1 gives it the literal "-9",
        // its triangles are not read, and week 0 lacks a pair. Step 4 turns
        // the candidates in no triangle the other way (here 9 alone) and
        // reads the four relations; with signs exchanged the same
        let (nv, base) = context(3, 3, 4, true, 0);
        let mut lits = base.clone();
        for _ in 0..6 {
            lits.extend_from_slice(&[-1, -2, 9, 0]);
        }
        let want = Ok((4, 9, 3, 216, 4));
        assert_eq!(read_all(nv, &base).0, want);
        let (got, work) = read_all(nv, &lits);
        assert_eq!(got, want);
        assert!(work > read_all(nv, &base).1, "the second try is paid: {work}");
        let f = formula(nv, &lits);
        let (mut ticks, stop, mut second) = (0u64, AtomicBool::new(false), Second::default());
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        assert!(read_with(&f, 0, &mut ck, &mut second).is_ok());
        assert_eq!(second, Second { turned: 1, untried: 0 });
        for (k, flip) in sign_changes((4 * 36) as u32).iter().enumerate() {
            let other = flipped(&lits, flip.as_ref());
            assert_eq!(read_all(nv, &other), (want, work), "change {k}");
        }
        for seed in 0..2 {
            let model = solve(nv, &lits, seed, u64::MAX).unwrap().unwrap();
            assert!(crate::freewalk::satisfies(&model, &lits));
        }
        // the formula as written, without the copies, never tries again
        let f = formula(nv, &base);
        let (mut ticks, mut second) = (0u64, Second::default());
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        assert!(read_with(&f, 0, &mut ck, &mut second).is_ok());
        assert_eq!(second, Second::default());
    }

    #[test]
    fn counts_at_the_counters_limit_keep_their_order() {
        // (Codex review round 8) six players in two groups of three for one
        // week: one relation of 15 pairs, with 60 transitivity clauses. With
        // those written 16,384 times more, a pair variable is positive in
        // 65,536 of them and negative in 131,072 (and once more in the
        // clauses as written): both of its two-byte counts stop at 65,535,
        // and step 1 must not take that for a tie (a variable with both signs
        // as often is no candidate); with half of the signs exchanged the
        // same. The 15 pairs are decided from the counts past the limit
        // (`Over`), and with a table that keeps 7 of them, or none, the
        // others by counting again (`exact_ties`): the same reading
        let (nv, base) = context(2, 3, 1, false, 0);
        let want = read_all(nv, &base).0;
        assert_eq!(want, Ok((1, 6, 3, 0, 0)));
        let tri: Vec<&[i32]> = base.split(|&l| l == 0).filter(|c| c.len() == 3 && c.iter().all(|l| l.unsigned_abs() <= 15)).collect();
        assert_eq!(tri.len(), 60);
        let mut lits = base.clone();
        for _ in 0..16_384 {
            for c in &tri {
                lits.extend_from_slice(c);
                lits.push(0);
            }
        }
        let seen = || TIES_SEEN.with(|c| c.replace([0, 0]));
        seen();
        assert_eq!(read_all(nv, &lits).0, want);
        assert_eq!(seen(), [15, 0]);
        let other = flipped(&lits, &half(1));
        assert_eq!(read_all(nv, &other).0, want);
        assert_eq!(seen(), [15, 0]);
        for (cap, by) in [(7, [7, 8]), (0, [0, 15])] {
            OVER_CAP.with(|c| c.set(cap));
            assert_eq!(read_all(nv, &lits).0, want);
            assert_eq!(seen(), by);
            assert_eq!(read_all(nv, &other).0, want);
            assert_eq!(seen(), by);
        }
        OVER_CAP.with(|c| c.set(OVER_KEEP));
    }

    #[test]
    fn the_counts_again_in_full_are_paid_and_asked_for() {
        // (Codex review round 8) beside the relation of six players, a
        // variable z in (z x y) and in (-z x y), each written 65,536 times
        // or more: both of z's two-byte counts stop at 65,535, and step 1
        // counts it again in full (`exact_ties`). With the two clauses
        // written as often z is no candidate, and with one written more
        // often it is one, also with half of the signs exchanged. (Step 7
        // then turns the formula down, since nothing gives x, y and z a
        // value: a reading that ends there is what the charges are checked
        // on.) First with a table of the counts past the limit that keeps no
        // variable (`Over`), so that z is counted again (`exact_ties`): that
        // pass is paid before it is made and its tables are asked of the
        // memory guard: at every limit around it the reading ends as "budget"
        // below its work and as without a limit at it, and with the k-th
        // memory question answered "no" it ends as "no room". Then with the
        // table: z is decided without that pass and without a table more
        let (nv0, base) = context(2, 3, 1, false, 0);
        let (z, x, y) = (nv0 as i32 + 1, nv0 as i32 + 2, nv0 as i32 + 3);
        let nv = nv0 + 3;
        let with = |pos: usize, neg: usize| {
            let mut lits = base.clone();
            for _ in 0..pos {
                lits.extend_from_slice(&[z, x, y, 0]);
            }
            for _ in 0..neg {
                lits.extend_from_slice(&[-z, x, y, 0]);
            }
            lits
        };
        let ties = || TIES_AT.with(|c| c.replace([0, 0, 0]));
        let end = Err(Why::Not("class-size"));
        OVER_CAP.with(|c| c.set(0));
        // as often: no candidate; not as often: a candidate
        assert_eq!(read_all(nv, &with(65_540, 65_540)).0, end);
        let [a, _, added] = ties();
        assert!(a > 0 && added == 0);
        let lits = with(65_536, 65_540);
        let (full, work) = read_all(nv, &lits);
        let [a, b, added] = ties();
        assert_eq!((full, added), (end, 1));
        assert!(0 < a && a < b && b < work, "{a} {b} {work}");
        assert_eq!(read_all(nv, &flipped(&lits, &half(1))).0, end);
        assert_eq!(ties()[2], 1);
        // and with fewer, z is counted once (in neither list)
        assert_eq!(read_all(nv, &with(1, 4)).0, end);
        assert_eq!(ties(), [0, 0, 0]);
        // every limit around the pass, at its start and at its end, at the
        // end of the reading, and 100 more between
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(false);
        let mut limits: Vec<u64> = (a.saturating_sub(8)..a + 64).chain(b - 64..b + 8).chain(work - 16..=work + 2).collect();
        limits.extend((0..100).map(|i| i * work / 100));
        for limit in limits {
            let mut ticks = 0u64;
            let mut ck = Clock::new(&mut ticks, limit, &stop, UNITS_PER_TICK);
            let r = read(&f, 0, &mut ck).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
            assert!(ticks <= limit, "limit {limit}: {ticks} ticks");
            if limit >= work {
                assert_eq!((r, ticks), (full, work), "limit {limit}");
            } else {
                assert_eq!(r, Err(Why::Budget), "limit {limit}");
            }
        }
        // the memory questions: three more than with z counted once (the
        // list of tied variables at its start and as it grows, the counts
        // in full at the pass)
        let questions = |lits: &[i32]| {
            let f = formula(nv, lits);
            let mut asked = 0;
            loop {
                ROOM_LEFT.with(|c| c.set(Some(asked)));
                let mut ticks = 0u64;
                let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
                let r = read(&f, 0, &mut ck).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
                let left = ROOM_LEFT.with(|c| c.replace(None));
                if r == Err(Why::NoRoom) {
                    assert_eq!(left, Some(0));
                    asked += 1;
                    assert!(asked < 500);
                } else {
                    assert_eq!(r, end, "with {asked} questions answered");
                    return asked;
                }
            }
        };
        assert_eq!(questions(&lits), questions(&with(1, 4)) + 3);
        // with the table: the same decisions, no pass, no table more
        OVER_CAP.with(|c| c.set(OVER_KEEP));
        let seen = || TIES_SEEN.with(|c| c.replace([0, 0]));
        seen();
        assert_eq!(read_all(nv, &with(65_540, 65_540)).0, end);
        assert_eq!(seen(), [1, 0]);
        ties();
        let (r, by_table) = read_all(nv, &lits);
        assert_eq!((r, seen(), ties()), (end, [1, 0], [0, 0, 0]));
        assert!(by_table < work, "{by_table} {work}");
        assert_eq!(questions(&lits), questions(&with(1, 4)));
        let mut limits: Vec<u64> = (by_table - 16..=by_table + 2).collect();
        limits.extend((0..100).map(|i| i * by_table / 100));
        for limit in limits {
            let mut ticks = 0u64;
            let mut ck = Clock::new(&mut ticks, limit, &stop, UNITS_PER_TICK);
            let r = read(&f, 0, &mut ck).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
            assert!(ticks <= limit, "limit {limit}: {ticks} ticks");
            if limit >= by_table {
                assert_eq!((r, ticks), (end, by_table), "limit {limit}");
            } else {
                assert_eq!(r, Err(Why::Budget), "limit {limit}");
            }
        }
    }

    #[test]
    fn the_table_past_the_limit_keeps_each_variable_whole() {
        // `Over` by itself: a variable is kept from its first occurrence past
        // the limit, with both signs; once the table is full, a new variable
        // is not kept at all (never a part of its occurrences); a variable
        // with no occurrence past the limit is not in it
        let mut o = Over { cap: 2, ..Over::new() };
        o.add(5, 0);
        o.add(5, 0);
        o.add(9, 1);
        o.add(5, 1);
        o.add(7, 0);
        o.add(9, 1);
        assert_eq!((o.get(5), o.get(9), o.get(7), o.get(3)), (Some([2, 1]), Some([0, 2]), None, None));
        // a full table of OVER_KEEP variables
        let mut o = Over::new();
        for v in 1..=OVER_KEEP as u32 + 10 {
            o.add(v, (v % 2) as usize);
        }
        assert_eq!(o.used, OVER_KEEP);
        for v in 1..=OVER_KEEP as u32 {
            assert_eq!(o.get(v), Some(if v % 2 == 0 { [1, 0] } else { [0, 1] }), "{v}");
        }
        for v in OVER_KEEP as u32 + 1..=OVER_KEEP as u32 + 10 {
            assert_eq!(o.get(v), None);
        }
        // variables with one home slot: the first OVER_PROBE are kept, and
        // the next ones find no free slot among theirs and are not, though
        // the table keeps more variables
        let home = Over::home(1);
        let same: Vec<u32> = (1..).filter(|&v| Over::home(v) == home).take(OVER_PROBE + 4).collect();
        let mut o = Over::new();
        for &v in &same {
            o.add(v, 0);
            o.add(v, 1);
        }
        assert_eq!(o.used, OVER_PROBE);
        for (i, &v) in same.iter().enumerate() {
            assert_eq!(o.get(v), if i < OVER_PROBE { Some([1, 1]) } else { None }, "{i}");
        }
    }

    /// The reading with the test before the second try (`gate`) or with a
    /// second try whenever the first finds no relations: what it found, its
    /// work, and what became of the second try.
    fn read_second(nv: usize, lits: &[i32], gate: bool) -> (Result<(usize, usize, usize, usize, usize), Why>, u64, Second) {
        let f = formula(nv, lits);
        let (mut ticks, stop, mut second) = (0u64, AtomicBool::new(false), Second::default());
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        SECOND_ALWAYS.with(|c| c.set(!gate));
        let r = read_with(&f, 0, &mut ck, &mut second).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
        SECOND_ALWAYS.with(|c| c.set(false));
        (r, ticks, second)
    }

    /// A formula of relations with a random sign for every pair's literal
    /// "together", some of them read the other way at the first try (copies
    /// of one of a pair's transitivity clauses, or of clauses of three
    /// literals of one element's pairs), and clauses of three literals over
    /// other variables (log/signread-2026-12-31/gate/fuzz_gate.py); with the
    /// number of elements and whether one element's pairs were read the
    /// other way in some relation.
    fn misread(rng: &mut Rng) -> (usize, Vec<i32>, usize, bool) {
        let n = [4, 4, 4, 5, 5, 6, 7][rng.below(7)];
        let nrel = 1 + rng.below(4);
        let all: Vec<(usize, usize)> = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).collect();
        let mut nv = 0usize;
        let mut cl: Vec<Vec<i32>> = Vec::new();
        let mut rels: Vec<Vec<i32>> = Vec::new();
        let mut star_turned = false;
        for _ in 0..nrel {
            let mut lit = vec![0i32; all.len()];
            for &(a, b) in &all {
                nv += 1;
                lit[tri(n, a, b)] = if rng.below(2) == 0 { nv as i32 } else { -(nv as i32) };
            }
            for a in 0..n {
                for b in a + 1..n {
                    for c in b + 1..n {
                        let (x, y, z) = (lit[tri(n, a, b)], lit[tri(n, a, c)], lit[tri(n, b, c)]);
                        cl.extend([vec![-x, -y, z], vec![-x, y, -z], vec![x, -y, -z]]);
                    }
                }
            }
            rels.push(lit);
        }
        for lit in &rels {
            let mode = rng.below(20);
            let mut wrong: Vec<(usize, usize)> = Vec::new();
            if mode < 3 {
                // one element's pairs read the other way: copies of clauses
                // that hold three of their literals "together" (no three of
                // them make a triangle)
                star_turned = true;
                let d = rng.below(n);
                let star: Vec<i32> = all.iter().filter(|&&(a, b)| a == d || b == d).map(|&(a, b)| lit[tri(n, a, b)]).collect();
                let k = star.len();
                for i in 0..k {
                    let trio = vec![star[i], star[(i + 1) % k], star[(i + 2) % k]];
                    for _ in 0..n - 1 + rng.below(3) {
                        cl.push(trio.clone());
                    }
                }
            } else if mode < 6 {
                wrong.push(all[rng.below(all.len())]);
            } else if mode < 10 {
                let d = rng.below(n);
                wrong.extend(all.iter().filter(|&&(a, b)| a == d || b == d));
            } else if mode < 16 {
                let mut pool = all.clone();
                for _ in 0..rng.below((all.len() / 3).max(1) + 1) {
                    wrong.push(pool.swap_remove(rng.below(pool.len())));
                }
            }
            for &(a, b) in &wrong {
                let others: Vec<usize> = (0..n).filter(|&e| e != a && e != b).collect();
                let c = others[rng.below(others.len())];
                let (x, y, z) = (lit[tri(n, a, b)], lit[tri(n, a.min(c), a.max(c))], lit[tri(n, b.min(c), b.max(c))]);
                for _ in 0..n - 1 + rng.below(3) {
                    cl.push(vec![x, -y, -z]);
                }
            }
        }
        let (base, extra) = (nv, rng.below(31));
        nv += extra;
        if extra >= 3 {
            for _ in 0..rng.below(61) {
                let a = base + 1 + rng.below(extra);
                let mut b = a;
                while b == a {
                    b = base + 1 + rng.below(extra);
                }
                let mut c = a;
                while c == a || c == b {
                    c = base + 1 + rng.below(extra);
                }
                cl.push([a, b, c].iter().map(|&v| if rng.below(2) == 0 { v as i32 } else { -(v as i32) }).collect());
            }
        }
        for i in (1..cl.len()).rev() {
            cl.swap(i, rng.below(i + 1));
        }
        let mut lits = Vec::new();
        for c in cl {
            lits.extend(c);
            lits.push(0);
        }
        (nv, lits, n, star_turned)
    }

    #[test]
    fn the_test_before_the_second_try_never_turns_down_a_reading() {
        // random relations with pairs and stars read the other way: the
        // reading with the test (`second_can_read`) ends as it ends with a
        // second try whenever the first finds no relations, and where the
        // test says no it does less work. (These formulas have no counters,
        // so a reading whose relations have their shape ends at a later step,
        // with a reason of its own.) Counted, so that the test is seen to say
        // yes and no: second tries whose relations have their shape, those
        // of four elements where one element's pairs were read the other way
        // (the first try then finds triangles alone, `FirstTry::four`), and
        // second tries turned down (of five elements or more among them:
        // by the counts, not by the test of four elements).
        // SAT_FREEWALKREL_GATE_RUNS sets another number of formulas
        let want: usize = std::env::var("SAT_FREEWALKREL_GATE_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(3000);
        let mut rng = Rng::new(124);
        let (mut runs, mut second_shape, mut four_star, mut turned_down, mut down_large, mut other_reason) = (0, 0, 0, 0, 0, 0);
        for _ in 0..want {
            let (nv, lits, n, star) = misread(&mut rng);
            let (always, always_work, a) = read_second(nv, &lits, false);
            let (gated, gated_work, g) = read_second(nv, &lits, true);
            runs += 1;
            if g.untried > 0 {
                // turned down: the second try reads no relations either (it
                // may end at a later step, with a reason of its own, where
                // the counts of pairs and triangles have the shape and the
                // elements do not: the test of four elements goes by those)
                assert!(always.is_err() && a.turned == g.untried && g.turned == 0, "{lits:?}");
                assert_eq!(gated, Err(Why::Not("relations")));
                assert!(gated_work < always_work, "{gated_work} against {always_work}");
                turned_down += 1;
                down_large += (n >= 5) as usize;
                other_reason += (always != gated) as usize;
            } else {
                assert_eq!(gated, always, "{nv} variables, {lits:?}");
                assert_eq!(a, g);
            }
            if a.turned > 0 && always != Err(Why::Not("relations")) {
                second_shape += 1;
                four_star += (n == 4 && star) as usize;
            }
        }
        assert_eq!(runs, want);
        eprintln!("{runs} formulas: {second_shape} second tries with the shape, {four_star} of four elements after a star; {turned_down} turned down, {down_large} of five elements or more, {other_reason} where the second try ends with another reason");
        if want == 3000 {
            assert!(second_shape >= 1500 && four_star >= 150 && turned_down >= 150 && down_large >= 50, "{second_shape} {four_star} {turned_down} {down_large}");
        }
    }

    #[test]
    fn triangles_alone_make_no_second_try() {
        // four triangles over twelve pair variables, each written twice
        // (every pair variable is then in two clauses "together" and four
        // "apart"), and six variables in no triangle that are candidates too:
        // the first try finds relations of three elements, which is no shape;
        // with four elements every pair is in two triangles, so the twelve
        // pairs would need twelve more pairs among the candidates turned,
        // each in four clauses "apart" after the turn, and the six here are
        // in two. The test says no, and the reading ends as the second try
        // would have, for less work
        let mut lits = Vec::new();
        for t in 0..4i32 {
            let (x, y, z) = (3 * t + 1, 3 * t + 2, 3 * t + 3);
            for _ in 0..2 {
                lits.extend_from_slice(&[-x, -y, z, 0, -x, y, -z, 0, x, -y, -z, 0]);
            }
        }
        // each of variables 13 to 18 in two clauses positive and four
        // negative, with two variables of their own that are in one clause
        let mut free = 19;
        for v in 13..=18i32 {
            for k in 0..6 {
                let l = if k < 2 { v } else { -v };
                lits.extend_from_slice(&[l, free, free + 1, 0]);
                free += 2;
            }
        }
        let nv = (free - 1) as usize;
        let (always, always_work, a) = read_second(nv, &lits, false);
        let (gated, gated_work, g) = read_second(nv, &lits, true);
        assert_eq!(always, Err(Why::Not("relations")));
        assert_eq!(gated, always);
        assert_eq!((a, g), (Second { turned: 6, untried: 0 }, Second { turned: 0, untried: 6 }));
        assert!(gated_work < always_work, "{gated_work} against {always_work}");
        // with signs exchanged the same
        for (k, flip) in sign_changes(12).iter().enumerate() {
            let other = flipped(&lits, flip.as_ref());
            assert_eq!(read_second(nv, &other, true), (gated, gated_work, g), "change {k}");
        }
    }

    #[test]
    fn formulas_without_the_relations_are_not_read() {
        // no clause of three literals
        let lits = [1, 2, 0, -1, -2, 0, 3, 4, 5, 6, 0];
        assert_eq!(read_all(6, &lits).0, Err(Why::Not("ternary")));
        // AND gates: each output is positive in one clause only
        let mut lits = Vec::new();
        for i in 0..20i32 {
            let (a, b, c) = (3 * i + 1, 3 * i + 2, 3 * i + 3);
            lits.extend_from_slice(&[-a, -b, c, 0, a, -c, 0, b, -c, 0]);
        }
        assert_eq!(read_all(60, &lits).0, Err(Why::Not("candidates")));
        // parity constraints x + y + z = 1 over three variables hold the three
        // clauses of a triangle and a fourth, (x y z), that no relation holds
        // over three pairs: each variable is as often positive as negative,
        // so none is a candidate (until 2026-12-31 they were triangles, and a
        // chain of them no relation)
        let mut lits = Vec::new();
        for i in 0..40i32 {
            let v = |k: i32| (i + k) % 40 + 1;
            for (x, y, z) in [(v(0), v(1), v(2)), (v(0), v(3), v(7)), (v(0), v(5), v(11))] {
                lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0, x, y, z, 0]);
            }
        }
        assert_eq!(read_all(40, &lits).0, Err(Why::Not("candidates")));
        // and with clauses of three negative literals besides, which make
        // each variable negative more often (24 against 18): its sign
        // "together" is positive, and the fourth clause, whose three literals
        // agree with it, makes each set no triangle
        let mut more = lits.clone();
        for i in 0..40i32 {
            let v = |k: i32| (i + k) % 40 + 1;
            more.extend_from_slice(&[-v(0), -v(13), -v(17), 0, -v(0), -v(19), -v(23), 0]);
        }
        assert_eq!(read_all(40, &more).0, Err(Why::Not("triangles")));
        // and the same three clauses without the fourth are the chain's
        // triangles: no relation
        let lits3: Vec<i32> = lits.chunks(16).flat_map(|c| c[..12].to_vec()).collect();
        let r = read_all(40, &lits3).0;
        assert!(matches!(r, Err(Why::Not("relations")) | Err(Why::Not("elements"))), "{:?}", r);
        // a transitivity clause missing
        let (nv, lits) = context(3, 2, 2, true, 1);
        let r = read_all(nv, &lits).0;
        assert!(matches!(r, Err(Why::Not(_))), "{:?}", r);
        // a clause over pair variables of no kind
        let (nv, lits) = context(3, 2, 2, true, 2);
        assert_eq!(read_all(nv, &lits).0, Err(Why::Not("pair-clause")));
        // five elements: no class size divides them
        let mut lits = Vec::new();
        let e = |a: usize, b: usize| (tri(5, a, b) + 1) as i32;
        for a in 0..5 {
            for b in a + 1..5 {
                for c in b + 1..5 {
                    let (x, y, z) = (e(a, b), e(a, c), e(b, c));
                    lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0]);
                }
            }
        }
        assert_eq!(read_all(10, &lits).0, Err(Why::Not("class-size")));
        // counters that every class size contradicts: the units that end
        // them ask for s - 1 partners and for none
        let (nv, mut lits) = context(3, 2, 2, false, 0);
        let last = *lits.iter().rev().nth(1).unwrap();
        lits.extend_from_slice(&[-last, 0]);
        assert_eq!(read_all(nv, &lits).0, Err(Why::Not("class-size")));
    }

    /// `lits` with the sign of every variable `v` for which `flip(v)` holds
    /// exchanged: x becomes -x and -x becomes x in every clause.
    fn flipped(lits: &[i32], flip: &dyn Fn(u32) -> bool) -> Vec<i32> {
        lits.iter().map(|&l| if l != 0 && flip(l.unsigned_abs()) { -l } else { l }).collect()
    }

    /// About half of the variables, chosen by a hash of the variable and `seed`.
    fn half(seed: u64) -> impl Fn(u32) -> bool {
        move |v: u32| ((v as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ seed.wrapping_mul(0xC2B2_AE3D_27D4_EB4F)).wrapping_mul(0x1656_67B1_9E37_79F9) >> 63 == 1
    }

    /// The ways to exchange signs the tests try: every variable, the pair
    /// variables only (`pairs` is the last of them), every other variable
    /// only, and four random halves.
    fn sign_changes(pairs: u32) -> Vec<Box<dyn Fn(u32) -> bool>> {
        let mut out: Vec<Box<dyn Fn(u32) -> bool>> = vec![Box::new(|_| true), Box::new(move |v| v <= pairs), Box::new(move |v| v > pairs)];
        for seed in 1..=4 {
            out.push(Box::new(half(seed)));
        }
        out
    }

    #[test]
    fn the_reading_goes_by_literal_and_not_by_sign() {
        // the social golfer formulas with the signs of pair variables, of
        // counter cells or of both exchanged: the same relations, class
        // size, cross clauses and fixed pairs, for the same work
        for (g, s, w, fixed) in [(3, 2, 3, true), (3, 3, 2, false), (4, 2, 3, true), (2, 4, 1, false), (4, 3, 2, false), (2, 4, 2, false)] {
            let (nv, lits) = context(g, s, w, fixed, 0);
            let np = (g * s) * (g * s - 1) / 2;
            let (want, work) = read_all(nv, &lits);
            assert!(want.is_ok(), "{g}-{s}-{w}: {want:?}");
            for (k, flip) in sign_changes((w * np) as u32).iter().enumerate() {
                let other = flipped(&lits, flip.as_ref());
                assert_eq!(read_all(nv, &other), (want, work), "{g}-{s}-{w}, change {k}");
            }
        }
        // one relation of six elements and nothing else, every pair written
        // as "apart": (x' -y z) for (-x -y z) with x' = -x, and so on
        let mut lits = Vec::new();
        let e = |a: usize, b: usize| (tri(6, a, b) + 1) as i32;
        for a in 0..6 {
            for b in a + 1..6 {
                for c in b + 1..6 {
                    let (x, y, z) = (e(a, b), e(a, c), e(b, c));
                    lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0]);
                }
            }
        }
        let apart = flipped(&lits, &|_| true);
        assert_eq!(&apart[..4], &[1, 2, -6, 0]);
        assert_eq!(read_all(15, &apart).0, Ok((1, 6, 2, 0, 0)));
        let model = solve(15, &apart, 0, u64::MAX).unwrap().unwrap();
        assert!(crate::freewalk::satisfies(&model, &apart));
    }

    #[test]
    fn formulas_without_the_relations_are_not_read_whatever_their_signs() {
        // the formulas the reading turns down, with signs exchanged: turned
        // down where they were, for the same work
        let mut cases: Vec<(usize, Vec<i32>, u32)> = Vec::new();
        for defect in [1, 2] {
            let (nv, lits) = context(3, 2, 2, true, defect);
            cases.push((nv, lits, 30));
        }
        let (nv, mut lits) = context(3, 2, 2, false, 0);
        let last = *lits.iter().rev().nth(1).unwrap();
        lits.extend_from_slice(&[-last, 0]);
        cases.push((nv, lits, 30));
        let mut lits = Vec::new();
        for i in 0..40i32 {
            let v = |k: i32| (i + k) % 40 + 1;
            for (x, y, z) in [(v(0), v(1), v(2)), (v(0), v(3), v(7)), (v(0), v(5), v(11))] {
                lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0, x, y, z, 0]);
            }
        }
        cases.push((40, lits, 40));
        for (nv, lits, pairs) in cases {
            let (want, work) = read_all(nv, &lits);
            assert!(matches!(want, Err(Why::Not(_))), "{want:?}");
            for (k, flip) in sign_changes(pairs).iter().enumerate() {
                assert_eq!(read_all(nv, &flipped(&lits, flip.as_ref())), (want, work), "{want:?}, change {k}");
            }
        }
        // a pair "together" in one triangle and "apart" in the three others:
        // the first triangle of a relation of six elements with the sign of
        // one of its variables exchanged in its three clauses only. Its sign
        // "together" is the one of the three others (5 against 7), and in the
        // first triangle two literals or none agree with the signs
        // "together": 19 triangles of the 20, no relation
        let mut lits = Vec::new();
        let e = |a: usize, b: usize| (tri(6, a, b) + 1) as i32;
        for a in 0..6 {
            for b in a + 1..6 {
                for c in b + 1..6 {
                    let (x, y, z) = (e(a, b), e(a, c), e(b, c));
                    lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0]);
                }
            }
        }
        assert_eq!(read_all(15, &lits).0, Ok((1, 6, 2, 0, 0)));
        assert_eq!(&lits[..12], &[-1, -2, 6, 0, -1, -6, 2, 0, -2, -6, 1, 0]);
        for l in lits[..12].iter_mut() {
            if l.unsigned_abs() == 1 {
                *l = -*l;
            }
        }
        assert_eq!(read_all(15, &lits).0, Err(Why::Not("relations")));
    }

    #[test]
    fn the_walk_with_signs_exchanged_finds_the_same_models_exchanged() {
        // the walk goes by pairs and elements, never by a variable's sign:
        // at the same seed it takes the same steps, and its model is the
        // model of the formula as written with the same signs exchanged
        for (g, s, w, fixed) in [(3, 2, 3, true), (3, 3, 4, true), (4, 2, 7, true), (4, 3, 3, false), (3, 2, 5, false)] {
            let (nv, lits) = context(g, s, w, fixed, 0);
            let np = (g * s) * (g * s - 1) / 2;
            for seed in 0..2 {
                let model = solve(nv, &lits, seed, u64::MAX).unwrap().unwrap();
                for (k, flip) in sign_changes((w * np) as u32).iter().enumerate() {
                    let other = flipped(&lits, flip.as_ref());
                    let got = solve(nv, &other, seed, u64::MAX).unwrap().unwrap();
                    assert!(crate::freewalk::satisfies(&got, &other));
                    let want: Vec<bool> = model.iter().enumerate().map(|(v, &x)| if v > 0 && flip(v as u32) { !x } else { x }).collect();
                    assert_eq!(got, want, "{g}-{s}-{w} seed {seed}, change {k}");
                }
            }
        }
    }

    #[test]
    fn the_class_size_is_the_least_that_computes_every_variable() {
        // counters for 3 - 1 partners are met by classes of 4 too (12
        // elements): the reading takes 3
        let (nv, lits) = context(4, 3, 2, false, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((2, 12, 3, 66, 0)));
        // without the units that end the counters classes of 2 compute them
        let (nv, lits) = context(2, 4, 2, false, 3);
        assert_eq!(read_all(nv, &lits).0, Ok((2, 8, 2, 28, 0)));
        // a relation and nothing else: pairs
        let mut lits = Vec::new();
        let e = |a: usize, b: usize| (tri(6, a, b) + 1) as i32;
        for a in 0..6 {
            for b in a + 1..6 {
                for c in b + 1..6 {
                    let (x, y, z) = (e(a, b), e(a, c), e(b, c));
                    lits.extend_from_slice(&[-x, -y, z, 0, -x, -z, y, 0, -y, -z, x, 0]);
                }
            }
        }
        assert_eq!(read_all(15, &lits).0, Ok((1, 6, 2, 0, 0)));
        assert!(solve(15, &lits, 0, u64::MAX).unwrap().is_some());
    }

    #[test]
    fn the_walk_finds_models_and_every_one_satisfies_the_input() {
        // 3-2-3 has room under its fixed pairs; 3-3-4 is the affine plane of
        // order 3; 4-2-7 the seven rounds of eight players; 4-3-3 and 5-2-5
        // have room; 3-2-5 is a 1-factorization of six players
        for (g, s, w, fixed) in [(3, 2, 3, true), (3, 3, 4, true), (4, 2, 7, true), (4, 3, 3, false), (5, 2, 5, true), (3, 2, 5, false)] {
            let (nv, lits) = context(g, s, w, fixed, 0);
            for seed in 0..3 {
                let model = solve(nv, &lits, seed, u64::MAX).unwrap();
                assert!(model.is_some(), "{g}-{s}-{w} seed {seed}");
            }
        }
    }

    #[test]
    fn a_formula_without_a_model_ends_at_the_budget() {
        // 6 players in two groups of three for three weeks: a player would
        // meet six others, and there are five
        let (nv, lits) = context(2, 3, 3, false, 0);
        assert_eq!(read_all(nv, &lits).0, Ok((3, 6, 3, 45, 0)));
        assert_eq!(solve(nv, &lits, 0, 200_000), Ok(None));
    }

    #[test]
    fn the_reading_stops_at_its_limit_and_charges_nothing_past_it() {
        // a reading in one try, and one that tries again (step 4: six copies
        // of a transitivity clause turn a pair variable)
        let (nv, base) = context(3, 2, 2, true, 0);
        let mut again = base.clone();
        for _ in 0..6 {
            again.extend_from_slice(&[-1, -2, 6, 0]);
        }
        for lits in [base, again] {
            let f = formula(nv, &lits);
            let (full, work) = read_all(nv, &lits);
            assert!(full.is_ok() && work > 0);
            let stop = AtomicBool::new(false);
            let mut cuts = 0;
            for limit in 0..=work + 2 {
                let mut ticks = 0u64;
                let mut ck = Clock::new(&mut ticks, limit, &stop, UNITS_PER_TICK);
                let r = read(&f, 0, &mut ck).map(|m| (m.nrel, m.n, m.s, m.cross_pairs.len(), m.pins));
                assert!(ticks <= limit, "limit {limit}: {ticks} ticks");
                if limit >= work {
                    assert_eq!(r, full, "limit {limit}");
                    assert_eq!(ticks, work);
                } else {
                    assert_eq!(r, Err(Why::Budget), "limit {limit}");
                    cuts += 1;
                }
            }
            assert_eq!(cuts, work);
        }
        // and the copies did make it try again
        let mut again = context(3, 2, 2, true, 0).1;
        for _ in 0..6 {
            again.extend_from_slice(&[-1, -2, 6, 0]);
        }
        let f = formula(nv, &again);
        let (mut ticks, stop, mut second) = (0u64, AtomicBool::new(false), Second::default());
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        assert!(read_with(&f, 0, &mut ck, &mut second).is_ok());
        assert!(second.turned > 0);
    }

    #[test]
    fn the_stop_flag_ends_the_reading_and_the_walk() {
        let (nv, lits) = context(3, 3, 4, true, 0);
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(true);
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        assert!(matches!(read(&f, 0, &mut ck), Err(Why::Stopped)));
        let go = AtomicBool::new(false);
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &go, UNITS_PER_TICK);
        let m = read(&f, 0, &mut ck).ok().unwrap();
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, STEP_UNITS_PER_TICK);
        let r = Walk::new(&m, 0, 10, &mut ck).and_then(|mut w| w.run(&mut ck, &mut Told::default()));
        assert_eq!(r, Err(Why::Stopped));
    }

    /// A relation over four elements and `k` auxiliary variables that are
    /// true in every model. Unit propagation gets them in one pass over the
    /// formula when elements 0 and 1 share a class (the first of the chain,
    /// then up the chain in the order of the file) and in `k` passes when
    /// they do not (the last one, then down the chain against that order).
    fn chain(k: usize) -> (usize, Vec<i32>) {
        let e = |a: usize, b: usize| (tri(4, a, b) + 1) as i32;
        let a = |i: usize| (6 + i) as i32;
        let mut lits = Vec::new();
        for x in 0..4 {
            for y in x + 1..4 {
                for z in y + 1..4 {
                    let (p, q, r) = (e(x, y), e(x, z), e(y, z));
                    lits.extend_from_slice(&[-p, -q, r, 0, -p, -r, q, 0, -q, -r, p, 0]);
                }
            }
        }
        lits.extend_from_slice(&[-e(0, 1), a(1), 0, e(0, 1), a(k), 0]);
        for i in 1..k {
            lits.extend_from_slice(&[-a(i), a(i + 1), 0]);
        }
        for i in 1..k {
            lits.extend_from_slice(&[-a(i + 1), a(i), 0]);
        }
        (6 + k, lits)
    }

    #[test]
    fn nothing_is_charged_past_the_budget_of_the_walk() {
        // (Codex review round 1) what follows a find, the other variables by
        // propagation and the check, is paid out of the walk's budget: the
        // walk keeps a part of it back, and a propagation that needs more
        // passes than the part covers ends the step with no answer
        let (nv, lits) = chain(600);
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(false);
        let (mut found, mut cut, mut cut_at_the_end) = (0, 0, 0);
        for seed in 0..24 {
            for walk in [0u64, 50, 2_000, 40_000, u64::MAX] {
                let mut ticks = 0u64;
                let mut told = Told::default();
                let allow = Allow { read: u64::MAX, walk, slack: u64::MAX };
                let r = step(&f, &lits, seed, 10, &allow, &mut ticks, &stop, &mut told);
                let read_work = told.read_work;
                assert!(ticks - read_work <= walk, "seed {seed}, budget {walk}: {} ticks after the reading", ticks - read_work);
                match r {
                    Ok(model) => {
                        assert!(crate::freewalk::satisfies(&model, &lits));
                        found += 1;
                    }
                    Err(Why::Budget) => {
                        assert!(walk != u64::MAX, "seed {seed}: no budget, no answer");
                        cut += 1;
                        cut_at_the_end += told.zero as usize;
                    }
                    Err(e) => panic!("seed {seed}, budget {walk}: {e:?}"),
                }
            }
            // a tick limit of the run: nothing past what it leaves
            for slack in [0u64, 10, 500, 3_000, 1_000_000] {
                let mut ticks = 0u64;
                let mut told = Told::default();
                let allow = Allow { read: u64::MAX, walk: u64::MAX, slack };
                let _ = step(&f, &lits, seed, 10, &allow, &mut ticks, &stop, &mut told);
                assert!(ticks <= slack, "seed {seed}: {ticks} ticks with {slack} left");
            }
        }
        assert!(found >= 24 && cut >= 24, "{found} models, {cut} runs cut");
        assert!(cut_at_the_end > 0, "no run was cut in the propagation after a find: the test does not reach it");
    }

    #[test]
    fn the_copies_of_the_best_state_are_paid() {
        // (Codex review round 1) 300 relations over four elements, pairs
        // only; neighbouring relations may not hold the same pair. Every
        // step that leaves fewer false clauses than ever copies all 1,200
        // slots, however cheap the step was
        let rels = 300;
        let e = |r: usize, a: usize, b: usize| (r * 6 + tri(4, a, b) + 1) as i32;
        let mut lits = Vec::new();
        for r in 0..rels {
            for x in 0..4 {
                for y in x + 1..4 {
                    for z in y + 1..4 {
                        let (p, q, t) = (e(r, x, y), e(r, x, z), e(r, y, z));
                        lits.extend_from_slice(&[-p, -q, t, 0, -p, -t, q, 0, -q, -t, p, 0]);
                    }
                    if r + 1 < rels {
                        lits.extend_from_slice(&[-e(r, x, y), -e(r + 1, x, y), 0]);
                    }
                }
            }
        }
        let f = formula(rels * 6, &lits);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        let m = read(&f, 1, &mut ck).ok().unwrap();
        assert_eq!((m.nrel, m.n, m.s, m.cross_pairs.len()), (rels, 4, 2, 6 * (rels - 1)));
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, STEP_UNITS_PER_TICK);
        let mut w = Walk::new(&m, 1, 10, &mut ck).ok().unwrap();
        let start = *ck.ticks * STEP_UNITS_PER_TICK + ck.units;
        assert_eq!(w.run(&mut ck, &mut Told::default()), Ok(()));
        let paid = *ck.ticks * STEP_UNITS_PER_TICK + ck.units - start;
        // a step: the exchanges tried (4 n per pair changed, 4 (s - 1) pairs) and the one made
        let a_step = 4 * 4 * 4 + 4 * (m.maxdeg as u64 + 1) + 16;
        assert!(w.steps > 50 && w.copied >= 50 * 1200, "{} steps, {} slots copied", w.steps, w.copied);
        // the walk never went back to its best state here, so what was paid
        // is the steps and the copies, to the unit
        assert_eq!(w.perturbs, 0);
        let copies = w.copied / 1200;
        assert_eq!(paid, w.steps * a_step + copies * (1200 / 4 + 1), "{} steps, {} copies", w.steps, copies);
    }

    #[test]
    fn without_room_for_a_table_the_step_ends_and_asks_for_nothing_more() {
        // every table is asked of the memory guard before it is made: with
        // the k-th question answered "no", for every k, the step ends as
        // "no room", and with every question answered it builds the model
        let (nv, lits) = context(3, 2, 3, true, 0);
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(false);
        let allow = Allow { read: u64::MAX, walk: u64::MAX, slack: u64::MAX };
        let mut asked = 0;
        loop {
            ROOM_LEFT.with(|c| c.set(Some(asked)));
            let mut ticks = 0u64;
            let mut told = Told::default();
            let r = step(&f, &lits, 0, 10, &allow, &mut ticks, &stop, &mut told);
            let left = ROOM_LEFT.with(|c| c.replace(None));
            match r {
                Err(Why::NoRoom) => {
                    assert_eq!(left, Some(0));
                    asked += 1;
                    assert!(asked < 500);
                }
                Ok(model) => {
                    assert!(crate::freewalk::satisfies(&model, &lits));
                    break;
                }
                Err(e) => panic!("with {asked} questions answered: {e:?}"),
            }
        }
        assert!(asked >= 30, "{asked} questions: a table that is not asked for?");
    }

    #[test]
    fn a_budget_that_is_used_up_makes_no_table() {
        // (Codex review round 2) a table is paid, then asked of the memory
        // guard, then made. With the budget used up, the charge refuses
        // before the question: were a question asked, it would be answered
        // "no" here, and the step would end as "no room"
        let (nv, lits) = context(3, 2, 3, true, 0);
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(false);
        // the reading
        ROOM_LEFT.with(|c| c.set(Some(0)));
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, 0, &stop, UNITS_PER_TICK);
        let r = read(&f, 0, &mut ck).err();
        ROOM_LEFT.with(|c| c.set(None));
        assert_eq!(r, Some(Why::Budget));
        // the walk
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        let m = read(&f, 0, &mut ck).ok().unwrap();
        let at = ticks;
        ROOM_LEFT.with(|c| c.set(Some(0)));
        let mut ck = Clock::new(&mut ticks, at, &stop, STEP_UNITS_PER_TICK);
        let r = Walk::new(&m, 0, 10, &mut ck).err();
        ROOM_LEFT.with(|c| c.set(None));
        assert_eq!((r, ticks), (Some(Why::Budget), at));
        // the whole step with no budget for the walk asks what the reading
        // asks, and nothing after it
        let asked = |walk: u64| {
            ROOM_LEFT.with(|c| c.set(Some(1_000_000)));
            let mut ticks = 0u64;
            let mut told = Told::default();
            let allow = Allow { read: u64::MAX, walk, slack: u64::MAX };
            let r = step(&f, &lits, 0, 10, &allow, &mut ticks, &stop, &mut told);
            let left = ROOM_LEFT.with(|c| c.replace(None)).unwrap();
            (r.is_ok(), 1_000_000 - left)
        };
        let (found, all) = asked(u64::MAX);
        let (cut, reading) = asked(0);
        assert!(found && !cut);
        assert!(reading >= 20 && all >= reading + 11, "{reading} questions with no budget for the walk, {all} with one");
    }

    #[test]
    fn a_chain_of_fixed_pairs_is_paid_link_by_link() {
        // (Codex review round 3) one relation over 32 elements; the units
        // e(30, 31), e(29, 30), ..., e(0, 1) join the elements into one
        // chain of parent links, and then the unit e(0, 31) comes 20,000
        // times. Every link followed is paid, and the paths are halved as
        // they are walked, so the repeats do not walk the chain again
        let n = 32usize;
        let e = |a: usize, b: usize| (tri(n, a, b) + 1) as i32;
        let mut lits = Vec::new();
        for x in 0..n {
            for y in x + 1..n {
                for z in y + 1..n {
                    let (p, q, r) = (e(x, y), e(x, z), e(y, z));
                    lits.extend_from_slice(&[-p, -q, r, 0, -p, -r, q, 0, -q, -r, p, 0]);
                }
            }
        }
        // (the relation alone reads as classes of two)
        assert!(read_all(n * (n - 1) / 2, &lits).0.is_ok());
        for a in (0..n - 1).rev() {
            lits.extend_from_slice(&[e(a, a + 1), 0]);
        }
        let chain = lits.len();
        let repeats = 20_000usize;
        for _ in 0..repeats {
            lits.extend_from_slice(&[e(0, n - 1), 0]);
        }
        let stop = AtomicBool::new(false);
        let units_of = |lits: &[i32]| {
            let f = formula(n * (n - 1) / 2, lits);
            LINKS.with(|c| c.set(0));
            let mut ticks = 0u64;
            let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
            let r = read(&f, 0, &mut ck).err();
            let units = *ck.ticks * UNITS_PER_TICK + ck.units;
            (r, units, LINKS.with(|c| c.get()))
        };
        // all 32 elements are fixed together: no class size fits
        let (r0, without, links0) = units_of(&lits[..chain]);
        let (r, with, links) = units_of(&lits);
        assert_eq!((r0, r), (Some(Why::Not("class-size")), Some(Why::Not("class-size"))));
        // two finds a repeated unit, and a find in a set whose paths were
        // halved follows two links at the most
        let finds = 2 * repeats as u64;
        assert!(links - links0 >= finds && links - links0 <= 2 * finds, "{} links for {} finds", links - links0, finds);
        assert!(with >= without + 2 * (links - links0), "{} units with the repeats, {} without, {} links", with, without, links - links0);
        // without the repeats: three finds a triangle and one a pair for the
        // relation, two a unit of the chain, one an element at the end
        let finds0 = (3 * n * (n - 1) * (n - 2) / 6 + n * (n - 1) / 2 + 2 * (n - 1) + n) as u64;
        assert!(links0 >= finds0 && links0 <= 4 * finds0, "{} links for {} finds without the repeats", links0, finds0);
        // the stop flag ends the reading in the middle of them
        let raised = AtomicBool::new(true);
        let f = formula(n * (n - 1) / 2, &lits);
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &raised, UNITS_PER_TICK);
        assert_eq!(read(&f, 0, &mut ck).err(), Some(Why::Stopped));
    }

    #[test]
    fn every_step_keeps_the_counts_exact() {
        let (nv, lits) = context(4, 3, 4, true, 0);
        let f = formula(nv, &lits);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let mut ck = Clock::new(&mut ticks, u64::MAX, &stop, UNITS_PER_TICK);
        let m = read(&f, 5, &mut ck).ok().unwrap();
        let mut w = Walk::new(&m, 5, 10, &mut ck).ok().unwrap();
        for _ in 0..400 {
            let Some((rel, a, b)) = w.random_pair() else { panic!("no move") };
            let before = w.flist.len() as i64;
            let d = w.delta(rel, a, b);
            w.swap(rel, a, b);
            assert_eq!(w.flist.len() as i64, before + d, "the price of an exchange is the change it makes");
            // a count from scratch agrees with the counts kept
            let (truth, tc) = (w.truth.clone(), w.tc.clone());
            let mut fl: Vec<u32> = w.flist.clone();
            w.recount(&mut ck).ok().unwrap();
            let mut fl2: Vec<u32> = w.flist.clone();
            fl.sort_unstable();
            fl2.sort_unstable();
            assert!(truth == *w.truth && tc == *w.tc && fl == fl2);
            // the fixed pairs stay together, every class holds s elements
            for rel in 0..m.nrel {
                for a in 0..m.n {
                    let r = m.pin_root[rel * m.n + a] as usize;
                    assert_eq!(w.slot_of[rel * m.n + a] as usize / m.s, w.slot_of[rel * m.n + r] as usize / m.s);
                }
            }
        }
    }
}
