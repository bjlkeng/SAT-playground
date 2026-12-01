//! Not in kissat. The weighing-puzzle pass (bead SAT-playground-d96.7; solver
//! README, "The weighing puzzle read back"; `tools/oddball_read.py` is its
//! mirror and writes the toys of `tests/structweigh.rs`).
//!
//! The puzzle (the `oddball` formulas, github.com/acmihal/oddball): N balls,
//! one of them too light or too heavy, a balance, and W weighings fixed in
//! advance; a table with a row for every run of outcomes names the odd ball.
//! The generator's variables, in its order:
//!
//!   pair  w l r   in weighing w ball l is on the left pan opposite ball r
//!   table ix b e  row ix names ball b as light (e = 0) or heavy (e = 1);
//!                 only the top half of the 3^W rows is written
//!   above them    bookkeeping made by Z3 (counters, names for "one of these")
//!
//! A solution is N different top-half rows, a light-or-heavy sign for each,
//! and as many balls on the left as on the right in every weighing: the
//! signed sum of the rows, read as vectors of -1, 0, +1, is zero. Who stands
//! opposite whom is free. The generator's options cost nothing: `tto` (rows
//! ascending with the ball numbers) is met by numbering the balls by row,
//! `zp` (ball 0 heavy in the top half) by taking the mirror image. With `ttf`
//! (ball b in row b + 1) only the signs are left, and when a weighing would
//! hold an odd number of balls there is no model: the pass says so and steps
//! aside, it refutes nothing.
//!
//! What the pass does, on the input as parsed and before the solver has it:
//!   1. The first test, on the first two clauses and the variable count. It
//!      costs a few comparisons and is not charged; a formula that is not the
//!      puzzle ends here.
//!   2. The reading, one walk over the clauses: N and W from the leading unit
//!      clauses ("no ball opposite itself") and the N clauses "ball b is
//!      named in some row", which must sit exactly where the generator's
//!      variable order puts them; whether rows are forced. Anything else and
//!      the pass declines.
//!   3. Rows and signs by a small local search over N vectors, the pans
//!      paired in ball order, the pair and table variables set.
//!   4. The bookkeeping, by the pass's own unit propagation over the clauses
//!      the placements leave open. What propagation leaves open is set
//!      false. A clause that is then false, or a conflict, and the pass
//!      gives up.
//!   5. The model is checked against every clause of the input
//!      (`freewalk::satisfies`) and handed over through the slot the
//!      free-choice walk's model takes (`solver.freewalk.model`), which the
//!      search answers at once and `witness.rs` prints.
//!
//! The solver is not touched before step 5: the pass reads the stage's
//! buffer and writes tables of its own, which go when it returns. Giving up
//! leaves the work clock higher by the pass's work and nothing else.
//!
//! Work: one `Clock` holds all of it, in units (a literal read, a table entry
//! set), `UNITS_PER_TICK` to a tick of the work clock; `pay` comes before the
//! work it pays and is refused past the limit (`structweighticks`, counted
//! from where the stage stands), which ends the pass as `budget`.
//!
//! Memory: no table of the pass is made or grown without a look at the
//! memory guard (src/room.rs), and none by an allocation that ends the run
//! when it fails. A table whose length is known before it is made (an entry
//! a variable, a row, a ball) comes from `room_for` or `filled`. A list that
//! grows with what the pass finds in the formula (the short clauses kept
//! while reading, the open clauses, the propagation's queue) grows through
//! `push` or `room::try_make_room`. Without room the pass ends as `no-room`
//! (or as `stopped`, when the guard raised the stage's stop flag first) and
//! the search goes on as without it. The stop flag is the stage's (a time
//! limit, a signal, or memory running short: `room::pass`).

use crate::internal::Solver;
use std::sync::atomic::{AtomicBool, Ordering};

/// Units of the pass's work to a tick: the free-choice reading's rate.
pub const UNITS_PER_TICK: u64 = 16;
/// Weighings at most (3^10 rows; the track's formulas have 4 and 5).
const MAX_W: usize = 10;
/// Short all-positive clauses remembered while reading, at most; a formula
/// with more is not read.
const CAP: usize = 1 << 18;
/// Steps of one try of the search for rows and signs, and tries.
const STEPS: usize = 20_000;
const TRIES: usize = 5;
const NEG_UNIT: u8 = 1;
const POS_UNIT: u8 = 2;

/// The pass's place in the solver (`solver.weigh`).
#[derive(Default)]
pub struct Weigh {
    /// A model was built and checked; it is in `solver.freewalk.model`.
    pub built: bool,
    pub status: &'static str,
    /// The pass's own work, in ticks.
    pub work: u64,
}

/// Why the pass ends without a model.
enum Why {
    /// Not read as the puzzle; where the reading stopped.
    Not(&'static str),
    Budget,
    Stopped,
    NoRoom,
    /// Read, and there is no model for a reason the pass can name.
    NoModel(String),
    /// The search for rows and signs did not get there.
    NoRows,
    /// The formula did not take the built placements; where.
    Refused(&'static str),
}

struct Clock<'a> {
    ticks: &'a mut u64,
    budget: u64,
    stop: &'a AtomicBool,
    units: u64,
    last: u64,
}

impl<'a> Clock<'a> {
    /// Pay for `n` units before they are done. A charge the limit does not
    /// cover is refused whole; the stop flag is read every 4,096 units and at
    /// every charge that large.
    #[inline]
    fn pay(&mut self, n: u64) -> Result<(), Why> {
        let u = self.units.saturating_add(n);
        let t = self.ticks.saturating_add(u / UNITS_PER_TICK);
        if t > self.budget {
            return Err(Why::Budget);
        }
        *self.ticks = t;
        self.units = u % UNITS_PER_TICK;
        if n >= 4096 || t - self.last >= 4096 / UNITS_PER_TICK {
            self.last = t;
            if self.stop.load(Ordering::Relaxed) {
                return Err(Why::Stopped);
            }
        }
        Ok(())
    }
}

/// A table of the pass: a list that is given back small.
///
/// The system's allocator (glibc) gives a block of 128 KB or more a mapping
/// of its own and hands it back to the system when it is freed. But every
/// time such a block is freed it also raises that mark to the block's size
/// (up to 32 MB), and from then on keeps smaller blocks in its heap, where a
/// table that grows is copied and leaves a hole. So a pass that frees a
/// table of 4 MB makes every table of the solver below 4 MB cost more
/// address space afterwards. Measured on a formula of 226,000 clauses whose
/// run without the pass lives with 20 MB of address space: after the pass
/// had run and freed its tables the run needed 27 MB, and it needs 23 MB
/// with the tables given back as here. 23 MB is also what the run needs when
/// the pass is cut at its first charge and makes no table at all (the
/// stage's buffer accounts for those three). The memory sweeps of
/// tests/structweigh.rs hold the pass to that.
///
/// So a table is first cut down to a page, which the allocator does in
/// place and which returns the rest of the mapping to the system, and only
/// then freed: the block that is freed is small, and the allocator's mark
/// stays where it was.
struct Table<T>(Vec<T>);

/// What a table is cut down to before it is freed, in bytes.
const GIVEN_BACK: usize = 4096;

impl<T> Table<T> {
    fn new() -> Table<T> {
        Table(Vec::new())
    }

    /// The list itself, for what outlives the pass (the model).
    fn into_vec(mut self) -> Vec<T> {
        std::mem::take(&mut self.0)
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

/// An empty table with room for `n` entries. The memory guard is asked
/// first (src/room.rs), and the allocation itself may fail too: either way
/// the pass ends as `no-room`, the run does not. A table made here never
/// grows: what is put into it stays within `n`.
fn room_for<T>(n: usize) -> Result<Table<T>, Why> {
    let bytes = (n as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    if crate::room::ask(bytes).is_err() {
        return Err(Why::NoRoom);
    }
    let mut table: Table<T> = Table::new();
    if table.try_reserve_exact(n).is_err() {
        return Err(Why::NoRoom);
    }
    Ok(table)
}

/// `n` entries of `value`, made as `room_for` makes a table.
fn filled<T: Clone>(n: usize, value: T) -> Result<Table<T>, Why> {
    let mut table = room_for(n)?;
    table.resize(n, value);
    Ok(table)
}

/// One more entry in a table that grows with what the pass finds. The table
/// grows through the memory guard (`room::try_make_room`): by doubling with
/// room for that, by less without, and not at all when the memory is not
/// there. Then the pass ends as `no-room`. (When the guard has to dip into
/// its reserve it raises the stage's stop flag, and the pass ends as
/// `stopped` at its next look.)
#[inline]
fn push<T>(table: &mut Table<T>, entry: T) -> Result<(), Why> {
    if !crate::room::try_make_room(&mut table.0, 1) {
        return Err(Why::NoRoom);
    }
    table.push(entry);
    Ok(())
}

/// N balls, W weighings and the generator's variable numbers.
struct Puzzle {
    n: usize,
    w: usize,
    /// Rows of the top half: (3^W - 1) / 2.
    half: usize,
    /// Pair variables: 1..=np.
    np: usize,
    /// Pair and table variables: 1..=nprim.
    nprim: usize,
    pow3: [usize; MAX_W + 1],
}

impl Puzzle {
    fn new(n: usize, w: usize) -> Option<Puzzle> {
        if n < 3 || w < 2 || w > MAX_W {
            return None;
        }
        let mut pow3 = [1usize; MAX_W + 1];
        for i in 1..=MAX_W {
            pow3[i] = pow3[i - 1] * 3;
        }
        let half = pow3[w] / 2;
        let np = w.checked_mul(n)?.checked_mul(n)?;
        let nprim = half.checked_mul(2)?.checked_mul(n)?.checked_add(np)?;
        if nprim > i32::MAX as usize {
            return None;
        }
        Some(Puzzle { n, w, half, np, nprim, pow3 })
    }

    fn pvar(&self, w: usize, l: usize, r: usize) -> usize {
        w * self.n * self.n + l * self.n + r + 1
    }

    fn tvar(&self, ix: usize, b: usize, e: usize) -> usize {
        self.np + ix * 2 * self.n + 2 * b + e + 1
    }

    /// Row `ix` in weighing `w`: -1 the right pan goes down, 0 level, +1 the
    /// left pan goes down. Weighing 0 is the most significant digit of `ix`.
    fn digit(&self, ix: usize, w: usize) -> i32 {
        ((ix / self.pow3[self.w - 1 - w]) % 3) as i32 - 1
    }
}

struct Reading {
    pz: Puzzle,
    tto: bool,
    zp: bool,
    ttf: bool,
}

/// The first test, free: the first two clauses are the units "ball 0 is not
/// opposite itself in weighing 0" and the same for ball 1, which gives N, and
/// the variables are enough for two weighings. None: not the puzzle.
fn first_test(lits: &[i32], max_var: usize) -> Option<usize> {
    if lits.len() < 4 || lits[0] != -1 || lits[1] != 0 || lits[3] != 0 || lits[2] > -5 {
        return None;
    }
    let n = (-(lits[2] as i64)) as usize - 2;
    let two = n.checked_mul(n)?.checked_mul(2)?.checked_add(n.checked_mul(8)?)?;
    if two > max_var {
        return None;
    }
    Some(n)
}

/// The reading (step 2 of the module's head).
fn read(lits: &[i32], max_var: usize, n: usize, clock: &mut Clock) -> Result<Reading, Why> {
    // the leading unit clauses, weighing by weighing
    let mut k = 0usize;
    let mut i = 0usize;
    while k < MAX_W * n && i + 1 < lits.len() && lits[i] < 0 && lits[i + 1] == 0 {
        let want = (k / n) * n * n + (k % n) * (n + 1) + 1;
        if (-(lits[i] as i64)) as usize != want {
            break;
        }
        k += 1;
        i += 2;
    }
    clock.pay(k as u64 + 1)?;
    let cands: Vec<Puzzle> = (2..=(k / n).min(MAX_W)).rev().filter_map(|w| Puzzle::new(n, w)).filter(|p| p.nprim <= max_var).collect();
    if cands.is_empty() {
        return Err(Why::Not("first-units"));
    }
    // one walk over the clauses: the unit clauses, the short all-positive
    // clauses, and the clauses as long as "ball b is named in some row"
    clock.pay(max_var as u64 + 1)?;
    let mut flag = filled(max_var + 1, 0u8)?;
    // (`cands` and `lens` have nine entries at the most; the three lists
    // below grow with the formula, through `push`)
    let lens: Vec<usize> = cands.iter().map(|p| p.pow3[p.w] - 1).collect();
    let mut wide: Table<(usize, usize)> = Table::new();
    let mut pos2: Table<(i32, i32)> = Table::new();
    let mut named: Table<(i32, i32, i32)> = Table::new();
    let mut paid = 0usize;
    let mut i = 0usize;
    while i < lits.len() {
        let mut j = i;
        loop {
            if j >= paid {
                let block = (lits.len() - paid).min(4096);
                clock.pay(block as u64)?;
                paid += block;
            }
            if j >= lits.len() || lits[j] == 0 {
                break;
            }
            j += 1;
        }
        let c = &lits[i..j];
        match c.len() {
            0 => return Err(Why::Not("empty-clause")),
            1 => flag[c[0].unsigned_abs() as usize] |= if c[0] < 0 { NEG_UNIT } else { POS_UNIT },
            2 => {
                if c[0] > 0 && c[1] > 0 {
                    if pos2.len() + named.len() >= CAP {
                        return Err(Why::Not("capacity"));
                    }
                    push(&mut pos2, (c[0].min(c[1]), c[0].max(c[1])))?;
                }
            }
            3 => {
                if c.iter().filter(|&&l| l < 0).count() == 1 {
                    if pos2.len() + named.len() >= CAP {
                        return Err(Why::Not("capacity"));
                    }
                    let x = *c.iter().find(|&&l| l < 0).unwrap();
                    let mut p = c.iter().copied().filter(|&l| l > 0);
                    let (a, b) = (p.next().unwrap(), p.next().unwrap());
                    push(&mut named, (a.min(b), a.max(b), -x))?;
                }
            }
            len => {
                if lens.contains(&len) {
                    clock.pay(len as u64)?;
                    if c.iter().all(|&l| l > 0) {
                        if wide.len() >= CAP {
                            return Err(Why::Not("capacity"));
                        }
                        push(&mut wide, (i, len))?;
                    }
                }
            }
        }
        i = j + 1;
    }
    // "ball b is named in some row", once for every ball, exactly where the
    // generator's variable order puts the table
    let mut found: Option<Puzzle> = None;
    'cand: for pz in cands {
        let len = pz.pow3[pz.w] - 1;
        // (the clauses of this length are counted and then gone through
        // where they stand in `wide`: no list of them is made)
        if wide.iter().filter(|x| x.1 == len).count() != pz.n {
            continue;
        }
        clock.pay((pz.n as u64).saturating_mul(2 * len as u64 + 1))?;
        let mut ball = filled(pz.n, false)?;
        let mut entry = filled(len, false)?;
        for off in wide.iter().filter(|x| x.1 == len).map(|x| x.0) {
            let c = &lits[off..off + len];
            let v0 = c[0] as usize;
            if v0 <= pz.np || v0 > pz.nprim {
                continue 'cand;
            }
            let b = ((v0 - pz.np - 1) / 2) % pz.n;
            if ball[b] {
                continue 'cand;
            }
            ball[b] = true;
            entry.fill(false);
            for &l in c {
                let v = l as usize;
                if v <= pz.np || v > pz.nprim {
                    continue 'cand;
                }
                let t = v - pz.np - 1;
                let e = (t / (2 * pz.n)) * 2 + t % 2;
                if (t / 2) % pz.n != b || entry[e] {
                    continue 'cand;
                }
                entry[e] = true;
            }
        }
        found = Some(pz);
        break;
    }
    let Some(pz) = found else { return Err(Why::Not("named-clauses")) };
    // no ball stands opposite itself, and no pair or table variable is fixed
    // true (the generator's first-weighing option does that: not handled)
    clock.pay((pz.w * pz.n + pz.nprim) as u64)?;
    for w in 0..pz.w {
        for b in 0..pz.n {
            if flag[pz.pvar(w, b, b)] & NEG_UNIT == 0 {
                return Err(Why::Not("self-pairs"));
            }
        }
    }
    if flag[1..=pz.nprim].iter().any(|&f| f & POS_UNIT != 0) {
        return Err(Why::Not("fixed-true"));
    }
    // forced rows: "ball b is in row b + 1", as a clause of the two table
    // entries or behind a name that a unit clause sets
    clock.pay(20 * (pos2.len() + named.len()) as u64 + 40 * pz.n as u64 + 1)?;
    for &(a, b, x) in named.iter() {
        if flag[x as usize] & POS_UNIT != 0 {
            push(&mut pos2, (a, b))?;
        }
    }
    pos2.sort_unstable();
    let forced = if pz.n < pz.half {
        (0..pz.n).filter(|&b| pos2.binary_search(&(pz.tvar(b + 1, b, 0) as i32, pz.tvar(b + 1, b, 1) as i32)).is_ok()).count()
    } else {
        0
    };
    if forced != 0 && forced != pz.n {
        return Err(Why::Not("forced-rows"));
    }
    // the two free options, for the report
    clock.pay(2 * (pz.half * pz.n) as u64 + pz.half as u64)?;
    let slack = pz.half - pz.n.min(pz.half);
    let mut windows = 0usize;
    let mut tto = true;
    for ix in 0..pz.half {
        for b in 0..pz.n {
            if b > ix || ix > b + slack {
                windows += 1;
                tto &= flag[pz.tvar(ix, b, 0)] & NEG_UNIT != 0 && flag[pz.tvar(ix, b, 1)] & NEG_UNIT != 0;
            }
        }
    }
    tto &= windows > 0;
    let zp = (0..pz.half).all(|ix| flag[pz.tvar(ix, 0, 0)] & NEG_UNIT != 0);
    Ok(Reading { pz, tto, zp, ttf: forced != 0 })
}

/// A small generator of its own (splitmix64), so the pass draws nothing from
/// the solver's.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Uniform in 0..n (n below 2^32, not 0).
    fn below(&mut self, n: usize) -> usize {
        (((self.next() >> 32) * n as u64) >> 32) as usize
    }
    fn sign(&mut self) -> i32 {
        if self.next() & 1 == 0 {
            1
        } else {
            -1
        }
    }
}

type RowVec = [i32; MAX_W];

/// A weighing in which an odd number of the rows put their ball on the
/// scale, with that number. The balls on the scale stand in pairs, so no
/// light-or-heavy choice helps.
fn odd_weighing(pz: &Puzzle, vecs: &[RowVec], rows: &[usize]) -> Option<(usize, usize)> {
    for w in 0..pz.w {
        let on = rows.iter().filter(|&&ix| vecs[ix][w] != 0).count();
        if on % 2 == 1 {
            return Some((w, on));
        }
    }
    None
}

/// One try of the local search: rows (unless `fixed`) and signs, +1 heavy
/// and -1 light, whose signed sum is zero in every weighing. Ok(None): the
/// steps ran out.
fn balance(pz: &Puzzle, vecs: &[RowVec], fixed: Option<&[usize]>, rng: &mut Rng, clock: &mut Clock) -> Result<Option<Table<(usize, i32)>>, Why> {
    let (n, w) = (pz.n, pz.w);
    clock.pay((pz.half + 2 * n) as u64)?;
    // (every list here has a length known before it is made: `room_for`)
    let (mut rows, mut free): (Table<usize>, Table<usize>) = match fixed {
        Some(r) => {
            let mut rows = room_for(r.len())?;
            rows.extend_from_slice(r);
            (rows, Table::new())
        }
        None => {
            let mut all: Table<usize> = room_for(pz.half)?;
            all.extend(0..pz.half);
            for i in 0..n {
                let j = i + rng.below(pz.half - i);
                all.swap(i, j);
            }
            let mut rest: Table<usize> = room_for(pz.half - n)?;
            rest.extend_from_slice(&all[n..]);
            all.truncate(n);
            (all, rest)
        }
    };
    let mut sign: Table<i32> = room_for(n)?;
    sign.extend((0..n).map(|_| rng.sign()));
    let mut tot: RowVec = [0; MAX_W];
    for i in 0..n {
        for d in 0..w {
            tot[d] += sign[i] * vecs[rows[i]][d];
        }
    }
    let samples = if free.is_empty() { 0 } else { n.min(12) };
    let step_cost = (n * w + samples * free.len() * 2 * w + 8) as u64;
    for _ in 0..STEPS {
        let cost: i32 = tot[..w].iter().map(|t| t.abs()).sum();
        if cost == 0 {
            let mut found: Table<(usize, i32)> = room_for(n)?;
            found.extend(rows.iter().copied().zip(sign.iter().copied()));
            return Ok(Some(found));
        }
        clock.pay(step_cost)?;
        // the best single change, one of the ties at random: a ball's sign,
        // or another row for one of a few balls
        let mut best = i32::MAX;
        let mut ties = 0usize;
        let mut pick = (0usize, usize::MAX, 0i32);
        for i in 0..n {
            let (v, s) = (&vecs[rows[i]], sign[i]);
            let c: i32 = (0..w).map(|d| (tot[d] - 2 * s * v[d]).abs()).sum();
            if c < best {
                best = c;
                ties = 0;
            }
            if c == best {
                ties += 1;
                if rng.below(ties) == 0 {
                    pick = (i, usize::MAX, -s);
                }
            }
        }
        for _ in 0..samples {
            let i = rng.below(n);
            let (v, s) = (&vecs[rows[i]], sign[i]);
            let mut base: RowVec = [0; MAX_W];
            for d in 0..w {
                base[d] = tot[d] - s * v[d];
            }
            for (fi, &jx) in free.iter().enumerate() {
                let u = &vecs[jx];
                for s2 in [1, -1] {
                    let c: i32 = (0..w).map(|d| (base[d] + s2 * u[d]).abs()).sum();
                    if c < best {
                        best = c;
                        ties = 0;
                    }
                    if c == best {
                        ties += 1;
                        if rng.below(ties) == 0 {
                            pick = (i, fi, s2);
                        }
                    }
                }
            }
        }
        if best >= cost && rng.below(1000) < 300 {
            // no change helps: any move, three times in ten
            let i = rng.below(n);
            pick = (i, usize::MAX, -sign[i]);
            if !free.is_empty() && rng.next() & 1 == 0 {
                pick = (i, rng.below(free.len()), rng.sign());
            }
        }
        let (i, fi, s2) = pick;
        let old = rows[i];
        let new = if fi == usize::MAX { old } else { free[fi] };
        for d in 0..w {
            tot[d] += s2 * vecs[new][d] - sign[i] * vecs[old][d];
        }
        if fi != usize::MAX {
            free[fi] = old;
            rows[i] = new;
        }
        sign[i] = s2;
    }
    Ok(None)
}

/// Step 3: the pair and table variables that are true, from rows and signs.
/// Balls are numbered by row, and the whole plan is mirrored when ball 0
/// would be light.
fn placements(r: &Reading, seed: u64, clock: &mut Clock) -> Result<Table<usize>, Why> {
    let pz = &r.pz;
    if pz.n > pz.half {
        return Err(Why::NoModel("reason=more-balls-than-rows".to_string()));
    }
    clock.pay((pz.half * pz.w) as u64)?;
    let mut vecs: Table<RowVec> = room_for(pz.half)?;
    vecs.extend((0..pz.half).map(|ix| {
        let mut v: RowVec = [0; MAX_W];
        for d in 0..pz.w {
            v[d] = pz.digit(ix, d);
        }
        v
    }));
    let fixed: Option<Table<usize>> = if r.ttf || pz.n == pz.half {
        let mut rows: Table<usize> = room_for(pz.n)?;
        if r.ttf {
            rows.extend(1..=pz.n);
        } else {
            rows.extend(0..pz.half);
        }
        Some(rows)
    } else {
        None
    };
    if let Some(rows) = &fixed {
        if let Some((w, on)) = odd_weighing(pz, &vecs, rows) {
            return Err(Why::NoModel(format!("reason=odd-weighing weighing={} balls_on={}", w, on)));
        }
    }
    let mut rng = Rng(seed ^ 0x6f64_6462_616c_6c00);
    let mut found = None;
    for _ in 0..TRIES {
        if let Some(rs) = balance(pz, &vecs, fixed.as_ref().map(|rows| rows.as_slice()), &mut rng, clock)? {
            found = Some(rs);
            break;
        }
    }
    let Some(mut rs) = found else { return Err(Why::NoRows) };
    rs.sort_unstable();
    if rs[0].1 < 0 {
        for x in rs.iter_mut() {
            x.1 = -x.1;
        }
    }
    clock.pay((pz.n * (pz.w + 1)) as u64)?;
    // (one entry a ball, and a pair for every two balls in every weighing
    // at the most; the two pans hold at most every ball, and are made once)
    let mut on: Table<usize> = room_for(pz.n * (pz.w + 1))?;
    for (b, &(ix, s)) in rs.iter().enumerate() {
        on.push(pz.tvar(ix, b, if s > 0 { 1 } else { 0 }));
    }
    let mut left: Table<usize> = room_for(pz.n)?;
    let mut right: Table<usize> = room_for(pz.n)?;
    for w in 0..pz.w {
        // a heavy ball is on the pan that goes down
        left.clear();
        right.clear();
        left.extend((0..pz.n).filter(|&b| rs[b].1 * vecs[rs[b].0][w] > 0));
        right.extend((0..pz.n).filter(|&b| rs[b].1 * vecs[rs[b].0][w] < 0));
        if left.len() != right.len() {
            return Err(Why::Refused("pans"));
        }
        for (&l, &r) in left.iter().zip(right.iter()) {
            on.push(pz.pvar(w, l, r));
        }
    }
    Ok(on)
}

/// Step 4: the model. The pair and table variables as placed; the
/// bookkeeping by unit propagation over the clauses the placements leave
/// open, and false where propagation leaves a variable open. Returns the
/// model with the counts of open clauses and of variables left open.
fn complete(lits: &[i32], max_var: usize, pz: &Puzzle, on: &[usize], clock: &mut Clock) -> Result<(Table<bool>, usize, usize), Why> {
    const OPEN: u8 = 0;
    const TRUE: u8 = 1;
    const FALSE: u8 = 2;
    clock.pay(2 * (max_var as u64 + 1))?;
    // (the values now and the model at the end, asked together here so that
    // a formula without room for both ends early; each is asked again when
    // it is made)
    if crate::room::ask(2 * (max_var as u64 + 1)).is_err() {
        return Err(Why::NoRoom);
    }
    let mut val = filled(max_var + 1, OPEN)?;
    val[1..=pz.nprim].fill(FALSE);
    for &v in on {
        val[v] = TRUE;
    }
    // the clauses no placement satisfies, without their (false) pair and
    // table literals
    let mut open: Table<i32> = Table::new();
    let mut starts: Table<u32> = Table::new();
    let mut paid = 0usize;
    let mut i = 0usize;
    while i < lits.len() {
        let mut sat = false;
        let first = open.len();
        let mut j = i;
        loop {
            if j >= paid {
                let block = (lits.len() - paid).min(4096);
                clock.pay(block as u64)?;
                paid += block;
            }
            if j >= lits.len() || lits[j] == 0 {
                break;
            }
            if !sat {
                let l = lits[j];
                let x = val[l.unsigned_abs() as usize];
                if x == OPEN {
                    if !crate::room::try_make_room(&mut open.0, 2) {
                        return Err(Why::NoRoom);
                    }
                    open.push(l);
                } else if (x == TRUE) == (l > 0) {
                    sat = true;
                }
            }
            j += 1;
        }
        if sat {
            open.truncate(first);
        } else if open.len() == first {
            return Err(Why::Refused("placements"));
        } else {
            if open.len() >= u32::MAX as usize - 1 || !crate::room::try_make_room(&mut starts.0, 2) {
                return Err(Why::NoRoom);
            }
            starts.push(first as u32);
            open.push(0);
        }
        i = j + 1;
    }
    let clauses = starts.len();
    push(&mut starts, open.len() as u32)?;
    // unit propagation over them: for each literal the clauses it is in
    let naux = max_var - pz.nprim;
    let code = |l: i32| -> usize { 2 * (l.unsigned_abs() as usize - pz.nprim - 1) + (l < 0) as usize };
    // (the index of where each literal's clauses start, a second copy of it
    // to fill them in by, and the clause numbers themselves)
    clock.pay(3 * open.len() as u64 + 4 * naux as u64 + 2)?;
    if crate::room::ask(4 * open.len() as u64 + 16 * naux as u64 + 8).is_err() {
        return Err(Why::NoRoom);
    }
    let mut at = filled(2 * naux + 1, 0u32)?;
    for &l in open.iter().filter(|&&l| l != 0) {
        at[code(l) + 1] += 1;
    }
    for c in 0..2 * naux {
        at[c + 1] += at[c];
    }
    let mut occ = filled(at[2 * naux] as usize, 0u32)?;
    let mut fill: Table<u32> = room_for(at.len())?;
    fill.extend_from_slice(&at);
    let mut queue: Table<i32> = Table::new();
    for ci in 0..clauses {
        let (s, e) = (starts[ci] as usize, starts[ci + 1] as usize - 1);
        for &l in &open[s..e] {
            occ[fill[code(l)] as usize] = ci as u32;
            fill[code(l)] += 1;
        }
        if e - s == 1 {
            if !crate::room::try_make_room(&mut queue.0, 1) {
                return Err(Why::NoRoom);
            }
            queue.push(open[s]);
        }
    }
    drop(fill);
    while let Some(l) = queue.pop() {
        let v = l.unsigned_abs() as usize;
        let want = if l > 0 { TRUE } else { FALSE };
        if val[v] != OPEN {
            if val[v] != want {
                return Err(Why::Refused("propagation"));
            }
            continue;
        }
        val[v] = want;
        let f = code(-l);
        for k in at[f] as usize..at[f + 1] as usize {
            let ci = occ[k] as usize;
            let (s, e) = (starts[ci] as usize, starts[ci + 1] as usize - 1);
            clock.pay((e - s) as u64 + 1)?;
            let mut unit = 0i32;
            let mut n_open = 0usize;
            let mut sat = false;
            for &m in &open[s..e] {
                let x = val[m.unsigned_abs() as usize];
                if x == OPEN {
                    n_open += 1;
                    unit = m;
                } else if (x == TRUE) == (m > 0) {
                    sat = true;
                    break;
                }
            }
            if sat || n_open > 1 {
                continue;
            }
            if n_open == 0 {
                return Err(Why::Refused("propagation"));
            }
            if !crate::room::try_make_room(&mut queue.0, 1) {
                return Err(Why::NoRoom);
            }
            queue.push(unit);
        }
    }
    // what is left open is false; every open clause must hold then
    clock.pay(open.len() as u64 + max_var as u64 + 1)?;
    let left = val[pz.nprim + 1..].iter().filter(|&&x| x == OPEN).count();
    for ci in 0..clauses {
        let (s, e) = (starts[ci] as usize, starts[ci + 1] as usize - 1);
        if !open[s..e].iter().any(|&m| (val[m.unsigned_abs() as usize] == TRUE) == (m > 0)) {
            return Err(Why::Refused("left-open"));
        }
    }
    // the model: the lists of the propagation go first, then it is asked
    drop(queue);
    drop(occ);
    drop(at);
    let mut model: Table<bool> = room_for(max_var + 1)?;
    model.extend(val.iter().map(|&x| x == TRUE));
    Ok((model, clauses, left))
}

fn options_name(r: &Reading) -> String {
    let names: Vec<&str> = [("tto", r.tto), ("zp", r.zp), ("ttf", r.ttf)].iter().filter(|x| x.1).map(|x| x.0).collect();
    if names.is_empty() {
        "none".to_string()
    } else {
        names.join("+")
    }
}

/// The pass, on the input as parsed (`lits`, every clause ended by 0), up to
/// the tick count `budget`. True when it built a model that satisfies every
/// clause of `lits`; the model is then in `solver.freewalk.model`.
pub fn run(solver: &mut Solver, lits: &[i32], budget: u64, stop: &AtomicBool) -> bool {
    let max_var = solver.structure.max_var.max(0) as usize;
    let Some(n) = first_test(lits, max_var) else {
        solver.weigh.status = "not-the-puzzle";
        println!("c structweigh status=not-the-puzzle at=first-clauses work=0");
        return false;
    };
    let started = std::time::Instant::now();
    let before = solver.statistics.ticks;
    let seed = solver.options.seed as u64;
    let mut clock = Clock { ticks: &mut solver.statistics.ticks, budget, stop, units: 0, last: before };
    let mut detail = String::new();
    let outcome: Result<Vec<bool>, Why> = (|| {
        let r = read(lits, max_var, n, &mut clock)?;
        detail = format!(" balls={} weighings={} options={}", r.pz.n, r.pz.w, options_name(&r));
        let on = placements(&r, seed, &mut clock)?;
        let (model, open, left) = complete(lits, max_var, &r.pz, &on, &mut clock)?;
        detail.push_str(&format!(" open_clauses={} left_open={}", open, left));
        // the check against every clause of the input, paid first
        clock.pay(lits.len() as u64)?;
        if !crate::freewalk::satisfies(&model, lits) {
            return Err(Why::Refused("check"));
        }
        Ok(model.into_vec())
    })();
    let work = solver.statistics.ticks - before;
    solver.weigh.work = work;
    let (status, extra): (&'static str, String) = match &outcome {
        Ok(_) => ("built", String::new()),
        Err(Why::Not(at)) => ("not-the-puzzle", format!(" at={}", at)),
        Err(Why::Budget) => ("budget", String::new()),
        Err(Why::Stopped) => ("stopped", String::new()),
        Err(Why::NoRoom) => ("no-room", String::new()),
        Err(Why::NoModel(why)) => ("no-model", format!(" {}", why)),
        Err(Why::NoRows) => ("no-rows", String::new()),
        Err(Why::Refused(at)) => ("refused", format!(" at={}", at)),
    };
    solver.weigh.status = status;
    println!("c structweigh status={}{}{} work={} ms={}", status, extra, detail, work, started.elapsed().as_millis());
    match outcome {
        Ok(model) => {
            solver.weigh.built = true;
            solver.freewalk.model = Some(model);
            true
        }
        Err(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vecs(pz: &Puzzle) -> Vec<RowVec> {
        (0..pz.half)
            .map(|ix| {
                let mut v: RowVec = [0; MAX_W];
                for d in 0..pz.w {
                    v[d] = pz.digit(ix, d);
                }
                v
            })
            .collect()
    }

    #[test]
    fn rows_and_variable_numbers() {
        let pz = Puzzle::new(4, 3).unwrap();
        assert_eq!((pz.half, pz.np, pz.nprim), (13, 48, 48 + 104));
        // row 0 is "right pan down" three times, row 12 the last of the top half
        assert_eq!((0..3).map(|w| pz.digit(0, w)).collect::<Vec<_>>(), [-1, -1, -1]);
        assert_eq!((0..3).map(|w| pz.digit(12, w)).collect::<Vec<_>>(), [0, 0, -1]);
        assert_eq!(pz.pvar(2, 3, 1), 2 * 16 + 3 * 4 + 1 + 1);
        assert_eq!(pz.tvar(7, 2, 1), 48 + 7 * 8 + 4 + 1 + 1);
        assert!(Puzzle::new(2, 3).is_none() && Puzzle::new(5, 1).is_none() && Puzzle::new(5, MAX_W + 1).is_none());
        assert!(Puzzle::new(1 << 20, 5).is_none(), "more variables than a literal can name");
    }

    #[test]
    fn the_first_test_is_two_clauses() {
        // 4 balls: -1, then -(4 + 2)
        assert_eq!(first_test(&[-1, 0, -6, 0, 7, 8, 0], 1000), Some(4));
        assert_eq!(first_test(&[-1, 0, -6, 0], 2 * 16 + 31), None, "not enough variables for two weighings");
        assert_eq!(first_test(&[1, 0, -6, 0], 1000), None);
        assert_eq!(first_test(&[-1, 0, -4, 0], 1000), None, "two balls");
        assert_eq!(first_test(&[-1, 2, 0, -6, 0], 1000), None);
        assert_eq!(first_test(&[-1, 0], 1000), None);
    }

    #[test]
    fn the_search_balances_free_and_forced_rows() {
        let stop = AtomicBool::new(false);
        for (n, w) in [(3, 2), (9, 3), (12, 3), (26, 4), (39, 4), (51, 5), (80, 5), (112, 5), (120, 5)] {
            let pz = Puzzle::new(n, w).unwrap();
            let vs = vecs(&pz);
            let mut ticks = 0u64;
            let mut clock = Clock { ticks: &mut ticks, budget: u64::MAX, stop: &stop, units: 0, last: 0 };
            let mut rng = Rng(n as u64);
            let mut got = None;
            for _ in 0..TRIES {
                got = balance(&pz, &vs, None, &mut rng, &mut clock).ok().unwrap();
                if got.is_some() {
                    break;
                }
            }
            let rs = got.unwrap_or_else(|| panic!("{} balls, {} weighings: no rows", n, w));
            let mut rows: Vec<usize> = rs.iter().map(|x| x.0).collect();
            rows.sort_unstable();
            rows.dedup();
            assert_eq!(rows.len(), n, "{} {}: a row twice", n, w);
            for d in 0..w {
                assert_eq!(rs.iter().map(|&(ix, s)| s * vs[ix][d]).sum::<i32>(), 0, "{} {}: weighing {}", n, w, d);
            }
        }
        // forced rows 1..=112 with five weighings balance (oddball_112_5_ttf)
        let pz = Puzzle::new(112, 5).unwrap();
        let vs = vecs(&pz);
        let rows: Vec<usize> = (1..=112).collect();
        assert_eq!(odd_weighing(&pz, &vs, &rows), None);
        let mut ticks = 0u64;
        let mut clock = Clock { ticks: &mut ticks, budget: u64::MAX, stop: &stop, units: 0, last: 0 };
        let rs = balance(&pz, &vs, Some(&rows), &mut Rng(1), &mut clock).ok().unwrap().expect("signs");
        assert!(rs.iter().map(|x| x.0).eq(1..=112));
        // forced rows 1..=29 with four weighings put 19 balls on in the last
        let pz = Puzzle::new(29, 4).unwrap();
        assert_eq!(odd_weighing(&pz, &vecs(&pz), &(1..=29).collect::<Vec<_>>()), Some((3, 19)));
    }

    #[test]
    fn a_charge_past_the_limit_is_refused_whole() {
        let stop = AtomicBool::new(false);
        let mut ticks = 100u64;
        let mut clock = Clock { ticks: &mut ticks, budget: 110, stop: &stop, units: 0, last: 100 };
        assert!(clock.pay(10 * UNITS_PER_TICK).is_ok());
        assert!(matches!(clock.pay(UNITS_PER_TICK), Err(Why::Budget)));
        assert_eq!(ticks, 110);
        let raised = AtomicBool::new(true);
        let mut ticks = 0u64;
        let mut clock = Clock { ticks: &mut ticks, budget: u64::MAX, stop: &raised, units: 0, last: 0 };
        assert!(matches!(clock.pay(4096), Err(Why::Stopped)));
    }
}
