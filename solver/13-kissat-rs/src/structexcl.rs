//! Not in kissat. "Not both" clauses implied by unit propagation, for the
//! matching pass (bead SAT-playground-d96.47; option `structexcl`, on by
//! default since 2026-12-23, the owner's call; solver README, "Implied 'not
//! both' clauses for the matching pass").
//!
//! The matching pass (src/structmatch.rs) reads a row's literals as excluding
//! each other only where the file has a two-literal clause (-a v -b). Many
//! encodings write an at-most-one constraint with auxiliary variables (a
//! sequential counter, a split with one variable, commander pieces) or
//! through gates (two literals that force one option to two values). Then no
//! two-literal clause joins the constraint's literals, and the pass sees no
//! column. Unit propagation does see it: set one literal of the constraint
//! true, propagate, and the others come out false.
//!
//! This module is that probing. For every literal x of a row the matching
//! pass picked, set x true at the root and propagate over every clause of
//! the formula but the rows of three or more literals; every other row
//! literal that comes out false gives the clause (-x v -y), which unit
//! propagation proves (a `rup` step of the proof). A literal whose setting
//! runs into a conflict is false in every model ("failed").
//!
//! Why the rows of three or more literals stay out of the propagation: a row
//! says "at least one of these", and propagation through it links literals
//! of different at-most-one constraints (on the mutilated chessboards the
//! columns then split, and no shortage shows). Rows of one or two literals
//! stay in: a two-literal clause is also an implication, and the counters'
//! own clauses are among the rows the matching pass picks. Which clauses
//! are left out decides only what is found: every pair found is implied by
//! a subset of the clauses, and so by the whole formula.
//!
//! The matching pass's own check re-derives every pair it uses with another
//! propagator over every input clause (`structpair::Checker`), before the
//! proof is written; nothing here is trusted for a refutation.
//!
//! Work and memory as the pairing and matching passes count them (one
//! `Clock`, a charge before the work it pays for, every table asked of the
//! memory guard, a list that grows with what is found only through it). A
//! "no" ends every loop at once.

use crate::structpair::{grow, table_of, watches, Clock, End, Table, Watches, Why};
use crate::structure::Formula;

/// A literal as a number: 2 * variable + (1 when negative).
#[inline]
fn code(l: i32) -> u32 {
    2 * l.unsigned_abs() + (l < 0) as u32
}

// A place in the clause store has to fit in 31 bits (the pairing pass's
// propagator, whose layout this one follows, tags two-literal clauses with
// the top bit).
const BIN: u32 = 1 << 31;

/// What the probing found among the rows' literals.
pub(crate) struct Probed {
    /// (x, y): setting the row literal x true makes propagation set the row
    /// literal y false, in the order found.
    pub(crate) pairs: Table<(u32, u32)>,
    /// By literal: a row literal that is false in every model (false at the
    /// root, or its setting runs into a conflict).
    pub(crate) failed: Table<bool>,
    /// Row literals looked at, and of them the failed ones.
    pub(crate) probes: u64,
    pub(crate) failed_count: u64,
}

/// Unit propagation over the clauses kept, from the root and back: the
/// two-literal clauses as one list of implications by literal (they never
/// move, and a list in one piece is read far faster than lists of their
/// own: on formulas of a million literals the lists' heads alone missed the
/// cache), the longer clauses with two watched literals.
struct Prober<'c, 'a> {
    val: Table<i8>, // by literal: 1 true, -1 false, 0 open
    /// by literal x: its implications are `bin[bin_start[x]..bin_start[x + 1]]`,
    /// the other literals of the two-literal clauses with x: true once x is false
    bin_start: Table<u32>,
    bin: Table<u32>,
    watch: Watches,    // by literal: the longer clauses that watch it
    store: Table<u32>, // longer clauses: length, literals; the first two are the watched ones
    trail: Table<u32>,
    qhead: usize,
    clock: &'c mut Clock<'a>,
}

/// The bytes of the prober's tables whose size comes from the formula: `vars`
/// variables, `clauses` clauses and `lits` literals in them. Asked of the
/// memory guard in one question before the first table is made.
fn prober_bytes(vars: u64, clauses: u64, lits: u64) -> u64 {
    let nl = 2 * vars + 2;
    // by literal: its value, where its implications start, its watch list's
    // head, a count, a flag
    let by_literal = nl.saturating_mul(1 + 4 + 24 + 4 + 1);
    // by variable: the trail
    let by_variable = (vars + 2).saturating_mul(4);
    // the implications (two entries a two-literal clause), the clause store
    // and the units (4 bytes a literal and a clause), two watch entries a
    // clause, and the allocator's own share of every watch list that is not
    // empty
    let formula = 4u64.saturating_mul(lits + clauses).saturating_add(16 * clauses).saturating_add(32 * nl.min(2 * clauses));
    by_literal.saturating_add(by_variable).saturating_add(formula)
}

/// Whether clause i is a row of three or more literals: the propagation
/// leaves those out. (The rows share no literal, so a clause is the row of
/// its first literal or no row.)
#[inline]
fn long_row(f: &Formula, rows: &[u32], row_of: &[u32], i: usize) -> bool {
    let c = f.clause(i);
    if c.len() < 3 {
        return false;
    }
    let r = row_of[code(c[0]) as usize];
    r != 0 && rows[r as usize - 1] as usize == i
}

impl<'c, 'a> Prober<'c, 'a> {
    /// The tables, and the clauses kept put in. Returns the prober, the unit
    /// clauses in the order of the file, and whether a clause is empty.
    fn load(f: &Formula, rows: &[u32], row_of: &[u32], clock: &'c mut Clock<'a>) -> Result<(Prober<'c, 'a>, Table<u32>, bool), End> {
        clock.step("probe-tables");
        let nv = f.vars.max(0) as usize;
        let nl = 2 * nv + 2;
        let (clauses, lits) = (f.len(), f.lits.len());
        // a literal has to fit in 31 bits, and so has a place in the store
        if nv > (1 << 30) - 2 || lits + clauses >= (BIN as usize) - 1 {
            return Err(clock.end(Why::Size));
        }
        let bytes = prober_bytes(nv as u64, clauses as u64, lits as u64);
        clock.pay(bytes / 64 + 1)?;
        if crate::room::ask(bytes).is_err() {
            return Err(clock.end(Why::NoRoom));
        }
        // (the question was answered "yes"; an allocation itself may still fail)
        let val: Table<i8> = filled(nl, 0i8).ok_or_else(|| clock.end(Why::NoRoom))?;
        // (the places of the implications are counted two entries up, so
        // that filling the lists leaves `bin_start[x]` at the head of x's)
        let mut bin_start: Table<u32> = filled(nl + 2, 0u32).ok_or_else(|| clock.end(Why::NoRoom))?;
        let mut watch = watches(nl).ok_or_else(|| clock.end(Why::NoRoom))?;
        let trail: Table<u32> = made(nv + 1).ok_or_else(|| clock.end(Why::NoRoom))?;
        let mut count: Table<u32> = filled(nl, 0u32).ok_or_else(|| clock.end(Why::NoRoom))?;
        // first how many implications each literal has and how many longer
        // clauses watch it, so that every list is made once at its size
        clock.step("probe-loading");
        let (mut stored, mut stored_lits, mut n_units, mut n_bin, mut empty) = (0usize, 0usize, 0usize, 0usize, false);
        for i in 0..clauses {
            clock.pay(1)?;
            if f.taut[i] {
                continue; // a clause with x and not x says nothing
            }
            let c = f.clause(i);
            match c.len() {
                0 => empty = true,
                1 => n_units += 1,
                2 => {
                    n_bin += 1;
                    bin_start[code(c[0]) as usize + 2] += 1;
                    bin_start[code(c[1]) as usize + 2] += 1;
                }
                len => {
                    if long_row(f, rows, row_of, i) {
                        continue;
                    }
                    stored += 1;
                    stored_lits += len;
                    count[code(c[0]) as usize] += 1;
                    count[code(c[1]) as usize] += 1;
                }
            }
        }
        let mut bin: Table<u32> = filled(2 * n_bin, 0u32).ok_or_else(|| clock.end(Why::NoRoom))?;
        let mut store: Table<u32> = made(stored + stored_lits).ok_or_else(|| clock.end(Why::NoRoom))?;
        let mut units: Table<u32> = made(n_units).ok_or_else(|| clock.end(Why::NoRoom))?;
        clock.pay(2 * nl as u64)?;
        for x in 2..nl + 2 {
            bin_start[x] += bin_start[x - 1];
        }
        for x in 0..nl {
            if count[x] != 0 && watch[x].try_reserve_exact(count[x] as usize).is_err() {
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
                    if long_row(f, rows, row_of, i) {
                        continue;
                    }
                    let (a, b) = (code(c[0]), code(c[1]));
                    if len == 2 {
                        // a false makes b true, and b false a
                        bin[bin_start[a as usize + 1] as usize] = b;
                        bin_start[a as usize + 1] += 1;
                        bin[bin_start[b as usize + 1] as usize] = a;
                        bin_start[b as usize + 1] += 1;
                        continue;
                    }
                    let at = store.len() as u32;
                    store.push(len as u32);
                    for &l in c {
                        store.push(code(l));
                    }
                    watch[a as usize].push(at);
                    watch[b as usize].push(at);
                }
            }
        }
        Ok((Prober { val, bin_start, bin, watch, store, trail, qhead: 0, clock }, units, empty))
    }

    #[inline(always)]
    fn set(&mut self, x: u32) {
        self.val[x as usize] = 1;
        self.val[(x ^ 1) as usize] = -1;
        // (the trail has room for every variable: it never grows)
        debug_assert!(self.trail.len() < self.trail.capacity());
        self.trail.push(x);
    }

    /// Follow every literal on the trail that has not been followed yet.
    /// False on a conflict. Paid before it is done: a literal's implications
    /// and its whole watch list when the literal is taken off the trail, and
    /// a look inside a long clause one literal at a time.
    fn propagate(&mut self) -> Result<bool, End> {
        while self.qhead < self.trail.len() {
            let fl = self.trail[self.qhead] ^ 1; // this literal has just become false
            let (s, e) = (self.bin_start[fl as usize] as usize, self.bin_start[fl as usize + 1] as usize);
            let n = self.watch[fl as usize].len();
            self.clock.pay((e - s) as u64 + n as u64 + 1)?;
            self.qhead += 1;
            // the two-literal clauses: the other literal has to be true
            for k in s..e {
                let o = self.bin[k];
                match self.val[o as usize] {
                    1 => {}
                    0 => self.set(o),
                    _ => return Ok(false),
                }
            }
            if n == 0 {
                continue;
            }
            let mut ws = std::mem::take(&mut self.watch[fl as usize]);
            let (mut i, mut j) = (0, 0);
            let mut quiet = true;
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
                    // the step is over: the clause stays where it was watched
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
                    quiet = false;
                    break;
                }
                self.set(o);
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
            if !quiet {
                return Ok(false);
            }
        }
        Ok(true)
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
}

/// An empty table with room for `n` entries, by an allocation that may fail
/// (the caller has asked the memory guard).
fn made<T>(n: usize) -> Option<Table<T>> {
    let mut t: Table<T> = Table::new();
    t.try_reserve_exact(n).ok()?;
    Some(t)
}

/// `n` entries of `value`, made as `made` makes a table.
fn filled<T: Clone>(n: usize, value: T) -> Option<Table<T>> {
    let mut t = made(n)?;
    t.resize(n, value);
    Some(t)
}

/// Probe every literal of the rows `rows` (clauses of `f`; `row_of` by
/// literal: its row + 1, 0 for a literal of no row). None: the formula's
/// unit clauses, with the clauses kept, run into a conflict at the root (the
/// search refutes such a formula at once, and the step steps aside).
pub(crate) fn probe(f: &Formula, rows: &[u32], row_of: &[u32], clock: &mut Clock) -> Result<Option<Probed>, End> {
    let nl = row_of.len();
    let (mut p, units, empty) = Prober::load(f, rows, row_of, clock)?;
    if empty {
        return Ok(None);
    }
    p.clock.step("probe-root");
    for &u in units.iter() {
        p.clock.pay(1)?;
        match p.val[u as usize] {
            -1 => return Ok(None),
            0 => p.set(u),
            _ => {}
        }
    }
    drop(units);
    if !p.propagate()? {
        return Ok(None);
    }
    let root = p.trail.len();
    let mut failed: Table<bool> = table_of(p.clock, nl, false)?;
    let mut pairs: Table<(u32, u32)> = Table::new();
    let (mut probes, mut failed_count) = (0u64, 0u64);
    p.clock.step("probing");
    for &r in rows {
        for &l in f.clause(r as usize) {
            let x = code(l);
            probes += 1;
            p.clock.pay(1)?;
            match p.val[x as usize] {
                -1 => {
                    // false at the root
                    failed[x as usize] = true;
                    failed_count += 1;
                    continue;
                }
                // true at the root: what it sets false is false at the root
                // already, and so failed
                1 => continue,
                _ => {}
            }
            p.set(x);
            if p.propagate()? {
                // every row literal that came out false (not x: it is true)
                let n = p.trail.len() - root - 1;
                p.clock.pay(n as u64)?;
                for k in root + 1..p.trail.len() {
                    let z = p.trail[k] ^ 1;
                    if row_of[z as usize] != 0 {
                        if pairs.len() == pairs.capacity() {
                            grow(p.clock, &mut pairs, 1)?;
                        }
                        pairs.push((x, z));
                    }
                }
            } else {
                failed[x as usize] = true;
                failed_count += 1;
            }
            let n = p.trail.len() - root;
            p.clock.pay(n as u64)?;
            p.back(root);
        }
    }
    Ok(Some(Probed { pairs, failed, probes, failed_count }))
}

/// The bytes the tables of the probing ask for, for a test of the memory
/// questions.
#[cfg(test)]
pub(crate) fn bytes_for(f: &Formula) -> u64 {
    prober_bytes(f.vars.max(0) as u64, f.len() as u64, f.lits.len() as u64)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structpair::{STEP, UNITS_PER_TICK};
    use crate::structure::build_formula;
    use std::sync::atomic::AtomicBool;

    fn formula(clauses: &[Vec<i32>]) -> Formula {
        let max_var = clauses.iter().flatten().map(|l| l.abs()).max().unwrap_or(0);
        let mut lits: Vec<i32> = Vec::new();
        for c in clauses {
            lits.extend_from_slice(c);
            lits.push(0);
        }
        build_formula(&lits, max_var)
    }

    /// The rows given by clause index, and the table by literal.
    fn rows_of(f: &Formula, rows: &[usize]) -> (Vec<u32>, Vec<u32>) {
        let mut row_of = vec![0u32; 2 * (f.vars as usize + 1)];
        for (k, &i) in rows.iter().enumerate() {
            for &l in f.clause(i) {
                row_of[code(l) as usize] = k as u32 + 1;
            }
        }
        (rows.iter().map(|&i| i as u32).collect(), row_of)
    }

    /// The probing with `room` units of work at the most: what it found as
    /// (x, y) pairs in DIMACS literals, sorted, and the failed literals.
    fn probed(clauses: &[Vec<i32>], rows: &[usize], room: u64) -> Result<Option<(Vec<(i32, i32)>, Vec<i32>, u64)>, ()> {
        let f = formula(clauses);
        let (rows, row_of) = rows_of(&f, rows);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.room = room;
        clock.next = STEP.min(room.saturating_add(1));
        let lit = |x: u32| if x & 1 == 1 { -((x >> 1) as i32) } else { (x >> 1) as i32 };
        let out = match probe(&f, &rows, &row_of, &mut clock) {
            Err(End) => Err(()),
            Ok(None) => Ok(None),
            Ok(Some(p)) => {
                let mut pairs: Vec<(i32, i32)> = p.pairs.iter().map(|&(x, y)| (lit(x), lit(y))).collect();
                pairs.sort_unstable();
                let failed: Vec<i32> = (0..p.failed.len()).filter(|&x| p.failed[x]).map(|x| lit(x as u32)).collect();
                Ok(Some((pairs, failed)))
            }
        };
        clock.publish();
        let work = clock.work;
        drop(clock);
        assert!(work <= room);
        assert_eq!(ticks, work / UNITS_PER_TICK, "the solver's clock shows the work");
        out.map(|o| o.map(|(pairs, failed)| (pairs, failed, work)))
    }

    /// The toy of the structure map: three pigeons p, q, r and two holes;
    /// hole 1 written pairwise, hole 2 as a sequential counter over s1, s2.
    /// Variables: p1 1, p2 2, q1 3, q2 4, r1 5, r2 6, s1 7, s2 8.
    fn pigeons() -> Vec<Vec<i32>> {
        vec![vec![1, 2], vec![3, 4], vec![5, 6], vec![-1, -3], vec![-1, -5], vec![-3, -5], vec![-2, 7], vec![-7, 8], vec![-4, 8], vec![-4, -7], vec![-6, -8]]
    }

    #[test]
    fn the_counter_gives_its_pairs() {
        // the pigeons' rows are clauses 0 to 2, of two literals: they stay
        // in the propagation, and setting any pigeon's literal then runs
        // through the rows into a conflict (p1 makes q1 and r1 false, so q2
        // and r2 true, and the counter has no room for both): every literal
        // fails, the toy having no model, and no pair is kept
        let (pairs, failed, _) = probed(&pigeons(), &[0, 1, 2], u64::MAX).unwrap().unwrap();
        assert!(pairs.is_empty(), "{:?}", pairs);
        assert_eq!(failed, vec![1, 2, 3, 4, 5, 6]);
        // three holes for three pigeons, hole 2 a counter: a model, nothing
        // fails, and hole 2's literals exclude each other two by two
        let mut roomy = vec![vec![1, 2, 9], vec![3, 4, 10], vec![5, 6, 11]];
        roomy.extend(pigeons()[3..].iter().cloned());
        roomy.extend([vec![-9, -10], vec![-9, -11], vec![-10, -11]]);
        let (pairs, failed, _) = probed(&roomy, &[0, 1, 2], u64::MAX).unwrap().unwrap();
        assert!(failed.is_empty(), "{:?}", failed);
        // ((x, y): setting x makes the row literal y false)
        for want in [(2, 4), (2, 6), (4, 2), (4, 6), (6, 2), (6, 4), (1, 3), (9, 10)] {
            assert!(pairs.contains(&want), "{:?} not in {:?}", want, pairs);
        }
        // the rows of three literals stay out: nothing links hole 1 to hole 2
        assert!(!pairs.iter().any(|&(x, y)| x == 1 && (y == 2 || y == 4 || y == 6)), "{:?}", pairs);
    }

    #[test]
    fn a_long_row_does_not_propagate_and_a_failed_literal_is_found() {
        // (a v b v c) is the row; c implies t and not t, so c fails;
        // (-a v -b) is the file's own pair
        let clauses = vec![vec![1, 2, 3], vec![-3, 4], vec![-3, -4], vec![-1, -2]];
        let (pairs, failed, _) = probed(&clauses, &[0], u64::MAX).unwrap().unwrap();
        assert_eq!(failed, vec![3]);
        assert_eq!(pairs, vec![(1, 2), (2, 1)]);
        // with no row there is nothing to probe
        let (pairs, failed, _) = probed(&clauses, &[], u64::MAX).unwrap().unwrap();
        assert!(pairs.is_empty() && failed.is_empty(), "no rows, no probes: {:?} {:?}", pairs, failed);
    }

    #[test]
    fn units_at_the_root() {
        // a unit sets a row literal false at the root: failed, no probe
        let clauses = vec![vec![1, 2, 3], vec![-3], vec![-1, -2]];
        let (pairs, failed, _) = probed(&clauses, &[0], u64::MAX).unwrap().unwrap();
        assert_eq!(failed, vec![3]);
        assert_eq!(pairs, vec![(1, 2), (2, 1)]);
        // units that contradict each other: the step steps aside
        assert!(probed(&[vec![1, 2, 3], vec![4], vec![-4]], &[0], u64::MAX).unwrap().is_none());
        assert!(probed(&[vec![1, 2, 3], vec![4], vec![-4, 5], vec![-5, -4]], &[0], u64::MAX).unwrap().is_none());
        // an empty clause
        assert!(probed(&[vec![1, 2, 3], vec![]], &[0], u64::MAX).unwrap().is_none());
    }

    #[test]
    fn every_limit_gives_the_limit_or_the_whole_result() {
        let mut clauses = pigeons();
        clauses.extend((0..40).map(|k| vec![-(10 + k), 11 + k]));
        clauses.push((10..52).collect());
        let rows = [0usize, 1, 2, clauses.len() - 1];
        let (want, failed, full) = probed(&clauses, &rows, u64::MAX).unwrap().unwrap();
        let mut whole_from = None;
        for room in 0..=full + 3 {
            match probed(&clauses, &rows, room) {
                Err(()) => {
                    assert!(whole_from.is_none(), "cut at {} after {:?} sufficed", room, whole_from);
                    assert!(room < full);
                }
                Ok(got) => {
                    let (pairs, f2, work) = got.unwrap();
                    assert_eq!((&pairs, &f2, work), (&want, &failed, full), "at a limit of {}", room);
                    whole_from.get_or_insert(room);
                }
            }
        }
        assert_eq!(whole_from, Some(full));
    }

    #[test]
    fn large_pieces_are_paid_first() {
        // variables numbered from 1,000,001: the tables are paid before they
        // are made, and a limit below their price makes nothing
        let high: Vec<Vec<i32>> = pigeons().iter().map(|c| c.iter().map(|&l| l + l.signum() * 1_000_000).collect()).collect();
        let (_, _, full) = probed(&high, &[0, 1, 2], u64::MAX).unwrap().unwrap();
        assert!(full > 2_000_000 * 30 / 64, "the tables of two million literals are paid: {}", full);
        for room in [0, 1, 1000, full / 2, full - 1] {
            assert!(probed(&high, &[0, 1, 2], room).is_err(), "at {}", room);
        }
        assert!(bytes_for(&formula(&high)) > 2_000_000 * 30);
    }
}
