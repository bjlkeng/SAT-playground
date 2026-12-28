// Not in kissat. Cancellation of sums over cliques (SAT-playground-d96.134).
//
// If every x of an at-most-one clique G implies the same disjunction R,
// sum(G) <= sum(R). Add several such inequalities. If every literal occurs
// at least as often on the left as on the right, those with a surplus must
// all be false. Check the premises again before claiming a contradiction.
// A choice of cliques or of inequalities to discard can only lose a proof.

use crate::structpair::{self, Clock, End, Table, Why};
use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::fmt::Write as _;
use std::sync::atomic::AtomicBool;

#[derive(Default, Debug)]
struct ResultLine {
    status: &'static str,
    at: &'static str,
    pairs: usize,
    entries: usize,
    groups: usize,
    constraints: usize,
    kept: usize,
    forced: usize,
    clause: usize,
    both: bool,
    lines: u64,
    terms: u64,
    units: u64,
    work: u64,
}

#[cfg(test)]
thread_local! {
    static ASKED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static NO_AT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn may_ask(clock: &mut Clock) -> Result<(), End> {
    clock.poll()?;
    #[cfg(test)]
    {
        let n = ASKED.with(|a| {
            a.set(a.get() + 1);
            a.get()
        });
        if n == NO_AT.with(|a| a.get()) {
            return Err(clock.end(Why::NoRoom));
        }
    }
    Ok(())
}

fn table<T>(clock: &mut Clock, n: usize) -> Result<Table<T>, End> {
    may_ask(clock)?;
    structpair::table(clock, n)
}

fn table_of<T: Clone>(clock: &mut Clock, n: usize, value: T) -> Result<Table<T>, End> {
    may_ask(clock)?;
    structpair::table_of(clock, n, value)
}

fn push<T>(clock: &mut Clock, list: &mut Table<T>, value: T) -> Result<(), End> {
    if list.len() == list.capacity() {
        may_ask(clock)?;
        clock.pay(1 + std::mem::size_of_val(&list[..]) as u64 / 64)?;
        structpair::grow(clock, list, 1)?;
        clock.poll()?;
    }
    list.push(value);
    Ok(())
}

fn code(l: i32) -> usize {
    2 * l.unsigned_abs() as usize + (l < 0) as usize
}

fn clean(f: &Formula, i: usize) -> bool {
    !f.taut[i] && !f.dup[i]
}

// A hash selects a list only. Both indices below check every hit against
// the clause itself. The lists use one-based links, with zero for the end.
fn hash(l: i32) -> u64 {
    let x = (l as u64).wrapping_mul(0x9e3779b97f4a7c15);
    (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9)
}

struct Pairs {
    heads: Table<u32>,
    links: Table<(u32, u32)>, // file clause, next
}

impl Pairs {
    fn slot(&self, a: i32, b: i32) -> usize {
        hash(a).wrapping_add(hash(b)) as usize & (self.heads.len() - 1)
    }

    fn build(f: &Formula, count: usize, clock: &mut Clock) -> Result<Self, End> {
        clock.step("index");
        clock.pay(f.len() as u64 + count as u64)?;
        let mut p = Self {
            heads: table_of(clock, count.next_power_of_two(), 0)?,
            links: table(clock, count)?,
        };
        for i in 0..f.len() {
            let c = f.clause(i);
            if c.len() == 2 && clean(f, i) {
                let slot = p.slot(-c[0], -c[1]);
                p.links.push((i as u32, p.heads[slot]));
                p.heads[slot] = p.links.len() as u32;
            }
        }
        Ok(p)
    }

    fn find(&self, f: &Formula, a: i32, b: i32, clock: &mut Clock) -> Result<Option<u32>, End> {
        clock.pay(1)?;
        let mut link = self.heads[self.slot(a, b)];
        while link != 0 {
            clock.pay(1)?;
            let (i, next) = self.links[link as usize - 1];
            let c = f.clause(i as usize);
            if (c[0] == -a && c[1] == -b) || (c[0] == -b && c[1] == -a) {
                return Ok(Some(i));
            }
            link = next;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Member {
    x: i32,
    clause: u32,
}

impl Member {
    fn rest(self, f: &Formula) -> impl Iterator<Item = i32> + '_ {
        f.clause(self.clause as usize).iter().copied().filter(move |&l| l != -self.x)
    }
}

// If one literal lacks a partner it must be the omitted literal. If two
// lack partners, no omission works. Every surviving R literal has to be a
// clique member somewhere, hence must have a partner of its own.
fn eligible<'a>(c: &'a [i32], partner: &'a [bool]) -> impl Iterator<Item = i32> + 'a {
    let mut missing = c.iter().filter(|&&l| !partner[code(l)]);
    let first = missing.next().copied();
    let several = missing.next().is_some();
    c.iter()
        .copied()
        .filter(move |&l| !several && first.is_none_or(|v| v == l) && partner[code(-l)])
}

struct Row {
    start: u32,
    end: u32,
    kept: bool,
}

struct Bounds {
    rows: Table<Row>,
    members: Table<Member>,
}

impl Bounds {
    fn clique(&self, k: usize) -> &[Member] {
        let r = &self.rows[k];
        &self.members[r.start as usize..r.end as usize]
    }

    // Take a greedy clique, then try again on the members left over.
    fn group(&mut self, f: &Formula, pairs: &Pairs, group: &mut Vec<Member>, clock: &mut Clock, res: &mut ResultLine) -> Result<(), End> {
        let n = group.len();
        if n < 2 {
            return Ok(());
        }
        clock.pay(n as u64 * (2 + (usize::BITS - n.leading_zeros()) as u64))?;
        group.sort_unstable();
        group.dedup_by_key(|m| m.x);
        if group.len() >= 2 {
            res.groups += 1;
        }
        while group.len() >= 2 {
            let start = self.members.len();
            let mut left = 0;
            'member: for i in 0..group.len() {
                clock.pay(1)?;
                let m = group[i];
                for other in &self.members[start..] {
                    if pairs.find(f, m.x, other.x, clock)?.is_none() {
                        group[left] = m;
                        left += 1;
                        continue 'member;
                    }
                }
                push(clock, &mut self.members, m)?;
            }
            group.truncate(left);
            let end = self.members.len();
            if end == start + 1 {
                self.members.pop();
            } else {
                push(
                    clock,
                    &mut self.rows,
                    Row {
                        start: start as u32,
                        end: end as u32,
                        kept: true,
                    },
                )?;
                res.constraints += 1;
            }
        }
        Ok(())
    }
}

fn read(f: &Formula, nl: usize, clock: &mut Clock, res: &mut ResultLine) -> Result<Option<(Bounds, Pairs)>, End> {
    clock.step("partners");
    let n = f.len();
    if n >= u32::MAX as usize || nl >= u32::MAX as usize || f.lits.len() >= u32::MAX as usize {
        return Err(clock.end(Why::Size));
    }
    clock.pay(n as u64)?;
    let mut partner = Table::new();
    for i in 0..n {
        let c = f.clause(i);
        if c.len() == 2 && clean(f, i) {
            if partner.is_empty() {
                partner = table_of(clock, nl, false)?;
            }
            partner[code(-c[0])] = true;
            partner[code(-c[1])] = true;
            res.pairs += 1;
        }
    }
    if res.pairs == 0 {
        return Ok(None);
    }
    clock.step("count");
    let scan = n as u64 + 2 * f.lits.len() as u64;
    clock.pay(scan)?;
    for i in 0..n {
        let c = f.clause(i);
        if c.len() >= 2 && clean(f, i) {
            res.entries += eligible(c, &partner).count();
        }
    }
    if res.entries < 2 {
        return Ok(None);
    }

    clock.step("entries");
    clock.pay(scan + f.lits.len() as u64 + res.entries as u64)?;
    let mut heads = table_of(clock, res.entries.next_power_of_two(), 0u32)?;
    let mut entries = table(clock, res.entries)?;
    for i in 0..n {
        let c = f.clause(i);
        if c.len() < 2 || !clean(f, i) {
            continue;
        }
        let mut candidates = eligible(c, &partner).peekable();
        if candidates.peek().is_none() {
            continue;
        }
        let total = c.iter().fold(0u64, |h, &l| h.wrapping_add(hash(l)));
        for l in candidates {
            let slot = total.wrapping_sub(hash(l)) as usize & (heads.len() - 1);
            entries.push((Member { x: -l, clause: i as u32 }, heads[slot]));
            heads[slot] = entries.len() as u32;
        }
    }
    debug_assert_eq!(entries.len(), res.entries);
    let pairs = Pairs::build(f, res.pairs, clock)?;
    clock.step("cliques");
    let mut bounds = Bounds {
        rows: Table::new(),
        members: Table::new(),
    };
    let mut group = Table::new();
    // Reuse the partner marks for a test of set equality. Clauses here
    // contain no repeated literal, so equal size and inclusion suffice.
    clock.pay(nl as u64 + heads.len() as u64)?;
    let mut mark = partner;
    mark.fill(false);
    for &head in heads.iter() {
        let mut link = head;
        while link != 0 {
            clock.pay(1)?;
            let (first, next) = entries[link as usize - 1];
            if next == 0 {
                break;
            }
            let len = f.clause(first.clause as usize).len();
            clock.pay(2 * len as u64)?;
            for l in first.rest(f) {
                mark[code(l)] = true;
            }
            group.clear();
            push(clock, &mut group, first)?;
            // Rebuild the bucket from the entries with another R.
            link = 0;
            let mut p = next;
            while p != 0 {
                clock.pay(1)?;
                let (m, after) = entries[p as usize - 1];
                if f.clause(m.clause as usize).len() == len && {
                    clock.pay(len as u64)?;
                    m.rest(f).all(|l| mark[code(l)])
                } {
                    push(clock, &mut group, m)?;
                } else {
                    entries[p as usize - 1].1 = link;
                    link = p;
                }
                p = after;
            }
            for l in first.rest(f) {
                mark[code(l)] = false;
            }
            bounds.group(f, &pairs, &mut group, clock, res)?;
        }
    }
    Ok((!bounds.rows.is_empty()).then_some((bounds, pairs)))
}

// The balance of l is its multiplicity in G minus its multiplicity in R.
// When this is negative, discard every bound that uses l on the right.
// This is a sufficient test. Some smaller choice could have worked too.
fn cancel(f: &Formula, b: &mut Bounds, nl: usize, clock: &mut Clock) -> Result<Table<i64>, End> {
    clock.step("counts");
    let mut balance = table_of(clock, nl, 0i64)?;
    let mut heads = table_of(clock, nl, 0u32)?;
    let mut links = Table::new();
    for k in 0..b.rows.len() {
        let g = b.clique(k);
        clock.pay(g.len() as u64 + f.clause(g[0].clause as usize).len() as u64)?;
        for m in g {
            balance[code(m.x)] += 1;
        }
        for l in g[0].rest(f) {
            let x = code(l);
            if links.len() >= u32::MAX as usize {
                return Err(clock.end(Why::Size));
            }
            push(clock, &mut links, (k as u32, heads[x]))?;
            heads[x] = links.len() as u32;
            balance[x] -= 1;
        }
    }
    clock.step("cancel");
    let mut pending = Table::new();
    clock.pay(nl as u64)?;
    for (x, &c) in balance.iter().enumerate() {
        if c < 0 {
            push(clock, &mut pending, x as u32)?;
        }
    }
    while let Some(x) = pending.pop() {
        clock.pay(1)?;
        let x = x as usize;
        if balance[x] >= 0 {
            continue;
        }
        let mut link = heads[x];
        while link != 0 {
            clock.pay(1)?;
            let (k, next) = links[link as usize - 1];
            link = next;
            let k = k as usize;
            if !b.rows[k].kept {
                continue;
            }
            b.rows[k].kept = false;
            let g = b.clique(k);
            clock.pay(g.len() as u64 + f.clause(g[0].clause as usize).len() as u64)?;
            for m in g {
                let y = code(m.x);
                balance[y] -= 1;
                if balance[y] == -1 {
                    push(clock, &mut pending, y as u32)?;
                }
            }
            for l in g[0].rest(f) {
                balance[code(l)] += 1;
            }
        }
    }
    Ok(balance)
}

#[derive(Clone, Copy)]
enum Conflict {
    Both(usize),   // variable
    Clause(usize), // zero-based index
}

fn conflict(f: &Formula, c: &[i64], clock: &mut Clock, res: &mut ResultLine) -> Result<Option<Conflict>, End> {
    clock.step("conflict");
    clock.pay(c.len() as u64)?;
    let mut both = None;
    for (v, pair) in c.chunks_exact(2).enumerate() {
        if pair[0] < 0 || pair[1] < 0 {
            return Err(clock.end(Why::Check));
        }
        res.forced += (pair[0] > 0) as usize + (pair[1] > 0) as usize;
        if pair[0] > 0 && pair[1] > 0 {
            both.get_or_insert(v);
        }
    }
    if let Some(v) = both {
        res.both = true;
        return Ok(Some(Conflict::Both(v)));
    }
    if res.forced != 0 {
        for i in 0..f.len() {
            let cl = f.clause(i);
            clock.pay(1 + cl.len() as u64)?;
            if clean(f, i) && !cl.is_empty() && cl.iter().all(|&l| c[code(l)] > 0) {
                res.clause = cl.len();
                return Ok(Some(Conflict::Clause(i)));
            }
        }
    }
    Ok(None)
}

// The proof uses only the checked clause numbers. Each clique contributes
// its pairs in triangular order, then its implications, all one-based.
struct Witness {
    sizes: Table<usize>,
    premises: Table<u32>,
    conflict: Conflict,
}

fn implication(f: &Formula, m: Member, sorted: &mut Table<i32>, clock: &mut Clock) -> Result<(), End> {
    let i = m.clause as usize;
    if i >= f.len() || !clean(f, i) {
        return Err(clock.end(Why::Check));
    }
    let c = f.clause(i);
    let n = c.len();
    clock.pay(1 + n as u64 * (2 + (usize::BITS - n.leading_zeros()) as u64))?;
    if n < 2 || !c.contains(&-m.x) {
        return Err(clock.end(Why::Check));
    }
    sorted.clear();
    for &l in c {
        if l != -m.x {
            push(clock, sorted, l)?;
        }
    }
    sorted.sort_unstable();
    Ok(())
}

// Reconstruct each R from the file, independently of the hash and marks.
// The pair index only suggests a clause number. Check the clause at that
// number, even if the index claims to have found the right pair.
fn check(f: &Formula, b: &Bounds, pairs: &Pairs, conflict: Conflict, nl: usize, clock: &mut Clock) -> Result<Witness, End> {
    clock.step("check");
    let mut c = table_of(clock, nl, 0i64)?;
    let mut wit = Witness {
        sizes: Table::new(),
        premises: Table::new(),
        conflict,
    };
    let mut rest = Table::new();
    let mut other = Table::new();
    clock.pay(b.rows.len() as u64)?;
    for (k, row) in b.rows.iter().enumerate() {
        if !row.kept {
            continue;
        }
        let g = b.clique(k);
        if g.len() < 2 {
            return Err(clock.end(Why::Check));
        }
        push(clock, &mut wit.sizes, g.len())?;
        for (j, &m) in g.iter().enumerate() {
            if j == 0 {
                implication(f, m, &mut rest, clock)?;
                for &l in rest.iter() {
                    c[code(l)] -= 1;
                }
            } else {
                implication(f, m, &mut other, clock)?;
                if *rest != *other {
                    return Err(clock.end(Why::Check));
                }
            }
            c[code(m.x)] += 1;
            for a in &g[..j] {
                let Some(i) = pairs.find(f, a.x, m.x, clock)? else {
                    return Err(clock.end(Why::Check));
                };
                clock.pay(3)?;
                let cl = f.clause(i as usize);
                if !clean(f, i as usize) || cl.len() != 2 || a.x == m.x || !cl.contains(&-a.x) || !cl.contains(&-m.x) {
                    return Err(clock.end(Why::Check));
                }
                push(clock, &mut wit.premises, i + 1)?;
            }
        }
        clock.pay(g.len() as u64)?;
        for m in g {
            push(clock, &mut wit.premises, m.clause + 1)?;
        }
    }
    clock.pay(nl as u64)?;
    if c.iter().any(|&d| d < 0) {
        return Err(clock.end(Why::Check));
    }
    let confirmed = match conflict {
        Conflict::Both(v) => v > 0 && v <= f.vars as usize && c[2 * v] > 0 && c[2 * v + 1] > 0,
        Conflict::Clause(i) => {
            let cl = f.clause(i);
            clock.pay(1 + cl.len() as u64)?;
            clean(f, i) && !cl.is_empty() && cl.iter().all(|&l| c[code(l)] > 0)
        }
    };
    if !confirmed {
        return Err(clock.end(Why::Check));
    }
    Ok(wit)
}

const BATCH: usize = 1024;
const WRITE: u64 = 12; // units per proof term, as for tight sets

struct Plan {
    lines: u64,
    terms: u64,
    bytes: usize,
}

fn plan(wit: &Witness, clock: &mut Clock) -> Result<Plan, End> {
    let mut lines = 0u64;
    let mut terms = 0u64;
    let mut longest = 0;
    clock.pay(wit.sizes.len() as u64)?;
    for &m in wit.sizes.iter() {
        // Extend the at-most-one constraint for t = 2..m-1, then
        // derive the bound at t = m. Each line has 2t + 6 terms.
        let m = m as u64;
        lines += m - 1;
        terms = terms.saturating_add((m - 1).saturating_mul(m + 8));
        longest = longest.max(m as usize + 4);
    }
    let mut n = wit.sizes.len();
    while n > 1 {
        // A single remaining id passes to the next level unchanged.
        let single = (n % BATCH == 1) as usize;
        longest = longest.max(n.min(BATCH));
        terms += 2 * (n - single) as u64;
        n = n.div_ceil(BATCH);
        lines += (n - single) as u64;
    }
    // A hinted RUP for the empty clause. Delete each previous line.
    terms += if matches!(wit.conflict, Conflict::Both(_)) { 4 } else { 5 };
    let deletions = lines.div_ceil(BATCH as u64);
    terms += lines;
    lines += 1 + deletions;
    clock.pay(WRITE.saturating_mul(terms + 3 * deletions).saturating_add(lines))?;
    // At most 20 digits per id and three bytes for a space and operator.
    Ok(Plan {
        lines,
        terms,
        bytes: 24 * longest,
    })
}

fn write_proof(w: &mut Writer, wit: &Witness, line: &mut String, ids: &mut Table<u64>) -> std::io::Result<u64> {
    let first = w.next_id();
    let mut premises = wit.premises.iter();
    for &m in wit.sizes.iter() {
        let mut amo = *premises.next().unwrap() as u64;
        for t in 2..=m {
            // For t < m use the t new pairs. For t = m use the m
            // implications instead. Both right sides round up to t.
            line.clear();
            write!(line, "{} {} *", amo, t - 1).unwrap();
            for _ in 0..t {
                write!(line, " {} +", premises.next().unwrap()).unwrap();
            }
            write!(line, " {} d", t).unwrap();
            amo = w.pol(line)?;
        }
        ids.push(amo);
    }
    debug_assert!(premises.next().is_none());
    while ids.len() > 1 {
        let n = ids.len().div_ceil(BATCH);
        for k in 0..n {
            let start = k * BATCH;
            let end = (start + BATCH).min(ids.len());
            let mut sum = ids[start];
            if end > start + 1 {
                line.clear();
                write!(line, "{sum}").unwrap();
                for &id in &ids[start + 1..end] {
                    write!(line, " {id} +").unwrap();
                }
                sum = w.pol(line)?;
            }
            ids[k] = sum;
        }
        ids.truncate(n);
    }
    let empty = match wit.conflict {
        Conflict::Clause(i) => w.rup_hinted(&[], &[ids[0], i as u64 + 1])?,
        Conflict::Both(_) => w.rup_hinted(&[], &[ids[0]])?,
    };
    let mut batch = [0u64; BATCH];
    let mut id = first;
    while id < empty {
        let count = (empty - id).min(BATCH as u64) as usize;
        for dst in &mut batch[..count] {
            *dst = id;
            id += 1;
        }
        w.delete(&batch[..count])?;
    }
    w.flush()?;
    Ok(empty)
}

fn prove(derived: &mut Derived, wit: &Witness, clock: &mut Clock, res: &mut ResultLine) -> Result<(), End> {
    clock.step("proof");
    let plan = plan(wit, clock)?;
    let mut ids = table(clock, wit.sizes.len())?;
    let mut line = String::new();
    // Reserve the hand-over and both writer buffers before the first
    // line. Writer::delete formats at most BATCH numbers at a time.
    may_ask(clock)?;
    structpair::grow(clock, &mut derived.clauses, 1)?;
    may_ask(clock)?;
    if derived.proof.as_mut().is_some_and(|w| !w.reserve_kept(1)) {
        return Err(clock.end(Why::NoRoom));
    }
    may_ask(clock)?;
    let bytes = plan.bytes as u64 + (64 * BATCH) as u64;
    clock.pay(1 + bytes / 64)?;
    if crate::room::ask(bytes).is_err() || line.try_reserve_exact(plan.bytes).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    clock.poll()?;
    let mut id = 0;
    if let Some(w) = derived.proof.as_mut() {
        if w.failed {
            return Err(clock.end(Why::Proof));
        }
        let before = (w.steps, w.written);
        id = write_proof(w, wit, &mut line, &mut ids).map_err(|_| {
            w.failed = true;
            clock.end(Why::Proof)
        })?;
        debug_assert_eq!((w.steps - before.0, w.written - before.1), (plan.lines, plan.terms));
    }
    derived.add(&[], id);
    res.status = "refuted";
    res.lines = plan.lines;
    res.terms = plan.terms;
    Ok(())
}

fn steps(f: &Formula, derived: &mut Derived, clock: &mut Clock, res: &mut ResultLine) -> Result<(), End> {
    let nl = 2 * (f.vars.max(0) as usize + 1);
    let Some((mut bounds, pairs)) = read(f, nl, clock, res)? else { return Ok(()) };
    let c = cancel(f, &mut bounds, nl, clock)?;
    clock.pay(bounds.rows.len() as u64)?;
    res.kept = bounds.rows.iter().filter(|r| r.kept).count();
    if res.kept == 0 {
        return Ok(());
    }
    let Some(reason) = conflict(f, &c, clock, res)? else { return Ok(()) };
    drop(c);
    let wit = check(f, &bounds, &pairs, reason, nl, clock)?;
    drop(bounds);
    drop(pairs);
    prove(derived, &wit, clock, res)
}

fn work(f: &Formula, derived: &mut Derived, clock: &mut Clock) -> ResultLine {
    let mut res = ResultLine {
        status: "none",
        ..ResultLine::default()
    };
    if steps(f, derived, clock, &mut res).is_err() {
        res.status = match clock.over {
            Some(Why::Stopped) => "stopped",
            Some(Why::NoRoom) => "no-room",
            Some(Why::Check) => "check-failed",
            Some(Why::Proof) => "proof-failed",
            _ => "limit",
        };
    }
    clock.publish();
    res.at = if clock.over == Some(Why::Size) { "size" } else { clock.step };
    res.work = clock.ticks_done();
    res.units = clock.work;
    res
}

pub fn run(f: &Formula, derived: &mut Derived, budget: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) {
    let mut clock = Clock::new(ticks, stop, short, budget);
    let r = work(f, derived, &mut clock);
    if r.status == "refuted" {
        derived.notes.push(format!("cancellation: {} bounds force a contradiction", r.kept));
    }
    println!(
        "c structcancel status={} where={} vars={} clauses={} pairs={} entries={} groups={} constraints={} kept={} forced={} row={} both={} lines={} terms={} units={} work={}",
        r.status, r.at, f.vars, f.len(), r.pairs, r.entries, r.groups, r.constraints, r.kept, r.forced, r.clause, r.both as u8, r.lines, r.terms, r.units, r.work
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structure::build_formula;

    const TOY: &[i32] = &[1, 2, 0, -1, -4, 0, -1, 3, 0, -4, 3, 0, -2, -3, 0, -2, 4, 0, -3, 4, 0];

    fn pass(f: &Formula, units: u64, deny: usize, trip: u64) -> (ResultLine, usize, u64) {
        let mut d = Derived {
            clauses: vec![vec![1, 2]],
            proof: None,
            refuted: false,
            notes: vec![],
            last_var: f.vars,
        };
        let stop = AtomicBool::new(false);
        let mut ticks = 97;
        let mut clock = Clock::new(&mut ticks, &stop, &|| false, u64::MAX);
        clock.room = units;
        clock.next = clock.next.min(units.saturating_add(1));
        clock.trip_at = trip;
        ASKED.with(|a| a.set(0));
        NO_AT.with(|a| a.set(deny));
        let res = work(f, &mut d, &mut clock);
        NO_AT.with(|a| a.set(0));
        let polls = clock.polls;
        assert!(res.units <= units);
        assert_eq!(res.work + 97, ticks);
        assert_eq!(d.refuted, res.status == "refuted");
        assert_eq!(d.clauses[0], [1, 2]);
        assert_eq!(d.clauses.len(), 1 + d.refuted as usize);
        if d.refuted {
            assert!(d.clauses[1].is_empty());
        }
        (res, ASKED.with(|a| a.get()), polls)
    }

    #[test]
    fn no_entry_tables_without_two_candidates() {
        // No pairs at all, then one pair and no eligible omission,
        // then two pairs and just one eligible omission.
        for (lits, entries, tables) in [
            (&[1, 2, 3, 0][..], 0, 0),
            (&[-1, -2, 0][..], 0, 1),
            (&[-1, -2, 0, -1, -3, 0, -1, 2, 3, 0][..], 1, 1),
        ] {
            let f = build_formula(lits, 3);
            let (r, asked, _) = pass(&f, u64::MAX, 0, 0);
            assert_eq!(r.status, "none");
            assert_eq!(r.entries, entries);
            assert_eq!(asked, tables);
        }
    }

    #[test]
    fn each_memory_refusal_and_stop_ends_the_pass_at_once() {
        let php: Vec<i32> = include_str!("../tests/fixtures/php14e14.cnf")
            .lines()
            .skip(1)
            .flat_map(|l| l.split_whitespace())
            .map(|s| s.parse().unwrap())
            .collect();
        for f in [build_formula(TOY, 4), build_formula(&php, 210)] {
            let (full, asked, polls) = pass(&f, u64::MAX, 0, 0);
            assert_eq!(full.status, "refuted");
            assert!(asked > 10 && polls >= asked as u64);
            for k in 1..=asked {
                let (r, questions, _) = pass(&f, u64::MAX, k, 0);
                assert_eq!(questions, k);
                assert_eq!(r.status, "no-room", "{k} {r:?}");
                assert_eq!(r.lines, 0);
            }
            for k in 1..=polls {
                let (r, _, seen) = pass(&f, u64::MAX, 0, k);
                assert_eq!(seen, k);
                assert_eq!(r.status, "stopped", "{k} {r:?}");
            }
            eprintln!("{} clauses, {asked} memory requests, {polls} stop polls", f.len());
        }
    }

    #[test]
    fn cuts_at_each_work_unit_and_on_large_tables() {
        let mut repeated = TOY.to_vec();
        for _ in 0..10_000 {
            repeated.extend([-4, 3, 0]);
        }
        let mut wide = TOY.to_vec();
        wide.extend(5..=100_000);
        wide.push(0);
        for f in [
            build_formula(TOY, 4),
            build_formula(&repeated, 4),
            build_formula(&wide, 100_000),
            build_formula(TOY, 250_000),
        ] {
            let (full, _, _) = pass(&f, u64::MAX, 0, 0);
            assert_eq!(full.status, "refuted");
            let step = if f.vars == 4 && f.len() == 7 { 1 } else { full.units / 40 };
            for limit in (0..full.units).step_by(step as usize).chain([full.units - 1]) {
                let (r, _, _) = pass(&f, limit, 0, 0);
                assert_eq!(r.status, "limit", "{limit} {r:?}");
            }
            assert_eq!(pass(&f, full.units, 0, 0).0.status, "refuted");
        }
    }

    #[test]
    fn rejects_a_wrong_implication_pair_or_contradiction() {
        let f = build_formula(TOY, 4);
        for tamper in 0..=4 {
            let mut ticks = 0;
            let stop = AtomicBool::new(false);
            let mut clock = Clock::new(&mut ticks, &stop, &|| false, u64::MAX);
            let p = Pairs::build(&f, 7, &mut clock).unwrap();
            let mut b = Bounds {
                rows: table(&mut clock, 2).unwrap(),
                members: table(&mut clock, 4).unwrap(),
            };
            b.rows.push(Row { start: 0, end: 2, kept: true });
            b.rows.push(Row { start: 2, end: 4, kept: true });
            for (x, clause) in [(1, 2), (4, 3), (2, 5), (3, 6)] {
                b.members.push(Member { x, clause });
            }
            let mut reason = Conflict::Clause(0);
            match tamper {
                1 => b.members[0].clause = 1,     // different R
                2 => b.members[0] = b.members[1], // no pair for two copies
                3 => b.rows[1].kept = false,      // negative balance
                4 => reason = Conflict::Both(1),
                _ => {}
            }
            let ok = check(&f, &b, &p, reason, 10, &mut clock).is_ok();
            assert_eq!(ok, tamper == 0);
            assert_eq!(clock.over, (!ok).then_some(Why::Check));
        }
    }
}
