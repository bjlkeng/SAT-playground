// Private experiment. See tools/short_resolution.py for the instrumentation.
use crate::internal::{fixed, Solver};
use crate::room;
use crate::watch::{watch_is_binary, watch_lit};
use std::cmp::Reverse;

type Triple = [u32; 3];
const MAX_WORK: u64 = 50_000_000;
const MAX_VARS: usize = 400_000;
const MAX_ADD: usize = 4096;
const WINDOW: u64 = 1024;

#[derive(Default)]
pub struct Trial {
    pub(crate) enabled: bool,
    recent: bool,
    history: crate::clause_ranking::History,
    sampling: u64,
    sample_us: u64,
    copies: usize,
    unavailable: Option<&'static str>,
    block: bool,
    add: bool,
    at: u64,
    cap: usize,
    started: bool,
    tracking: bool,
    decision: u64,
    conflicts: u64,
    ticks: u64,
    propagated: u64,
    // Only live until the next simplification. Three literals take two wards.
    pub first: u64,
    pub end: u64,
    pub visits: u64,
    pub reads: u64,
    pub moves: u64,
    pub units: u64,
    pub clashes: u64,
    used: Vec<bool>,
}

pub fn start(s: &mut Solver) {
    let Ok(mode) = std::env::var("SHORT_MODE") else {
        return;
    };
    assert!(matches!(
        mode.as_str(),
        "plain" | "block" | "global" | "scan-block" | "scan-global" | "pairs" | "scan-pairs"
    ));
    s.short.enabled = true;
    s.short.recent = mode.ends_with("pairs");
    s.short.block = s.short.recent || mode.ends_with("block");
    s.short.add = matches!(mode.as_str(), "block" | "global" | "pairs");
    s.short.at = std::env::var("SHORT_AT").map_or(1000, |n| n.parse().unwrap());
    s.short.cap = std::env::var("SHORT_CAP").map_or(512, |n| n.parse().unwrap());
    assert!((1..=MAX_ADD).contains(&s.short.cap));
    if mode == "plain" {
        s.short.cap = 0;
    }
}

#[derive(Default)]
struct Cost {
    work: u64,
    left: u64,
    blocks: usize,
    parents: usize,
    pairs: u64,
    distinct: usize,
    existing: usize,
    skipped: usize,
    samples: usize,
    scored: usize,
}

type Checked<T> = Result<T, &'static str>;

impl Cost {
    fn charge(&mut self, s: &Solver, delta: u64) -> Checked<()> {
        if delta > self.left {
            return Err("budget");
        }
        self.work += delta;
        self.left -= delta;
        if room::stopping(s) {
            return Err("memory");
        }
        if s.termination
            .flagged
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            return Err("stop");
        }
        Ok(())
    }

    // Charge before each bounded sort. No dependence on elapsed time.
    fn sort<T: Ord>(&mut self, s: &Solver, v: &mut [T]) -> Checked<()> {
        let n = v.len() as u64;
        self.charge(s, n * (n + 1).ilog2() as u64 / 4)?;
        v.sort_unstable();
        self.charge(s, 0)
    }
}

fn push<T>(v: &mut Vec<T>, item: T) -> Checked<()> {
    if !room::try_make_room(v, 1) {
        return Err("memory");
    }
    v.push(item);
    Ok(())
}

// As in module_census.blocks, at most eight private and eight boundary
// variables. A variable with 16 neighbors cannot belong to such a block.
#[derive(Default, Clone, Copy)]
struct Neighbors {
    vars: [u32; 15],
    n: usize,
}

impl Neighbors {
    fn insert(&mut self, x: u32) {
        if self.n < 16 && !self.vars[..self.n].contains(&x) {
            if self.n < 15 {
                self.vars[self.n] = x;
            }
            self.n += 1;
        }
    }
    fn slice(&self) -> &[u32] {
        &self.vars[..self.n]
    }
}

// Process one live clause. Never simplify by a non-root assignment.
fn read_clause(
    s: &Solver,
    c: &[u32],
    near: &mut [Neighbors],
    original: &mut Vec<Triple>,
) -> Checked<()> {
    let mut rest = [0; 16];
    let mut n = 0;
    for &l in c {
        match fixed(s, l) {
            1 => return Ok(()),
            0 => {
                if n < 16 {
                    rest[n] = l;
                }
                n += 1;
            }
            _ => (),
        }
    }
    if n == 3 {
        let mut t = [rest[0], rest[1], rest[2]];
        t.sort_unstable();
        push(original, t)?;
    }
    if !near.is_empty() {
        if n > 16 {
            for &l in c {
                if fixed(s, l) == 0 {
                    near[(l >> 1) as usize].n = 16;
                }
            }
        } else {
            for &x in &rest[..n] {
                let nx = &mut near[(x >> 1) as usize];
                for &y in &rest[..n] {
                    if x >> 1 != y >> 1 {
                        nx.insert(y >> 1);
                    }
                }
            }
        }
    }
    Ok(())
}

fn modules(s: &Solver, near: &[Neighbors], cost: &mut Cost) -> Checked<Vec<bool>> {
    let mut protected = vec![false; near.len()];
    let mut private = vec![false; near.len()];
    // Degree, then variable number, exactly as in the offline study.
    for degree in 1..=8 {
        cost.charge(s, near.len() as u64)?;
        for (v, nb) in near.iter().enumerate() {
            if nb.n != degree || protected[v] {
                continue;
            }
            let mut inside = Neighbors::default();
            inside.insert(v as u32);
            let mut edge = *nb;
            while inside.n < 8 {
                let mut best = None;
                for &u in edge.slice() {
                    let neighbors = &near[u as usize];
                    if protected[u as usize] || neighbors.n > 15 {
                        continue;
                    }
                    cost.charge(s, (neighbors.n + edge.n) as u64)?;
                    let mut ext = Neighbors::default();
                    for &x in edge.slice().iter().chain(neighbors.slice()) {
                        if x != u && !inside.slice().contains(&x) {
                            ext.insert(x);
                            if ext.n > 8 {
                                break;
                            }
                        }
                    }
                    let key = (ext.n, u);
                    if ext.n <= 8 && best.as_ref().is_none_or(|&(old, _)| key < old) {
                        best = Some((key, ext));
                    }
                }
                let Some(((_, u), ext)) = best else { break };
                inside.insert(u);
                edge = ext;
            }
            if inside.n > 1 {
                for &x in inside.slice() {
                    private[x as usize] = true;
                }
                for &x in inside.slice().iter().chain(edge.slice()) {
                    protected[x as usize] = true;
                }
                cost.blocks += 1;
            }
        }
    }
    Ok(private)
}

// Each key has a common signed literal and a pivot variable. Opposite
// pivot signs form two adjacent runs. No quadratic scan of high-degree pivots.
fn generate(s: &Solver, cost: &mut Cost) -> Checked<Vec<Triple>> {
    let n = s.vars as usize;
    let mut near = vec![Neighbors::default(); if s.short.block { n } else { 0 }];
    let mut original = Vec::new();
    if s.short.block {
        for l in 0..s.lits() {
            let w = s.watches[l as usize];
            cost.charge(s, 1 + (w.end - w.begin) as u64)?;
            let mut p = w.begin;
            while p < w.end {
                let word = s.vectors.stack[p];
                if watch_is_binary(word) {
                    let other = watch_lit(word);
                    if l < other {
                        read_clause(s, &[l, other], &mut near, &mut original)?;
                    }
                    p += 1;
                } else {
                    p += 2;
                }
            }
        }
    }
    let mut r = 0;
    while (r as u64) < s.arena.size_wards() {
        let c = s.arena.clause(r);
        let len = c.size() as u64;
        cost.charge(
            s,
            1 + len + if s.short.block { len * len.min(16) } else { 0 },
        )?;
        if !c.garbage() {
            read_clause(s, c.lits(), &mut near, &mut original)?;
        }
        r = s.arena.next_clause_ref(r);
    }
    let private = modules(s, &near, cost)?;
    cost.sort(s, &mut original)?;
    original.dedup();
    cost.parents = original.len();
    let mut keys = Vec::new();
    for &c in &original {
        cost.charge(s, 3)?;
        for i in 0..3 {
            let (p, a, b) = (c[i], c[(i + 1) % 3], c[(i + 2) % 3]);
            // Every other variable of a clause touching a private variable
            // belongs to the same block or its boundary.
            if s.short.block
                && (!private[(p >> 1) as usize]
                    || private[(a >> 1) as usize]
                    || private[(b >> 1) as usize])
            {
                continue;
            }
            cost.charge(s, 2)?;
            push(&mut keys, [a, p, b])?;
            push(&mut keys, [b, p, a])?;
        }
    }
    cost.sort(s, &mut keys)?;
    let mut candidates = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        let [common, pivot, _] = keys[i];
        let mut j = i + 1;
        while j < keys.len() && keys[j][0] == common && keys[j][1] == pivot {
            j += 1;
        }
        let mut k = j;
        if pivot & 1 == 0 {
            while k < keys.len() && keys[k][0] == common && keys[k][1] == pivot + 1 {
                k += 1;
            }
        }
        cost.charge(s, (k - i) as u64)?;
        for &[_, _, a] in &keys[i..j] {
            for &[_, _, b] in &keys[j..k] {
                cost.charge(s, 7)?;
                cost.pairs += 1;
                // Restrict both methods to three distinct variables.
                if a >> 1 == b >> 1 {
                    continue;
                }
                let mut c = [common, a, b];
                c.sort_unstable();
                push(&mut candidates, c)?;
            }
        }
        i = k;
    }
    drop(keys);
    cost.sort(s, &mut candidates)?;
    candidates.dedup();
    cost.distinct = candidates.len();
    let mut selected = Vec::new();
    let mut scored = 0;
    let mut index = 0;
    for c in candidates {
        cost.charge(s, 4)?;
        while index < original.len() && original[index] < c {
            index += 1;
        }
        if original.get(index) == Some(&c) {
            cost.existing += 1;
            continue;
        }
        // Attach two watches to open literals. No trail reset or missed
        // propagation at insertion, even above decision level zero.
        let open = c.iter().filter(|&&l| s.values[l as usize] == 0).count();
        if open < 2 {
            cost.skipped += 1;
            continue;
        }
        // A zero score leaves the original queue order, including ties.
        let score = if s.short.recent {
            cost.charge(s, 3 * cost.samples as u64)?;
            s.short.history.score(c)
        } else {
            0
        };
        scored += usize::from(score != 0);
        let mut stamps = c.map(|l| s.links[(l >> 1) as usize].stamp);
        stamps.sort_unstable();
        let state = c.iter().map(|&l| s.values[l as usize]).sum::<i8>();
        // Prefer a false literal, then two variables near the front of
        // the decision queue. The last tie is by clause.
        push(
            &mut selected,
            (
                (
                    Reverse(score),
                    state,
                    Reverse((stamps[1], stamps[2], stamps[0])),
                ),
                c,
            ),
        )?;
    }
    cost.sort(s, &mut selected)?;
    cost.scored = scored;
    Ok(selected
        .into_iter()
        .take(s.short.cap)
        .map(|(_, c)| c)
        .collect())
}

fn insert(s: &mut Solver, cost: &mut Cost, chosen: &mut [Triple]) -> Checked<()> {
    if chosen.is_empty() || !s.short.add {
        return Ok(());
    }
    let wards = 2 * chosen.len() as u64;
    if !crate::arena::try_room(s, wards) || room::stopping(s) {
        return Err("memory");
    }
    s.short.first = s.arena.size_wards();
    s.short.end = s.short.first;
    s.short.used = vec![false; chosen.len()];
    for c in chosen {
        cost.charge(s, 20)?;
        c.sort_unstable_by_key(|&l| (s.values[l as usize] != 0, l));
        // Leave room for each pair of new watches even if both lists
        // have to move and the watch store doubles.
        let moves = c[..2]
            .iter()
            .map(|&l| 4 * s.watches[l as usize].size() + 8)
            .sum::<usize>();
        let cap = s.vectors.capacity();
        if s.vectors.stack.len() + moves > cap && room::ask(16 * (cap + moves) as u64).is_err() {
            return Err("memory");
        }
        let r = crate::clause::new_redundant_clause_from(s, 3, c);
        assert_eq!(r as u64, s.short.end);
        s.short.end += 2;
        let [a, b, d] = c.map(|l| {
            if l & 1 == 0 {
                (l / 2 + 1) as i32
            } else {
                -((l / 2 + 1) as i32)
            }
        });
        let [x, y, z] = c.map(|l| crate::inline::export_literal(s, l));
        println!("c sr-add {a} {b} {d} {x} {y} {z}");
    }
    Ok(())
}

// Copy both signs and compare the signed variable mapping. Estimate one
// tick per 64 bytes read or written. Charge at each sample, even if the
// search finishes before selection. Refuse the trial on a limit.
fn sample(s: &mut Solver) {
    if s.short.unavailable.is_some()
        || !crate::clause_ranking::due(s.statistics.conflicts, s.statistics.decisions)
    {
        return;
    }
    let start = crate::resources::process_time();
    let n = s.vars as u64;
    let charge = (8 * n).div_ceil(64);
    if n > MAX_VARS as u64 {
        s.short.unavailable = Some("size");
    } else if s.short.sampling + charge > 8_000_000
        || (s.limited.ticks && charge > s.limits.ticks.saturating_sub(s.statistics.work_clock()))
    {
        s.short.unavailable = Some("budget");
    } else if !room::enter(s, room::Step::Short, 6 * n + 8192) {
        s.short.unavailable = Some("memory");
    } else {
        let ok = s.short.history.sample(
            s.statistics.conflicts,
            s.statistics.decisions,
            &s.values[..2 * n as usize],
            &s.export_,
        );
        if !ok || room::stopping(s) {
            s.short.unavailable = Some("memory");
        }
        room::leave(s);
        s.short.copies += 1;
        s.short.sampling += charge;
        s.statistics.ticks += charge;
    }
    s.short.sample_us += ((crate::resources::process_time() - start) * 1e6).round() as u64;
}

pub fn before_decision(s: &mut Solver) {
    if !s.short.enabled {
        return;
    }
    if s.short.started {
        if s.short.tracking && s.statistics.decisions - s.short.decision >= WINDOW {
            stop(s);
        }
        return;
    }
    if s.statistics.conflicts < s.short.at {
        if s.short.recent {
            sample(s);
        }
        return;
    }
    s.short.started = true;
    let t = &s.statistics;
    let work = t.work_clock();
    let left = if s.limited.ticks {
        MAX_WORK.min(s.limits.ticks.saturating_sub(work))
    } else {
        MAX_WORK
    };
    let mut cost = Cost {
        left,
        ..Default::default()
    };
    let start = crate::proof::flushed_bytes(s);
    let time = crate::resources::process_time();
    let mut count = 0;
    if s.short.recent {
        cost.samples = s.short.history.retain_mapping(&s.export_);
    }
    let status = if let Some(reason) = s.short.unavailable {
        reason
    } else if s.short.cap == 0 {
        "plain"
    } else if (s.vars as usize) > MAX_VARS || s.statistics.clauses() > 1_500_000 {
        "size"
    } else if !room::enter(s, room::Step::Short, 512 << 20) {
        "memory"
    } else {
        let result = generate(s, &mut cost).and_then(|mut chosen| {
            count = chosen.len();
            insert(s, &mut cost, &mut chosen)
        });
        room::leave(s);
        result.err().unwrap_or("ok")
    };
    if s.short.recent {
        s.short.history = Default::default();
        println!(
            "c sr-history samples={} copies={} sampling={} sample_us={} scored={}",
            cost.samples, s.short.copies, s.short.sampling, s.short.sample_us, cost.scored
        );
    }
    let micros = ((crate::resources::process_time() - time) * 1e6).round() as u64;
    let end = crate::proof::flushed_bytes(s);
    let t = &mut s.statistics;
    t.ticks += cost.work;
    let a = &mut s.short;
    a.decision = t.decisions;
    a.conflicts = t.conflicts;
    a.ticks = t.search_ticks;
    a.propagated = t.search_propagations;
    a.tracking = true;
    println!("c sr-start status={status} at={} decision={} level={} before={work} generation={} us={micros} blocks={} parents={} pairs={} distinct={} existing={} skipped={} chosen={count} added={} start={start} end={end}",
        a.conflicts,a.decision,s.level,cost.work,cost.blocks,cost.parents,cost.pairs,
        cost.distinct,cost.existing,cost.skipped,(a.end-a.first)/2);
}

// The recorded references are valid only before clause collection. End
// the window before a simplification can move or renumber any of them.
pub fn stop(s: &mut Solver) {
    let a = &mut s.short;
    if !a.tracking {
        return;
    }
    let t = &s.statistics;
    println!("c sr-end decisions={} conflicts={} ticks={} propagations={} visits={} reads={} moves={} units={} clashes={} used={}",
        t.decisions-a.decision,t.conflicts-a.conflicts,t.search_ticks-a.ticks,
        t.search_propagations-a.propagated,a.visits,a.reads,a.moves,a.units,a.clashes,
        a.used.iter().filter(|&&b|b).count());
    a.tracking = false;
    a.first = 0;
    a.end = 0;
}

impl Trial {
    #[inline(always)]
    pub fn watches(&self, r: u32) -> bool {
        (r as u64) < self.end && (r as u64) >= self.first
    }
    pub fn record(&mut self, r: u32, decisions: u64, lit: Option<u32>) {
        let i = ((r as u64 - self.first) / 2) as usize;
        if let Some(l) = lit {
            self.units += 1;
            if !self.used[i] {
                let value = if l & 1 == 0 {
                    (l / 2 + 1) as i32
                } else {
                    -((l / 2 + 1) as i32)
                };
                println!("c sr-unit {i} {} {value}", decisions - self.decision);
            }
        } else {
            self.clashes += 1;
        }
        self.used[i] = true;
    }
}
