//! Not in kissat (bead SAT-playground-d96.51; option `carddemandcover`, on by
//! default since 2026-12-23, both parts, the owner's call). The at-most-one
//! constraints of the count engine's demand check (src/card.rs,
//! `build_demand`), chosen to make the bound smallest.
//!
//! The demand check adds a recovered cardinality constraint "at least `need` of
//! these literals" up against at-most-one constraints over its literals, its
//! caps. With c caps that cover the literals and u literals in no cap, at most
//! c + u of the literals can be true, so c + u < need is a contradiction. The
//! check's own caps are cliques of the input's "not both" clauses grown from the
//! literal with the most partners, each literal in one clique only. On a graph
//! of overlapping cliques that leaves literals in no clique (on
//! `urqh1c5x5...mis-103`, 25 cliques and 2 of the 129 literals left over: 27,
//! where 26 are wanted), and on a graph in which every vertex is in two
//! triangles it takes triangles from both of the two ways to partition it
//! (`dubois50...mis-99`: 55 caps, where 50 disjoint triangles exist and 51 are
//! wanted).
//!
//! With the option the caps are chosen anew:
//!   1. the maximal cliques of the "not both" graph over the counts' literals
//!      (Bron and Kerbosch with Tomita's pivot, the vertices in a degeneracy
//!      order), within the choice's own work limit; where the limit cuts the
//!      search, the check's own cliques are candidates too;
//!   2. with bit 2 of the option, the count reader's at-most-one constraints
//!      ("at least n - 1 of these n literals" over the negations) as well;
//!   3. a greedy cover: the candidate that holds the most literals not covered
//!      yet first, until no candidate covers two more;
//!   4. networks as the check forms them: rows tied by a cap;
//!   5. with bit 1, for a network whose caps and uncovered literals allow what
//!      its rows want, a helper solver is asked whether B of the candidates
//!      cover every literal of its rows that some candidate holds, B one less
//!      than the rows want and less the literals no candidate holds. Before
//!      it is asked, an independent set of the candidates' graph (literals no
//!      two of which share a candidate) larger than B says no such cover
//!      exists. A cover the helper finds is checked and replaces the caps.
//! The read at the root is the check's own and is not changed: it adds a
//! network's constraints up and takes the sum only when it is a contradiction.
//! A cover is only a choice of what to add up: every cap is a clique of the
//! input's pair clauses, a grid column or a count of the reader, each with the
//! proof it has in the check.
//!
//! Work: one meter for the card build's budget (as the check's own build) and,
//! for the clique search and the helper's questions, the choice's own limit
//! (`carddemandcoverticks`). Every scan is paid before it is done; a piece that
//! does not fit is not done. A list that grows with what is found grows through
//! `room::try_make_room`, and a refusal ends the choice.

use std::sync::atomic::AtomicBool;

use crate::cardread::Reading;
use crate::gridread::Grid;
use crate::structure::Formula;

#[inline]
fn lx(l: i32) -> usize {
    (l.unsigned_abs() as usize) * 2 + (l < 0) as usize
}

/// A cap the choice made, for `card::build_demand` to turn into a Card.
pub enum Cap {
    /// A grid's column (grid, column).
    Col(u32, u32),
    /// A clique of the input's pair clauses: its clause literals (the items are
    /// their negations) and the pair clauses in the order the proof adds them
    /// up: (0,1), (0,2), (1,2), (0,3), ...
    Clique(Vec<i32>, Vec<u32>),
    /// One pair clause (its index in the formula).
    Pair(u32),
    /// A count of the reader that says "at most one of the negations of its
    /// literals" (its index in the reading).
    Count(u32),
}

/// A network the choice made: its rows (counts of the reading) and its caps.
pub struct Net {
    pub rows: Vec<u32>,
    pub caps: Vec<Cap>,
}

/// What the choice did, for the `c card demandcover` line.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Stats {
    /// Literals with a partner, and their maximal cliques of two or more.
    pub vertices: u64,
    pub cliques: u64,
    /// The clique search ended by itself (not by its limit).
    pub complete: u64,
    /// The grid columns that are no repeat of another.
    pub columns: u64,
    /// Candidates for the greedy cover, and of them the reader's at-most-one
    /// constraints.
    pub candidates: u64,
    pub amo: u64,
    /// Caps the greedy cover chose, and of them the reader's.
    pub caps: u64,
    pub amo_caps: u64,
    /// Networks, and those the greedy cover already makes short in total.
    pub nets: u64,
    pub short: u64,
    /// Networks for which no cover by B can exist: B below 1, or an independent
    /// set larger than B.
    pub ruled_out: u64,
    /// Networks whose candidates are B or fewer: they are the cover.
    pub all: u64,
    /// The last question's B and the independent set found before it.
    pub b: u64,
    pub lower: u64,
    /// Questions to the helper: a cover found, none of that size, its limit.
    pub questions: u64,
    pub found: u64,
    pub none: u64,
    pub unknown: u64,
    /// Networks not asked: rows that share a literal, a question too large,
    /// no work or memory left for it.
    pub shared: u64,
    pub big: u64,
    pub not_asked: u64,
    /// A question about memory was answered "no": the choice ended.
    pub no_room: u64,
    /// The work of the clique search and of the questions (the choice's own
    /// limit), and of the whole choice.
    pub own: u64,
    pub work: u64,
}

/// The candidates' graph is searched for a cover only up to this size of the
/// helper's cardinality constraint: (candidates - 1) * B auxiliary variables.
const MAX_COUNTER_CELLS: u64 = 1 << 18;

/// The helper: no pass of ours and no engine of ours, and no simplification of
/// kissat's either (its preprocessing looks at the work limit only between its
/// steps, and a question ran 40% past its limit with it): a search alone.
const HELPER: &[(&str, i32)] = &[
    ("quiet", 1),
    ("simplify", 0),
    ("preprocess", 0),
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
    ("freeread", 0),
    ("ctlsplit", 0),
    ("factortwin", 0),
];

/// The work of the choice, against the card build's budget and the choice's
/// own limit. Every poll writes the solver's clock: a signal can end the run
/// at any point, and the exit line must not lose what was done.
struct Meter<'a> {
    work: u64,
    /// The work the clique search and the questions may do, together.
    own_ticks: u64,
    /// The tick count the card build may reach (its budget; the stop flag is in
    /// `budget`): a question is given less than what is left of it.
    build_limit: u64,
    budget: &'a dyn Fn(u64) -> bool,
    clock: &'a mut u64,
    /// The card build's budget, its stop flag or the memory guard said no: the
    /// choice ends with nothing.
    ended: bool,
    /// The choice's own limit said no: the clique search and the questions end.
    cut: bool,
    /// A question about memory was answered "no".
    no_room: bool,
    own_work: u64,
}

impl<'a> Meter<'a> {
    /// Room for `n` units of the card build's work: paid and true, or nothing
    /// paid and false.
    fn pay(&mut self, n: u64) -> bool {
        if self.ended {
            return false;
        }
        let to = self.work.saturating_add(n);
        if (self.budget)(to) {
            self.ended = true;
            *self.clock = self.work;
            return false;
        }
        self.work = to;
        *self.clock = to;
        true
    }
    /// The same within the choice's own limit too.
    fn own(&mut self, n: u64) -> bool {
        if self.cut || self.ended {
            return false;
        }
        if self.own_work.saturating_add(n) > self.own_ticks {
            self.cut = true;
            *self.clock = self.work;
            return false;
        }
        let ok = self.pay(n);
        if ok {
            self.own_work += n;
        }
        ok
    }
    /// Room for tables of `bytes` that are made at once: false (and the choice
    /// ends) when the memory guard says no.
    fn tables(&mut self, bytes: u64) -> bool {
        if self.ended {
            return false;
        }
        if crate::room::ask(bytes).is_err() {
            self.ended = true;
            self.no_room = true;
            return false;
        }
        true
    }
}

/// The items (the literals of the counts that want two or more) numbered
/// densely, so that every table of the choice but this one is as large as the
/// items and not as the formula.
struct Items {
    /// An item literal's number, `u32::MAX` for any other literal.
    dense: Vec<u32>,
    /// The item literal of each number.
    lit: Vec<i32>,
}

impl Items {
    /// The number of an item literal.
    #[inline]
    fn of(&self, x: i32) -> u32 {
        let d = self.dense[lx(x)];
        debug_assert!(d != u32::MAX, "{} is no item", x);
        d
    }
    #[inline]
    fn get(&self, x: i32) -> Option<u32> {
        let d = self.dense[lx(x)];
        (d != u32::MAX).then_some(d)
    }
}

/// The "not both" graph over the items: vertex v is item v, its neighbours are
/// `adj[start[v]..start[v + 1]]`, sorted.
struct Graph {
    start: Vec<u32>,
    adj: Vec<u32>,
}

impl Graph {
    #[inline]
    fn len(&self) -> usize {
        self.start.len() - 1
    }
    #[inline]
    fn nbrs(&self, v: u32) -> &[u32] {
        &self.adj[self.start[v as usize] as usize..self.start[v as usize + 1] as usize]
    }
}

/// The graph of `pairs` (clause literals, every clause from both sides, without
/// repeats) over the items' numbers.
fn graph(pairs: &[(i32, i32, u32)], it: &Items, m: &mut Meter) -> Option<Graph> {
    let n = it.lit.len();
    let e = pairs.len() as u64;
    let log = 64 - e.leading_zeros() as u64 + 1;
    if !m.pay(2 * n as u64 + 3 * e + e * log) || !m.tables(8 * n as u64 + 8 * e + 8) {
        return None;
    }
    let mut start = vec![0u32; n + 1];
    for p in pairs {
        start[it.of(-p.0) as usize + 1] += 1;
    }
    for i in 1..start.len() {
        start[i] += start[i - 1];
    }
    let mut fill = start.clone();
    let mut adj = vec![0u32; pairs.len()];
    for p in pairs {
        let u = it.of(-p.0) as usize;
        adj[fill[u] as usize] = it.of(-p.1);
        fill[u] += 1;
    }
    for v in 0..n {
        adj[start[v] as usize..start[v + 1] as usize].sort_unstable();
    }
    Some(Graph { start, adj })
}

/// The vertices in a degeneracy order (Batagelj and Zaversnik): each has the
/// fewest neighbours among those after it. Returns the order and each vertex's
/// place in it.
fn degeneracy(g: &Graph, m: &mut Meter) -> Option<(Vec<u32>, Vec<u32>)> {
    let n = g.len();
    if !m.pay(4 * n as u64 + g.adj.len() as u64) || !m.tables(20 * n as u64 + 8) {
        return None;
    }
    let mut deg: Vec<u32> = (0..n as u32).map(|v| g.start[v as usize + 1] - g.start[v as usize]).collect();
    let md = deg.iter().copied().max().unwrap_or(0) as usize;
    let mut bin = vec![0u32; md + 1];
    for &d in &deg {
        bin[d as usize] += 1;
    }
    let mut s = 0u32;
    for b in bin.iter_mut() {
        let c = *b;
        *b = s;
        s += c;
    }
    let mut pos = vec![0u32; n];
    let mut vert = vec![0u32; n];
    for v in 0..n {
        let d = deg[v] as usize;
        pos[v] = bin[d];
        vert[bin[d] as usize] = v as u32;
        bin[d] += 1;
    }
    for d in (1..=md).rev() {
        bin[d] = bin[d - 1];
    }
    if md > 0 || !bin.is_empty() {
        bin[0] = 0;
    }
    for i in 0..n {
        let v = vert[i];
        for &u in g.nbrs(v) {
            let (du, dv) = (deg[u as usize], deg[v as usize]);
            if du > dv {
                let pu = pos[u as usize];
                let pw = bin[du as usize];
                let w = vert[pw as usize];
                if u != w {
                    pos[u as usize] = pw;
                    vert[pu as usize] = w;
                    pos[w as usize] = pu;
                    vert[pw as usize] = u;
                }
                bin[du as usize] += 1;
                deg[u as usize] -= 1;
            }
        }
    }
    Some((vert, pos))
}

/// What intersecting sorted lists of these lengths costs: a binary search for
/// each element of the shorter when it is much shorter, else a merge.
#[inline]
fn meet_cost(a: usize, b: usize) -> u64 {
    let (s, l) = if a <= b { (a, b) } else { (b, a) };
    if s.saturating_mul(16) < l {
        (s as u64) * (64 - (l as u64).leading_zeros() as u64 + 1)
    } else {
        (a + b) as u64
    }
}

/// `a` and `b` meet in these elements, in order (appended to `out`).
fn meet(a: &[u32], b: &[u32], out: &mut Vec<u32>) {
    let (s, l) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    if s.len().saturating_mul(16) < l.len() {
        for &x in s {
            if l.binary_search(&x).is_ok() {
                out.push(x);
            }
        }
    } else {
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    out.push(a[i]);
                    i += 1;
                    j += 1;
                }
            }
        }
    }
}

/// How many elements `a` and `b` share.
fn meet_count(a: &[u32], b: &[u32]) -> u32 {
    let (s, l) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    if s.len().saturating_mul(16) < l.len() {
        s.iter().filter(|x| l.binary_search(x).is_ok()).count() as u32
    } else {
        let (mut i, mut j, mut n) = (0, 0, 0u32);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    n += 1;
                    i += 1;
                    j += 1;
                }
            }
        }
        n
    }
}

/// One level of the search: P, X with room to grow, and the candidates still
/// to be tried, all in the arena.
struct Frame {
    p: usize,
    pn: usize,
    x: usize,
    xn: usize,
    c: usize,
    cn: usize,
    next: usize,
}

/// The maximal cliques of two or more vertices, each as its vertices (in the
/// order they were added). False in the second place when the choice's own
/// limit ended the search; None when the choice has to end.
fn cliques(g: &Graph, m: &mut Meter) -> Option<(Vec<u32>, Vec<u32>, bool)> {
    let (order, pos) = degeneracy(g, m)?;
    // the cliques found: their vertices, and where each begins
    let mut found: Vec<u32> = Vec::new();
    let mut found_start: Vec<u32> = vec![0];
    let mut arena: Vec<u32> = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    let mut r: Vec<u32> = Vec::new();
    let mut scratch: Vec<u32> = Vec::new();
    // P' and X' lie in one vertex's neighbours, and a clique and the stack of
    // frames are no deeper than the most neighbours and one
    let most = (0..g.len() as u32).map(|v| g.nbrs(v).len()).max().unwrap_or(0) + 1;
    if !crate::room::try_make_room(&mut scratch, most) || !crate::room::try_make_room(&mut r, most) || !crate::room::try_make_room(&mut stack, most) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    for &v in &order {
        // P: the later neighbours, X: the earlier ones
        let nv = g.nbrs(v);
        if !m.own(2 * nv.len() as u64 + 1) {
            return if m.ended { None } else { Some((found, found_start, false)) };
        }
        let later = nv.iter().filter(|&&u| pos[u as usize] > pos[v as usize]).count();
        if later == 0 {
            // {v} with its earlier neighbours: no clique that starts here
            continue;
        }
        if !crate::room::try_make_room(&mut arena, 2 * nv.len() + later) {
            m.ended = true;
            m.no_room = true;
            return None;
        }
        arena.clear();
        arena.extend(nv.iter().copied().filter(|&u| pos[u as usize] > pos[v as usize]));
        let pn = arena.len();
        arena.extend(nv.iter().copied().filter(|&u| pos[u as usize] < pos[v as usize]));
        let xn = arena.len() - pn;
        // room for X to grow by every candidate, and the candidates
        arena.resize(arena.len() + pn, 0);
        r.clear();
        r.push(v);
        match frame(g, &mut arena, 0, pn, pn, xn, m) {
            Err(()) => return if m.ended { None } else { Some((found, found_start, false)) },
            Ok(f) => stack.push(f),
        }
        while let Some(top) = stack.last() {
            if top.next == top.cn {
                let base = top.p;
                stack.pop();
                arena.truncate(base);
                r.pop();
                continue;
            }
            let (p, pn, x, xn, c, next) = (top.p, top.pn, top.x, top.xn, top.c, top.next);
            let w = arena[c + next];
            stack.last_mut().unwrap().next += 1;
            let nw = g.nbrs(w);
            // P' and X' after the arena's end, then the parent's P and X
            // updated: w moves from P to X
            let cost = meet_cost(pn, nw.len()) + meet_cost(xn, nw.len()) + (pn + xn) as u64 + 2;
            if !m.own(cost) {
                return if m.ended { None } else { Some((found, found_start, false)) };
            }
            scratch.clear();
            meet(&arena[p..p + pn], nw, &mut scratch);
            let pn2 = scratch.len();
            meet(&arena[x..x + xn], nw, &mut scratch);
            let xn2 = scratch.len() - pn2;
            {
                // the parent: w out of P (sorted) and into X (sorted, with room)
                let at = arena[p..p + pn].binary_search(&w).expect("a candidate is in P");
                arena.copy_within(p + at + 1..p + pn, p + at);
                let into = arena[x..x + xn].binary_search(&w).unwrap_err();
                arena.copy_within(x + into..x + xn, x + into + 1);
                arena[x + into] = w;
                let top = stack.last_mut().unwrap();
                top.pn -= 1;
                top.xn += 1;
            }
            if pn2 == 0 {
                if xn2 == 0 {
                    // R + w is maximal
                    let size = r.len() + 1;
                    if !m.own(size as u64) {
                        return if m.ended { None } else { Some((found, found_start, false)) };
                    }
                    if !crate::room::try_make_room(&mut found, size) || !crate::room::try_make_room(&mut found_start, 1) {
                        m.ended = true;
                        m.no_room = true;
                        return None;
                    }
                    found.extend_from_slice(&r);
                    found.push(w);
                    found_start.push(found.len() as u32);
                }
                continue;
            }
            let base = arena.len();
            if !crate::room::try_make_room(&mut arena, 3 * pn2 + xn2) {
                m.ended = true;
                m.no_room = true;
                return None;
            }
            arena.extend_from_slice(&scratch[..pn2]);
            arena.extend_from_slice(&scratch[pn2..]);
            arena.resize(base + 2 * pn2 + xn2, 0);
            match frame(g, &mut arena, base, pn2, base + pn2, xn2, m) {
                Err(()) => return if m.ended { None } else { Some((found, found_start, false)) },
                Ok(f) => {
                    r.push(w);
                    stack.push(f);
                }
            }
        }
    }
    Some((found, found_start, true))
}

/// A frame over P = arena[p..p + pn] and X = arena[x..x + xn] (with room for
/// pn more after X): the pivot u of P and X with the most neighbours in P, and
/// the candidates P less u's neighbours, written at the arena's end.
fn frame(g: &Graph, arena: &mut Vec<u32>, p: usize, pn: usize, x: usize, xn: usize, m: &mut Meter) -> Result<Frame, ()> {
    let mut cost = 0u64;
    for i in p..p + pn {
        cost += meet_cost(pn, g.nbrs(arena[i]).len());
    }
    for i in x..x + xn {
        cost += meet_cost(pn, g.nbrs(arena[i]).len());
    }
    if !m.own(cost + pn as u64 + 1) {
        return Err(());
    }
    let mut best = (0u32, u32::MAX);
    for i in (p..p + pn).chain(x..x + xn) {
        let u = arena[i];
        let k = meet_count(&arena[p..p + pn], g.nbrs(u));
        if best.1 == u32::MAX || k > best.0 {
            best = (k, u);
        }
    }
    let nu = g.nbrs(best.1);
    if !m.own(meet_cost(pn, nu.len()) + pn as u64) {
        return Err(());
    }
    if !crate::room::try_make_room(arena, pn) {
        m.ended = true;
        m.no_room = true;
        return Err(());
    }
    let c = arena.len();
    for i in p..p + pn {
        let w = arena[i];
        if nu.binary_search(&w).is_err() {
            arena.push(w);
        }
    }
    let cn = arena.len() - c;
    Ok(Frame { p, pn, x, xn, c, cn, next: 0 })
}

/// A candidate cap: its kind (0 a grid column, 1 a clique, 2 a pair clause, 3 a
/// count of the reader), where it comes from, and its items (their numbers) in
/// the arena `items`.
#[derive(Clone, Copy)]
struct Cand {
    kind: u8,
    a: u32,
    b: u32,
    start: u32,
    len: u32,
    /// A maximal clique of a clique search that ended by itself: no candidate
    /// of that search holds it, and none is a repeat of it.
    maximal: bool,
}

/// The pair clause over clause literals a and b.
fn pair_id(pairs: &[(i32, i32, u32)], a: i32, b: i32) -> Option<u32> {
    pairs.binary_search_by_key(&(a, b), |p| (p.0, p.1)).ok().map(|k| pairs[k].2)
}

/// A grid column with a pair that is no input clause (a `rup` line of its proof):
/// an exclusion the graph of pair clauses does not have.
fn implied(col: &crate::gridread::Col) -> bool {
    col.lits.len() >= 2 && crate::gridread::col_lines(col) > (col.lits.len() >= 3) as u64
}

/// The choice (see the head of this file). `cols` are the grid columns with two
/// or more items, as (items, 0, grid, column); `pairs` the input's pair clauses
/// over two items, sorted, without repeats, each from both sides; `wanting` the
/// counts that want two or more. `most_terms` is the most proof terms a Card may
/// take. Returns None when the card build's budget, its stop flag or the memory
/// guard ended the choice: then no network is made, as in the check's own build.
#[allow(clippy::too_many_arguments)]
pub fn choose(
    f: &Formula,
    reading: &Reading,
    grids: &[Grid],
    item: &[bool],
    wanting: &[u32],
    cols: &[(u32, u8, u32, u32)],
    pairs: &[(i32, i32, u32)],
    bits: i32,
    own_ticks: u64,
    most_terms: u64,
    work: u64,
    build_limit: u64,
    budget: &dyn Fn(u64) -> bool,
    clock: &mut u64,
    stop: &AtomicBool,
    stats: &mut Stats,
) -> (u64, Option<Vec<Net>>) {
    let start = work;
    let mut m = Meter { work, own_ticks, build_limit, budget, clock, ended: false, cut: false, no_room: false, own_work: 0 };
    let nets = choose_inner(f, reading, grids, item, wanting, cols, pairs, bits, most_terms, &mut m, stop, stats);
    stats.own = m.own_work;
    stats.work = m.work - start;
    stats.no_room += m.no_room as u64;
    (m.work, if m.ended { None } else { nets })
}

#[allow(clippy::too_many_arguments)]
fn choose_inner(
    f: &Formula,
    reading: &Reading,
    grids: &[Grid],
    item: &[bool],
    wanting: &[u32],
    cols: &[(u32, u8, u32, u32)],
    pairs: &[(i32, i32, u32)],
    bits: i32,
    most_terms: u64,
    m: &mut Meter,
    stop: &AtomicBool,
    stats: &mut Stats,
) -> Option<Vec<Net>> {
    let _ = f;
    let nl = item.len();
    // nothing to choose from (no pair clause, no grid column, no at-most-one
    // constraint of the reader over two items): no network, as in the check's
    // own build, and nothing paid for numbering the items
    let amo_shape = |c: &crate::cardread::Found| c.lits.len() >= 3 && c.need as usize == c.lits.len() - 1;
    if pairs.is_empty() && cols.is_empty() {
        if bits & 2 == 0 {
            return Some(Vec::new());
        }
        let scan: u64 = reading.found.iter().filter(|c| amo_shape(c)).map(|c| c.lits.len() as u64).sum();
        if !m.pay(reading.found.len() as u64 + scan) {
            return None;
        }
        if !reading.found.iter().any(|c| amo_shape(c) && c.lits.iter().filter(|&&l| item[lx(-l)]).count() >= 2) {
            return Some(Vec::new());
        }
    }
    // the items numbered densely: one table as large as the formula, the
    // others as large as the items
    let held: u64 = wanting.iter().map(|&ci| reading.found[ci as usize].lits.len() as u64).sum();
    if !m.pay(nl as u64 + 2 * held) || !m.tables(4 * nl as u64 + 4 * held) {
        return None;
    }
    let mut it = Items { dense: vec![u32::MAX; nl], lit: Vec::new() };
    if !crate::room::try_make_room(&mut it.lit, held as usize) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    for &ci in wanting {
        for &l in &reading.found[ci as usize].lits {
            if it.dense[lx(l)] == u32::MAX {
                it.dense[lx(l)] = it.lit.len() as u32;
                it.lit.push(l);
            }
        }
    }
    let n = it.lit.len();
    // the cliques first: maximal ones within the choice's own limit
    let mut cands: Vec<Cand> = Vec::new();
    let mut items: Vec<u32> = Vec::new();
    let mut complete = false;
    let mut found: Vec<u32> = Vec::new();
    let mut found_start: Vec<u32> = vec![0];
    if !pairs.is_empty() && bits & 1 != 0 {
        let g = graph(pairs, &it, m)?;
        stats.vertices = (0..g.len() as u32).filter(|&v| !g.nbrs(v).is_empty()).count() as u64;
        let (f2, s2, whole) = cliques(&g, m)?;
        found = f2;
        found_start = s2;
        complete = whole;
        stats.complete = whole as u64;
        stats.cliques = found_start.len() as u64 - 1;
    }
    // the grid columns. The grid reader gives a column once for every grid it is
    // part of, so most grid columns repeat (on `urqh` 34,198 of them hold 78
    // sets of items): the repeats are dropped by a hash of the items and a
    // comparison of the items, before anything is sorted (a column's literals
    // are sorted, so the same items come in the same order). Where the clique
    // search ended by itself and no clique was cut into pieces, a column whose
    // pairs are all input clauses lies in a maximal clique that is a candidate
    // as it stands, and is not looked at. (A column across the pieces of a cut
    // clique is in no candidate: review round 2)
    let whole_cliques = complete && (0..found_start.len() - 1).all(|k| (found_start[k + 1] - found_start[k]) as usize <= crate::card::MAX_CLIQUE);
    let log = 64 - (cols.len() as u64).leading_zeros() as u64 + 1;
    if !m.pay(cols.len() as u64 * (log + 2)) || !m.tables(24 * cols.len() as u64) {
        return None;
    }
    let col_items = |gi: u32, ci: u32| grids[gi as usize].cols[ci as usize].lits.iter().filter_map(|&l| it.get(l));
    let mut keyed: Vec<(u64, u32, u32)> = Vec::new();
    if !crate::room::try_make_room(&mut keyed, cols.len()) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    for (k, &(count, _, gi, ci)) in cols.iter().enumerate() {
        let col = &grids[gi as usize].cols[ci as usize];
        if whole_cliques && !implied(col) {
            continue;
        }
        if !m.pay(2 * col.lits.len() as u64) {
            return None;
        }
        if crate::card::col_terms(col) > most_terms {
            continue;
        }
        let mut h = count as u64;
        for d in col_items(gi, ci) {
            let mut v = (d as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            v ^= v >> 29;
            h = h.wrapping_mul(0x100_0000_01B3).wrapping_add(v);
        }
        keyed.push((h, count, k as u32));
    }
    keyed.sort_unstable();
    for (i, &(h, count, k)) in keyed.iter().enumerate() {
        let (_, _, gi, ci) = cols[k as usize];
        if !m.pay(2 * grids[gi as usize].cols[ci as usize].lits.len() as u64) {
            return None;
        }
        // the same hash and size as the one before: the same items, or not
        if i > 0 && keyed[i - 1].0 == h && keyed[i - 1].1 == count {
            let (_, _, pg, pc) = cols[keyed[i - 1].2 as usize];
            if col_items(gi, ci).eq(col_items(pg, pc)) {
                continue;
            }
        }
        if !crate::room::try_make_room(&mut items, count as usize) || !crate::room::try_make_room(&mut cands, 1) {
            m.ended = true;
            m.no_room = true;
            return None;
        }
        let at = items.len() as u32;
        items.extend(col_items(gi, ci));
        cands.push(Cand { kind: 0, a: gi, b: ci, start: at, len: items.len() as u32 - at, maximal: false });
    }
    drop(keyed);
    stats.columns = cands.len() as u64;
    // the cliques as candidates: one larger than the check's largest is cut into
    // pieces; where their search was cut, the check's own cliques too
    if !m.pay(2 * found.len() as u64 + found_start.len() as u64) {
        return None;
    }
    if !crate::room::try_make_room(&mut items, found.len()) || !crate::room::try_make_room(&mut cands, found.len() / 2 + found_start.len()) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    for k in 0..found_start.len() - 1 {
        let vs = &found[found_start[k] as usize..found_start[k + 1] as usize];
        // (a piece of a clique that was cut is no maximal clique)
        let maximal = complete && vs.len() <= crate::card::MAX_CLIQUE;
        for piece in vs.chunks(crate::card::MAX_CLIQUE) {
            if piece.len() < 2 {
                continue;
            }
            let at = items.len() as u32;
            items.extend_from_slice(piece);
            if piece.len() == 2 {
                let (a, b) = (-it.lit[piece[0] as usize], -it.lit[piece[1] as usize]);
                let id = pair_id(pairs, a, b).expect("an edge is a pair clause");
                cands.push(Cand { kind: 2, a: id, b: 0, start: at, len: 2, maximal });
            } else {
                cands.push(Cand { kind: 1, a: at, b: 0, start: at, len: piece.len() as u32, maximal });
            }
        }
    }
    drop(found);
    drop(found_start);
    if !pairs.is_empty() && !complete {
        grown(pairs, &it, m, &mut cands, &mut items)?;
    }
    // the reader's at-most-one constraints: "at least n - 1 of these n" over
    // the negations of items
    if bits & 2 != 0 {
        if !m.pay(reading.found.len() as u64) {
            return None;
        }
        for (ci, c) in reading.found.iter().enumerate() {
            let k = c.lits.len();
            if !amo_shape(c) {
                continue;
            }
            if !m.pay(2 * k as u64) {
                return None;
            }
            let count = c.lits.iter().filter(|&&l| it.get(-l).is_some()).count();
            if count < 2 || reading.terms(ci) > most_terms {
                continue;
            }
            if !crate::room::try_make_room(&mut items, count) || !crate::room::try_make_room(&mut cands, 1) {
                m.ended = true;
                m.no_room = true;
                return None;
            }
            let at = items.len() as u32;
            items.extend(c.lits.iter().filter_map(|&l| it.get(-l)));
            cands.push(Cand { kind: 3, a: ci as u32, b: 0, start: at, len: count as u32, maximal: false });
            stats.amo += 1;
        }
    }
    // the same items twice, or inside another candidate's: one is enough
    let cands = prune(cands, &mut items, n, m)?;
    stats.candidates = cands.len() as u64;
    if cands.is_empty() {
        return Some(Vec::new());
    }
    // the candidates holding each item (only those that are left: the arena
    // still holds the items of the candidates the pruning dropped)
    let total: usize = cands.iter().map(|c| c.len as usize).sum();
    // the index, what is left of each candidate, the heap, the cover, the
    // picks, and the scratch of the questions
    if !m.pay(2 * total as u64 + n as u64) || !m.tables(4 * total as u64 + 16 * n as u64 + 40 * cands.len() as u64) {
        return None;
    }
    let mut hold_start = vec![0u32; n + 1];
    for c in &cands {
        for &d in &items[c.start as usize..(c.start + c.len) as usize] {
            hold_start[d as usize + 1] += 1;
        }
    }
    for i in 1..hold_start.len() {
        hold_start[i] += hold_start[i - 1];
    }
    let mut holders = vec![0u32; total];
    {
        let mut fill = hold_start.clone();
        for (k, c) in cands.iter().enumerate() {
            for &d in &items[c.start as usize..(c.start + c.len) as usize] {
                holders[fill[d as usize] as usize] = k as u32;
                fill[d as usize] += 1;
            }
        }
    }
    let holders_of = |d: u32| &holders[hold_start[d as usize] as usize..hold_start[d as usize + 1] as usize];
    // the greedy cover: the most items not covered yet first
    let mut left: Vec<u32> = cands.iter().map(|c| c.len).collect();
    let mut covered_by = vec![0u32; n];
    let mut picks: Vec<u32> = Vec::with_capacity(cands.len());
    {
        use std::cmp::Reverse;
        let mut heap: std::collections::BinaryHeap<(u32, u32, Reverse<(u8, u32, u32, u32)>)> = std::collections::BinaryHeap::with_capacity(cands.len());
        for (k, c) in cands.iter().enumerate() {
            if c.len >= 2 {
                heap.push((c.len, c.len, Reverse((c.kind, c.a, c.b, k as u32))));
            }
        }
        let log = 64 - (cands.len() as u64).leading_zeros() as u64 + 1;
        while let Some((cnt, len, key)) = heap.pop() {
            if !m.pay(log) {
                return None;
            }
            let k = key.0 .3 as usize;
            if left[k] != cnt {
                if left[k] >= 2 {
                    heap.push((left[k], len, key));
                }
                continue;
            }
            picks.push(k as u32);
            let p = picks.len() as u32;
            let c = cands[k];
            for &d in &items[c.start as usize..(c.start + c.len) as usize] {
                if covered_by[d as usize] != 0 {
                    continue;
                }
                let hs = holders_of(d);
                if !m.pay(1 + hs.len() as u64) {
                    return None;
                }
                covered_by[d as usize] = p;
                for &h in hs {
                    left[h as usize] -= 1;
                }
            }
        }
    }
    stats.caps = picks.len() as u64;
    stats.amo_caps = picks.iter().filter(|&&k| cands[k as usize].kind == 3).count() as u64;
    // rows and caps tied by an item are one network, as in the check's own build
    if !m.pay(held) {
        return None;
    }
    let rows: Vec<u32> = wanting.iter().copied().filter(|&ci| reading.found[ci as usize].lits.iter().any(|&l| covered_by[it.of(l) as usize] != 0)).collect();
    if rows.is_empty() {
        return Some(Vec::new());
    }
    let nr = rows.len();
    let rows_held: u64 = rows.iter().map(|&ci| reading.found[ci as usize].lits.len() as u64).sum();
    if !m.pay(2 * (nr + picks.len()) as u64 + rows_held) {
        return None;
    }
    let mut parent: Vec<u32> = (0..(nr + picks.len()) as u32).collect();
    fn find(parent: &mut [u32], mut x: u32) -> u32 {
        while parent[x as usize] != x {
            parent[x as usize] = parent[parent[x as usize] as usize];
            x = parent[x as usize];
        }
        x
    }
    for (r, &ci) in rows.iter().enumerate() {
        for &l in &reading.found[ci as usize].lits {
            let p = covered_by[it.of(l) as usize];
            if p != 0 {
                let (a, b) = (find(&mut parent, r as u32), find(&mut parent, nr as u32 + p - 1));
                if a != b {
                    parent[b as usize] = a;
                }
            }
        }
    }
    let mut net_of_root: Vec<u32> = vec![u32::MAX; nr + picks.len()];
    let mut net_rows: Vec<Vec<u32>> = Vec::new();
    let mut net_caps: Vec<Vec<u32>> = Vec::new();
    for r in 0..nr {
        let root = find(&mut parent, r as u32) as usize;
        if net_of_root[root] == u32::MAX {
            net_of_root[root] = net_rows.len() as u32;
            net_rows.push(Vec::new());
            net_caps.push(Vec::new());
        }
        net_rows[net_of_root[root] as usize].push(rows[r]);
    }
    for (p, &k) in picks.iter().enumerate() {
        let root = find(&mut parent, (nr + p) as u32) as usize;
        if net_of_root[root] != u32::MAX {
            net_caps[net_of_root[root] as usize].push(k);
        }
    }
    stats.nets = net_rows.len() as u64;
    // a better cover where the greedy one is not short
    if bits & 1 != 0 {
        let mut ask = Ask { mark: vec![0u32; n], stamp: 0, inu: vec![0u32; cands.len()] };
        for i in 0..net_rows.len() {
            if net_caps[i].is_empty() {
                continue;
            }
            if let Some(better) = better_cover(reading, &it, &net_rows[i], &net_caps[i], &cands, &hold_start, &holders, &covered_by, &mut ask, m, stop, stats)? {
                net_caps[i] = better;
            }
        }
    }
    // the networks' caps as the check makes its Cards
    let mut out: Vec<Net> = Vec::with_capacity(net_rows.len());
    for (rows, caps) in net_rows.into_iter().zip(net_caps) {
        if caps.is_empty() {
            continue;
        }
        let mut made: Vec<Cap> = Vec::with_capacity(caps.len());
        for &k in &caps {
            let c = cands[k as usize];
            made.push(match c.kind {
                0 => Cap::Col(c.a, c.b),
                1 => {
                    let q: Vec<i32> = items[c.start as usize..(c.start + c.len) as usize].iter().map(|&d| -it.lit[d as usize]).collect();
                    let len = q.len() as u64;
                    if !m.pay(len * len * 4) {
                        return None;
                    }
                    let mut ids = Vec::with_capacity(q.len() * (q.len() - 1) / 2);
                    for t in 1..q.len() {
                        for j in 0..t {
                            ids.push(pair_id(pairs, q[j], q[t]).expect("a clique's pairs are pair clauses"));
                        }
                    }
                    Cap::Clique(q, ids)
                }
                2 => Cap::Pair(c.a),
                _ => Cap::Count(c.a),
            });
        }
        out.push(Net { rows, caps: made });
    }
    Some(out)
}

/// A duplicate's kind, the cheapest proof first: a pair clause is an input
/// clause, a clique adds input clauses up, a grid column may need `rup` lines,
/// a count has the reader's proof.
fn kind_rank(kind: u8) -> u8 {
    match kind {
        2 => 0,
        1 => 1,
        0 => 2,
        _ => 3,
    }
}

/// The candidates without repeats (the same items: the one with the cheapest
/// proof stays) and without those whose items all lie in another candidate.
/// A cover can always take the other one instead, so no bound gets weaker. A
/// maximal clique of a search that ended by itself is in no other clique of
/// that search, so only the other candidates (grid columns, the reader's
/// constraints, the check's own cliques, pieces of a large clique) are looked
/// at, each against every candidate that holds its rarest item.
fn prune(cands: Vec<Cand>, items: &mut [u32], n: usize, m: &mut Meter) -> Option<Vec<Cand>> {
    if cands.is_empty() {
        return Some(cands);
    }
    // the candidates that hold each item
    let held: u64 = cands.iter().map(|c| c.len as u64).sum();
    if !m.pay(2 * held + 2 * n as u64 + cands.len() as u64) || !m.tables(4 * held + 12 * n as u64 + cands.len() as u64) {
        return None;
    }
    let mut start = vec![0u32; n + 1];
    for c in &cands {
        for &d in &items[c.start as usize..(c.start + c.len) as usize] {
            start[d as usize + 1] += 1;
        }
    }
    for i in 1..start.len() {
        start[i] += start[i - 1];
    }
    let mut holders = vec![0u32; held as usize];
    {
        let mut fill = start.clone();
        for (k, c) in cands.iter().enumerate() {
            for &d in &items[c.start as usize..(c.start + c.len) as usize] {
                holders[fill[d as usize] as usize] = k as u32;
                fill[d as usize] += 1;
            }
        }
    }
    // o stands in for c: it holds every item of c and is longer, or as long (the
    // same items, then) with a cheaper proof, or as cheap and earlier
    let better = |o: &Cand, oi: usize, c: &Cand, ci: usize| -> bool {
        o.len > c.len || (o.len == c.len && (kind_rank(o.kind), o.a, o.b, oi) < (kind_rank(c.kind), c.a, c.b, ci))
    };
    let mut mark = vec![0u32; n];
    let mut stamp = 0u32;
    let mut inside = vec![false; cands.len()];
    for (k, c) in cands.iter().enumerate() {
        if c.maximal {
            continue;
        }
        let mine = &items[c.start as usize..(c.start + c.len) as usize];
        // the item held by the fewest candidates: one that holds them all holds it
        if !m.pay(c.len as u64) {
            return None;
        }
        let d0 = *mine.iter().min_by_key(|&&d| (start[d as usize + 1] - start[d as usize], d)).unwrap();
        let hs = &holders[start[d0 as usize] as usize..start[d0 as usize + 1] as usize];
        if !m.pay(c.len as u64 + hs.len() as u64) {
            return None;
        }
        stamp += 1;
        for &d in mine {
            mark[d as usize] = stamp;
        }
        for &h in hs {
            let o = cands[h as usize];
            if h as usize == k || inside[h as usize] && o.len == c.len || !better(&o, h as usize, c, k) {
                continue;
            }
            if !m.pay(o.len as u64) {
                return None;
            }
            let theirs = &items[o.start as usize..(o.start + o.len) as usize];
            if theirs.iter().filter(|&&d| mark[d as usize] == stamp).count() == c.len as usize {
                inside[k] = true;
                break;
            }
        }
    }
    Some(cands.into_iter().zip(inside).filter(|(_, d)| !d).map(|(c, _)| c).collect())
}

/// The check's own cliques (`card::build_demand` before this option): grown from
/// the literal with the most partners, each literal in one clique.
fn grown(pairs: &[(i32, i32, u32)], it: &Items, m: &mut Meter, cands: &mut Vec<Cand>, items: &mut Vec<u32>) -> Option<()> {
    let n = it.lit.len();
    let mut degree: Vec<(i32, i32)> = Vec::new();
    let mut i = 0;
    while i < pairs.len() {
        let mut j = i;
        while j < pairs.len() && pairs[j].0 == pairs[i].0 {
            j += 1;
        }
        degree.push((-((j - i) as i32), pairs[i].0));
        i = j;
    }
    if !m.pay(2 * n as u64 + 2 * degree.len() as u64) || !m.tables(8 * n as u64 + 8 * degree.len() as u64) {
        return None;
    }
    degree.sort_unstable();
    // by an item's number: the partners of its clause literal, and "in a clique"
    let mut partners_of = vec![0i32; n];
    for &(d, l) in &degree {
        partners_of[it.of(-l) as usize] = d;
    }
    let mut used = vec![false; n];
    for &(_, v) in &degree {
        if !m.pay(1) {
            return None;
        }
        if used[it.of(-v) as usize] {
            continue;
        }
        let mut q = vec![v];
        let mut partners: Vec<(i32, i32)> = Vec::new();
        let mut k = pairs.partition_point(|p| p.0 < v);
        while k < pairs.len() && pairs[k].0 == v {
            let u = pairs[k].1;
            if !used[it.of(-u) as usize] {
                partners.push((partners_of[it.of(-u) as usize], u));
            }
            k += 1;
        }
        if !m.pay(partners.len() as u64 * 4) {
            return None;
        }
        partners.sort_unstable();
        for &(_, u) in &partners {
            if q.len() >= crate::card::MAX_CLIQUE {
                break;
            }
            if !m.pay(q.len() as u64) {
                return None;
            }
            if q.iter().all(|&w| pair_id(pairs, w, u).is_some()) {
                q.push(u);
            }
        }
        if q.len() >= 2 {
            for &l in &q {
                used[it.of(-l) as usize] = true;
            }
            if !crate::room::try_make_room(items, q.len()) || !crate::room::try_make_room(cands, 1) {
                m.ended = true;
                m.no_room = true;
                return None;
            }
            let at = items.len() as u32;
            items.extend(q.iter().map(|&l| it.of(-l)));
            if q.len() == 2 {
                let id = pair_id(pairs, q[0], q[1]).expect("an edge is a pair clause");
                cands.push(Cand { kind: 2, a: id, b: 0, start: at, len: 2, maximal: false });
            } else {
                cands.push(Cand { kind: 1, a: at, b: 0, start: at, len: q.len() as u32, maximal: false });
            }
        }
    }
    Some(())
}

/// Scratch of `better_cover`: a stamp per item and a count per candidate.
struct Ask {
    mark: Vec<u32>,
    stamp: u32,
    inu: Vec<u32>,
}

/// A cover of a network's items by fewer candidates than its rows want, when
/// the greedy one is not short: Some(caps) when one was found, None when not;
/// the outer None ends the choice.
#[allow(clippy::too_many_arguments)]
fn better_cover(
    reading: &Reading,
    it: &Items,
    rows: &[u32],
    caps: &[u32],
    cands: &[Cand],
    hold_start: &[u32],
    holders: &[u32],
    covered_by: &[u32],
    ask: &mut Ask,
    m: &mut Meter,
    stop: &AtomicBool,
    stats: &mut Stats,
) -> Option<Option<Vec<u32>>> {
    let holders_of = |d: u32| &holders[hold_start[d as usize] as usize..hold_start[d as usize + 1] as usize];
    // what the rows want, and whether they share a literal (then their wants
    // do not add up)
    let held: u64 = rows.iter().map(|&ci| reading.found[ci as usize].lits.len() as u64).sum();
    if !m.pay(2 * held) {
        return None;
    }
    ask.stamp += 1;
    let stamp = ask.stamp;
    let mut want = 0i64;
    let mut u: Vec<u32> = Vec::with_capacity(held as usize);
    for &ci in rows {
        let c = &reading.found[ci as usize];
        want += c.need as i64;
        for &l in &c.lits {
            let d = it.of(l);
            if ask.mark[d as usize] == stamp {
                stats.shared += 1;
                return Some(None);
            }
            ask.mark[d as usize] = stamp;
            u.push(d);
        }
    }
    // the candidates that hold two or more of these items, and the items they hold
    let mut incid = 0u64;
    for &d in &u {
        incid += holders_of(d).len() as u64;
    }
    if !m.pay(3 * incid + u.len() as u64) {
        return None;
    }
    let mut touched: Vec<u32> = Vec::new();
    for &d in &u {
        for &k in holders_of(d) {
            if ask.inu[k as usize] == 0 {
                touched.push(k);
            }
            ask.inu[k as usize] += 1;
        }
    }
    let fam: Vec<u32> = {
        let mut v: Vec<u32> = touched.iter().copied().filter(|&k| ask.inu[k as usize] >= 2).collect();
        v.sort_unstable();
        v
    };
    // the items some candidate of the family holds; the others count one each
    let in_fam = |k: u32, ask: &Ask| ask.inu[k as usize] >= 2;
    let held_items: Vec<u32> = u.iter().copied().filter(|&d| holders_of(d).iter().any(|&k| in_fam(k, ask))).collect();
    let alone = (u.len() - held_items.len()) as i64;
    let uncovered = u.iter().filter(|&&d| covered_by[d as usize] == 0).count() as i64;
    let result = (|| {
        if (caps.len() as i64) + uncovered < want {
            stats.short += 1;
            return Some(None);
        }
        let b = want - 1 - alone;
        if b < 1 {
            stats.ruled_out += 1;
            return Some(None);
        }
        // an independent set of the family's graph: items no two of which share
        // a candidate. Each candidate holds one of them at most, so a cover needs
        // as many candidates as it has items
        let mut order: Vec<(u32, u32)> = held_items.iter().map(|&d| (holders_of(d).iter().filter(|&&k| in_fam(k, ask)).count() as u32, d)).collect();
        let log = 64 - (order.len() as u64).leading_zeros() as u64 + 1;
        if !m.pay(order.len() as u64 * log + 2 * incid) {
            return None;
        }
        order.sort_unstable();
        let mut hit: Vec<u32> = Vec::new();
        let mut set = 0i64;
        {
            // a candidate is hit when it holds an item of the set: inu's high bit
            const HIT: u32 = 1 << 31;
            for &(_, d) in &order {
                if holders_of(d).iter().any(|&k| in_fam(k, ask) && ask.inu[k as usize] & HIT != 0) {
                    continue;
                }
                set += 1;
                for &k in holders_of(d) {
                    if in_fam(k, ask) && ask.inu[k as usize] & HIT == 0 {
                        ask.inu[k as usize] |= HIT;
                        hit.push(k);
                    }
                }
            }
            for &k in &hit {
                ask.inu[k as usize] &= !HIT;
            }
        }
        if set > b {
            stats.ruled_out += 1;
            return Some(None);
        }
        let mm = fam.len() as i64;
        if mm <= b {
            // every candidate of the family together is such a cover
            stats.all += 1;
            return Some(Some(fam.clone()));
        }
        let cells = (mm as u64 - 1).saturating_mul(b as u64);
        if cells > MAX_COUNTER_CELLS {
            stats.big += 1;
            return Some(None);
        }
        stats.b = b as u64;
        stats.lower = set as u64;
        question(&fam, &held_items, b as usize, holders_of, ask, m, stop, stats).map(|found| {
            found.map(|mut c| {
                // the largest first: they take their items in the read
                c.sort_unstable_by_key(|&k| (std::cmp::Reverse(cands[k as usize].len), k));
                c
            })
        })
    })();
    for &k in &touched {
        ask.inu[k as usize] = 0;
    }
    result
}

/// The helper's question: B of the family's candidates that cover every item of
/// `held` (each held by one of the family). Variables 1..m are the candidates,
/// the rest a sequential counter for "at most B of them". A cover it finds is
/// checked before it is used.
#[allow(clippy::too_many_arguments)]
fn question<'h>(
    fam: &[u32],
    held: &[u32],
    b: usize,
    holders_of: impl Fn(u32) -> &'h [u32],
    ask: &Ask,
    m: &mut Meter,
    stop: &AtomicBool,
    stats: &mut Stats,
) -> Option<Option<Vec<u32>>> {
    let mm = fam.len();
    // the candidates' numbers in the question
    let var_of = |k: u32| -> i32 { (fam.binary_search(&k).expect("a candidate of the family") + 1) as i32 };
    let in_fam = |k: u32| ask.inu[k as usize] & !(1 << 31) >= 2;
    let mut clauses: Vec<i32> = Vec::new();
    let cover_lits: u64 = held.iter().map(|&d| holders_of(d).len() as u64 + 1).sum();
    let cells = (mm - 1) * b;
    let counter_lits = 3 + (mm as u64 - 1) * (10 * b as u64 + 4);
    let lits = cover_lits + counter_lits;
    let vars = mm + cells;
    // the formula, the helper's load and the check of its model, paid first
    let check = lits + vars as u64;
    if !m.own(2 * lits + vars as u64 + check) {
        stats.not_asked += 1;
        return Some(None);
    }
    if !crate::room::try_make_room(&mut clauses, lits as usize) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    for &d in held {
        for &k in holders_of(d) {
            if in_fam(k) {
                clauses.push(var_of(k));
            }
        }
        clauses.push(0);
    }
    at_most(mm, b, &mut clauses);
    if !crate::room::helper(vars as u64, clauses.len() as u64) {
        m.ended = true;
        m.no_room = true;
        return None;
    }
    let mut sub = Box::new(crate::internal::init());
    for &(name, value) in HELPER {
        crate::internal::set_option(&mut sub, name, value);
    }
    // what is left of the choice's own limit, at most a quarter of that limit
    // for one question, and at most half of what is left of the card build's
    // budget: the networks' Cards come after it
    let left = m.own_ticks.saturating_sub(m.own_work).min(m.own_ticks / 4).min(m.build_limit.saturating_sub(m.work) / 2);
    crate::internal::set_ticks_limit(&mut sub, left);
    sub.parent_stop = stop as *const AtomicBool as usize;
    sub.parent_ticks_base = m.work;
    sub.parent_ticks = &mut *m.clock as *mut u64 as usize;
    for &l in &clauses {
        crate::internal::add(&mut sub, l);
    }
    stats.questions += 1;
    let res = crate::internal::solve(&mut sub);
    let spent = sub.statistics.work_clock();
    m.work = m.work.saturating_add(spent);
    m.own_work += spent;
    *m.clock = m.work;
    let answer = match res {
        10 => {
            let chosen: Vec<u32> = (0..mm).filter(|&i| crate::internal::value(&mut sub, i as i32 + 1) > 0).map(|i| fam[i]).collect();
            // checked: B or fewer, and every item held by a chosen one
            let ok = chosen.len() <= b && held.iter().all(|&d| holders_of(d).iter().any(|k| chosen.binary_search(k).is_ok()));
            if ok {
                stats.found += 1;
                Some(chosen)
            } else {
                stats.unknown += 1;
                None
            }
        }
        20 => {
            stats.none += 1;
            None
        }
        _ => {
            stats.unknown += 1;
            None
        }
    };
    crate::internal::release(*sub);
    // the helper looks at its limit between propagations and can end a little
    // past it; a stop of the run or a "no" about memory ends the choice
    if (m.budget)(m.work) {
        m.ended = true;
        return None;
    }
    if m.own_work > m.own_ticks {
        m.cut = true;
    }
    Some(answer)
}

/// The sequential counter for "at most b of the variables 1..=n" over fresh
/// variables from n + 1, each clause ended by a 0 (Sinz 2005): r(i, j) says "at
/// least j of the first i".
fn at_most(n: usize, b: usize, out: &mut Vec<i32>) {
    debug_assert!(b >= 1 && b < n);
    let r = |i: usize, j: usize| -> i32 { (n + (i - 1) * b + j) as i32 };
    out.extend_from_slice(&[-1, r(1, 1), 0]);
    for j in 2..=b {
        out.extend_from_slice(&[-r(1, j), 0]);
    }
    for i in 2..n {
        let x = i as i32;
        out.extend_from_slice(&[-x, r(i, 1), 0]);
        out.extend_from_slice(&[-r(i - 1, 1), r(i, 1), 0]);
        for j in 2..=b {
            out.extend_from_slice(&[-x, -r(i - 1, j - 1), r(i, j), 0]);
            out.extend_from_slice(&[-r(i - 1, j), r(i, j), 0]);
        }
        out.extend_from_slice(&[-x, -r(i - 1, b), 0]);
    }
    out.extend_from_slice(&[-(n as i32), -r(n - 1, b), 0]);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pairs_of(edges: &[(i32, i32)]) -> Vec<(i32, i32, u32)> {
        let mut p = Vec::new();
        for (i, &(a, b)) in edges.iter().enumerate() {
            p.push((a, b, i as u32));
            p.push((b, a, i as u32));
        }
        p.sort_unstable();
        p.dedup_by_key(|x| (x.0, x.1));
        p
    }

    fn all_cliques(edges: &[(i32, i32)], nv: usize) -> Vec<Vec<i32>> {
        let pairs = pairs_of(edges);
        let nl = 2 * (nv + 1);
        // the items are the negations of the clause literals 1..=nv
        let mut it = Items { dense: vec![u32::MAX; nl], lit: Vec::new() };
        for v in 1..=nv as i32 {
            it.dense[lx(-v)] = it.lit.len() as u32;
            it.lit.push(-v);
        }
        let no = |_: u64| false;
        let mut clock = 0u64;
        let mut m = Meter { work: 0, own_ticks: u64::MAX, build_limit: u64::MAX, budget: &no, clock: &mut clock, ended: false, cut: false, no_room: false, own_work: 0 };
        let g = graph(&pairs, &it, &mut m).unwrap();
        let (found, starts, whole) = cliques(&g, &mut m).unwrap();
        assert!(whole);
        let mut out: Vec<Vec<i32>> = (0..starts.len() - 1)
            .map(|k| {
                let mut c: Vec<i32> = found[starts[k] as usize..starts[k + 1] as usize].iter().map(|&d| -it.lit[d as usize]).collect();
                c.sort_unstable();
                c
            })
            .collect();
        out.sort();
        out
    }

    /// Every maximal clique of two or more, by brute force over subsets.
    fn brute(edges: &[(i32, i32)], nv: usize) -> Vec<Vec<i32>> {
        let e: std::collections::HashSet<(i32, i32)> = edges.iter().flat_map(|&(a, b)| [(a, b), (b, a)]).collect();
        let vs: Vec<i32> = (1..=nv as i32).collect();
        let clique = |s: &[i32]| s.iter().enumerate().all(|(i, &a)| s[i + 1..].iter().all(|&b| e.contains(&(a, b))));
        let mut all: Vec<Vec<i32>> = Vec::new();
        for mask in 1u32..(1 << nv) {
            let s: Vec<i32> = vs.iter().copied().filter(|&v| mask >> (v - 1) & 1 != 0).collect();
            if s.len() >= 2 && clique(&s) {
                all.push(s);
            }
        }
        let maximal: Vec<Vec<i32>> = all.iter().filter(|s| !all.iter().any(|t| t.len() > s.len() && s.iter().all(|x| t.contains(x)))).cloned().collect();
        let mut m = maximal;
        m.sort();
        m
    }

    #[test]
    fn the_maximal_cliques_of_small_graphs() {
        // two triangles and an edge between them (the toy of the bead)
        let toy = [(1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (3, 4)];
        assert_eq!(all_cliques(&toy, 6), vec![vec![1, 2, 3], vec![3, 4], vec![4, 5, 6]]);
        // a five-cycle: its edges
        let c5 = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)];
        assert_eq!(all_cliques(&c5, 5), brute(&c5, 5));
        // K4 less an edge, and a vertex joined to all
        let k = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (5, 1), (5, 2), (5, 3), (5, 4)];
        assert_eq!(all_cliques(&k, 5), brute(&k, 5));
        // random graphs on 9 vertices against brute force
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..200 {
            let mut edges = Vec::new();
            for a in 1..=9 {
                for b in a + 1..=9 {
                    s ^= s << 13;
                    s ^= s >> 7;
                    s ^= s << 17;
                    if s % 100 < 45 {
                        edges.push((a, b));
                    }
                }
            }
            if edges.is_empty() {
                continue;
            }
            assert_eq!(all_cliques(&edges, 9), brute(&edges, 9), "{:?}", edges);
        }
    }

    #[test]
    fn the_counter_allows_b_and_no_more() {
        // every assignment of 1..=n against the clauses: a model with the counter
        // exists exactly when at most b are true
        for n in 2..=6usize {
            for b in 1..n {
                let mut cl = Vec::new();
                at_most(n, b, &mut cl);
                let vars = n + (n - 1) * b;
                let clauses: Vec<Vec<i32>> = cl.split(|&l| l == 0).filter(|c| !c.is_empty()).map(|c| c.to_vec()).collect();
                for mask in 0u32..(1 << n) {
                    let trues = mask.count_ones() as usize;
                    // the counter's variables are determined by unit propagation
                    // from below; search them all for a model
                    let aux = vars - n;
                    let mut sat = false;
                    for amask in 0u64..(1u64 << aux) {
                        let val = |l: i32| -> bool {
                            let v = l.unsigned_abs() as usize;
                            let t = if v <= n { mask >> (v - 1) & 1 != 0 } else { amask >> (v - n - 1) & 1 != 0 };
                            t == (l > 0)
                        };
                        if clauses.iter().all(|c| c.iter().any(|&l| val(l))) {
                            sat = true;
                            break;
                        }
                    }
                    assert_eq!(sat, trues <= b, "n {} b {} mask {:b}", n, b, mask);
                }
            }
        }
    }

    #[test]
    fn the_readers_at_most_one_constraints_are_caps_with_bit_two() {
        // "at least 3 of x1..x6" is the row; "at least 2 of ~x1, ~x2, ~x3" and "at
        // least 2 of ~x4, ~x5, ~x6" say at most one of x1..x3 and of x4..x6. No
        // pair clause and no grid: only the reader's constraints can be caps
        use crate::cardread::{Form, Found, Reading};
        let found = vec![
            Found { lits: vec![1, 2, 3, 4, 5, 6], need: 3, form: Form::Sinz },
            Found { lits: vec![-1, -2, -3], need: 2, form: Form::Sinz },
            Found { lits: vec![-4, -5, -6], need: 2, form: Form::Sinz },
        ];
        let mut reading = Reading::default();
        reading.found = found;
        let f = Formula { lits: Vec::new(), start: vec![0], taut: Vec::new(), dup: Vec::new(), vars: 6 };
        let nl = 2 * 7;
        let mut item = vec![false; nl];
        for c in &reading.found {
            for &l in &c.lits {
                item[lx(l)] = true;
            }
        }
        let stop = AtomicBool::new(false);
        let no = |_: u64| false;
        for (bits, caps) in [(1, 0usize), (2, 2), (3, 2)] {
            let mut clock = 0u64;
            let mut stats = Stats::default();
            let (work, nets) = choose(&f, &reading, &[], &item, &[0, 1, 2], &[], &[], bits, 1_000_000, u64::MAX, 0, u64::MAX, &no, &mut clock, &stop, &mut stats);
            let nets = nets.expect("no limit was reached");
            assert_eq!(work, clock, "the clock holds the choice's work");
            if caps == 0 {
                assert!(nets.is_empty());
                continue;
            }
            assert_eq!(nets.len(), 1, "bits {}", bits);
            assert_eq!(nets[0].rows, vec![0]);
            let counts: Vec<u32> = nets[0].caps.iter().map(|c| if let Cap::Count(ci) = c { *ci } else { panic!("a cap that is no count") }).collect();
            assert_eq!(counts.len(), caps);
            assert!(counts.contains(&1) && counts.contains(&2));
            assert_eq!((stats.amo, stats.amo_caps), (2, 2));
        }
    }

    #[test]
    fn a_column_across_the_pieces_of_a_cut_clique_stays_a_candidate() {
        // review round 2: the 65 literals y_a = a + 130 exclude each other
        // pairwise, so they are one maximal clique of the pair graph, cut into
        // pieces of 64 and 1 (the check's largest clique); the grid reader reads
        // the rows (a v a+65 v y_a) with the y_a as a column of 65. "At least 2
        // of the y" is then short against that column alone, and the column may
        // not be dropped as lying in a maximal clique
        let n = 65i32;
        let y = |a: i32| a + 2 * n;
        let mut lits = Vec::new();
        for a in 1..=n {
            lits.extend_from_slice(&[a, a + n, y(a), 0]);
        }
        // the three groups of the rows' literals exclude each other pairwise: a
        // grid of 65 rows and three columns of 65
        for k in 0..3 {
            for a in 1..=n {
                for b in a + 1..=n {
                    lits.extend_from_slice(&[-(a + k * n), -(b + k * n), 0]);
                }
            }
        }
        let f = crate::structure::build_formula(&lits, 3 * n);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let grids = crate::gridread::read(&f, u64::MAX, &mut ticks, &stop);
        use crate::cardread::{Form, Found, Reading};
        let mut reading = Reading::default();
        reading.found = vec![Found { lits: (1..=n).map(y).collect(), need: 2, form: Form::Sinz }];
        let nl = 2 * (3 * n as usize + 1);
        let mut item = vec![false; nl];
        for &l in &reading.found[0].lits {
            item[lx(l)] = true;
        }
        // the grid columns with two or more items, and the pair clauses over items
        let mut cols = Vec::new();
        for (gi, g) in grids.iter().enumerate() {
            for (ci, c) in g.cols.iter().enumerate() {
                let held = c.lits.iter().filter(|&&l| item[lx(l)]).count() as u32;
                if held >= 2 {
                    cols.push((held, 0u8, gi as u32, ci as u32));
                }
            }
        }
        assert!(cols.iter().any(|c| c.0 == n as u32), "the grid reader reads the column of 65: {:?}", cols);
        let mut pairs = Vec::new();
        for i in 0..f.len() {
            let c = f.clause(i);
            if c.len() == 2 && item[lx(-c[0])] && item[lx(-c[1])] {
                pairs.push((c[0], c[1], i as u32));
                pairs.push((c[1], c[0], i as u32));
            }
        }
        pairs.sort_unstable();
        pairs.dedup_by_key(|p| (p.0, p.1));
        let no = |_: u64| false;
        let mut clock = 0u64;
        let mut stats = Stats::default();
        let (_, nets) = choose(&f, &reading, &grids, &item, &[0], &cols, &pairs, 1, u64::MAX / 4, u64::MAX, 0, u64::MAX, &no, &mut clock, &stop, &mut stats);
        let nets = nets.expect("no limit was reached");
        assert_eq!((stats.cliques, stats.complete), (1, 1), "{:?}", stats);
        assert_eq!(nets.len(), 1);
        // one cap that holds all 65: the column
        assert_eq!(nets[0].caps.len(), 1, "{:?}", stats);
        assert!(matches!(nets[0].caps[0], Cap::Col(..)), "{:?}", stats);
    }

    #[test]
    fn a_meter_pays_before_and_ends_at_its_limits() {
        let budget = |w: u64| w > 100;
        let mut clock = 0u64;
        let mut m = Meter { work: 10, own_ticks: 40, build_limit: 100, budget: &budget, clock: &mut clock, ended: false, cut: false, no_room: false, own_work: 0 };
        assert!(m.own(40));
        assert_eq!((m.work, m.own_work), (50, 40));
        assert!(!m.own(1));
        assert!(m.cut && !m.ended);
        assert!(m.pay(50));
        assert!(!m.pay(1));
        assert!(m.ended);
        assert_eq!(m.work, 100);
        assert_eq!(clock, 100);
    }
}
