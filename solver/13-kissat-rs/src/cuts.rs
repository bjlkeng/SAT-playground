//! Not in kissat. Cutting-planes conflict analysis over recovered
//! cardinality constraints (epic SAT-playground-d96.31, the owner's request
//! of 2026-12-09; option `cuts`, off by default).
//!
//! A cardinality constraint says "at least `need` of these literals are
//! true". A clause is need = 1; "at most one of x1..xn" is "at least n - 1
//! of their negations". The readers of the structure pass recover such
//! constraints from the CNF (src/cardread.rs, src/gridread.rs). Conflict
//! analysis by resolution turns two clauses into a clause. Conflict
//! analysis by cutting planes adds two linear inequalities and can end
//! with a cardinality constraint that no single clause says: three
//! pigeons and two holes are refuted by adding five constraints, where
//! resolution needs a number of clauses that grows exponentially with the
//! pigeons. A pseudo-Boolean solver that learns this way (Exact) finds the
//! models of six timetable formulas at every seed where this solver finds
//! them at some (solver README, "Count notes").
//!
//! What the engine does, as a second analysis beside kissat's own:
//!
//! - **Holds** the recovered constraints and the ones it learns. "At least
//!   `need` of these" watches need + 1 of its literals (a clause's two
//!   watches are the case need = 1): while they are all not false the
//!   constraint can force nothing. After clause propagation reached a
//!   fixpoint the engine reads the new part of the trail; a watched literal
//!   that became false gives its place to another literal that is not
//!   false, and when there is none the constraint is looked at. Nothing is
//!   undone on a backtrack. A constraint whose false
//!   literals leave exactly `need` others forces those others: an
//!   unassigned one is assigned with the constraint as its reason (no
//!   clause yet), and one that a clause assigned after the constraint's
//!   last false literal gets the constraint as an *alternative reason*.
//!   The CNF keeps its encoding of every recovered constraint, and clause
//!   propagation comes first, so without the alternative reasons every
//!   propagation would be explained by a clause and the analysis below
//!   would only ever resolve clauses.
//! - **Explains**: when kissat's analysis asks for the reason of a literal
//!   the engine assigned, the constraint's false literals and that literal
//!   become a redundant clause (as the parity engine does, src/gauss.rs).
//! - **Learns**: at a conflict in which a constraint of its own took part,
//!   it runs generalized resolution (Hooker; the form of RoundingSat,
//!   Elffers and Nordström 2018). The conflict constraint C has negative
//!   slack: its non-false literals cannot reach its right-hand side. Going
//!   back along the trail on the conflict level, a literal l whose negation
//!   is in C with coefficient c is removed by adding c times the reason of
//!   l (its alternative reason first), where l has coefficient one; l and
//!   its negation cancel into a constant. The sum still has negative slack
//!   once l is unassigned, because the reason had slack zero before l. It
//!   stops when one false literal of the conflict level is left. The
//!   result is reduced to the strongest cardinality constraint it implies
//!   (the fewest largest coefficients that reach the right-hand side give
//!   `need`; small coefficients are weakened away while that does not
//!   change). A result with need >= 2 is kept; a clause is dropped, since
//!   kissat's own analysis learns a clause from the same conflict.
//!
//! kissat's analysis, its learned clause and its backjump are untouched: a
//! run with the engine is the run without it until a learned constraint
//! first forces a literal or is violated.
//!
//! Soundness rests on one fact: every constraint held is implied by the
//! formula, and a sum of implied constraints with positive multipliers, a
//! weakening by a literal's bound, and a rounded division are implied too.
//! Which reason is picked, and whether it really had slack zero, decides
//! only whether the result is useful.
//!
//! The solver's own simplification is not restrained: no variable is
//! frozen. After inprocessing the engine rebuilds its constraints from
//! their external literals: a literal of an eliminated or substituted
//! variable is weakened away (it may be true: `need` drops by one), a
//! fixed one is removed. A renumbering of the variables (compaction) is
//! followed.
//!
//! **No proof is written yet** (stage 3, bead SAT-playground-d96.31.3): a
//! learned constraint depends on learned clauses, which the structure
//! pass's VeriPB stream does not hold. So the engine attaches only in a
//! run that writes no proof.
//!
//! With `cuts=0` nothing here runs and the solver is the one before.

use crate::internal::{Solver, DECISION_REASON};
use crate::literal::{idx, negated, not};
use crate::propsearch::Conflict;

const INVALID: u32 = u32::MAX;

/// A constraint as the engine keeps it across inprocessing: external
/// literals, which neither elimination nor renumbering changes.
struct Master {
    lits: Vec<i32>,
    need: i32,
    learned: bool,
    /// The conflict count when it last forced, was violated or was a reason.
    used: u64,
}

/// A constraint in the search: internal literals `lits[start..start + len]`.
struct Con {
    start: u32,
    len: u32,
    need: u32,
    /// Where the search for a literal to watch goes on (an offset in the
    /// constraint, past the watched ones).
    next: u32,
    /// In `check`.
    queued: bool,
    master: u32,
}

#[derive(Default, Clone, Copy)]
pub struct Stats {
    /// Recovered constraints taken from the readers.
    pub recovered: u64,
    /// Conflicts analysed a second time.
    pub analyses: u64,
    /// Of them: no constraint of the engine took part.
    pub clausal: u64,
    /// The result was a clause.
    pub clauses: u64,
    /// The result was a cardinality constraint with need >= 2 ...
    pub cards: u64,
    /// ... and was kept (not a duplicate, not too long).
    pub kept: u64,
    pub duplicates: u64,
    pub too_long: u64,
    /// The analysis was given up: coefficients too large or too many steps.
    pub aborted: u64,
    /// Literals the engine assigned.
    pub propagations: u64,
    /// Of them by a learned constraint.
    pub learned_propagations: u64,
    /// Constraints found violated and handed to kissat as the conflict.
    pub conflicts: u64,
    pub learned_conflicts: u64,
    /// Alternative reasons recorded.
    pub alternatives: u64,
    /// A conflict clause of kissat's that a violated constraint replaced as
    /// the start of the analysis.
    pub lifted: u64,
    /// Reasons made into clauses.
    pub materialized: u64,
    /// Units learned at the root.
    pub units: u64,
    /// Learned constraints dropped to keep the store small.
    pub dropped: u64,
    /// Constraints lost to elimination (weakened to a clause or less).
    pub weakened_away: u64,
    /// Constraints not kept because the memory guard had no room for them.
    pub no_room: u64,
    pub rebuilds: u64,
    pub literals_summed: u64,
    pub steps: u64,
}

/// Where a constraint added in the analysis comes from, for the proof.
#[derive(Clone)]
pub enum Src {
    /// A constraint of the engine (its index among the masters).
    Con(u32),
    /// A clause the solver holds, as external literals.
    Clause(Vec<i32>),
}

/// A literal fixed at the root that an added constraint held: (the
/// external literal, its multiplier, it is true). The sum leaves it out;
/// the proof takes it out with its unit clause (false) or weakens it (true).
pub type Fix = (i32, i64, bool);

/// One resolution step of an analysis: `mult` times `src` was added.
#[derive(Clone)]
pub struct StepLog {
    pub src: Src,
    pub mult: i64,
    pub fixes: Vec<Fix>,
}

/// The derivation of one learned constraint (or of a sum without a
/// solution), for a proof written afterwards (src/structplanes.rs): the
/// conflict constraint, the steps in order with a saturation after each,
/// then the reduction to a cardinality constraint: the terms weakened
/// away, the largest coefficients lowered to the divisor, the division.
#[derive(Clone, Default)]
pub struct Entry {
    /// How many lines the solver's proof had when the constraint joined the
    /// store: it is derived before the next one.
    pub at: usize,
    pub start: Option<Src>,
    pub start_fixes: Vec<Fix>,
    pub steps: Vec<StepLog>,
    /// (coefficient, external literal) of each term weakened away.
    pub drops: Vec<(i64, i32)>,
    /// (amount, external literal): a coefficient lowered by that amount.
    pub lowered: Vec<(i64, i32)>,
    pub divisor: i64,
    /// The master it became; INVALID for a sum without a solution.
    pub master: u32,
    /// The result, as it is kept: at least `need` of `lits`.
    pub lits: Vec<i32>,
    pub need: i32,
}

#[derive(Default)]
pub struct State {
    pub on: bool,
    /// With a log the engine records how each learned constraint was derived
    /// (a helper solver of the pass src/structplanes.rs, whose proof is
    /// written from the log), keeps its masters as they were given, and
    /// attaches although the solver has a proof.
    pub log: Option<Vec<Entry>>,
    /// The derivation being recorded, the root literals of the constraint
    /// being added, and the derivation of the pending constraint.
    cur: Entry,
    cur_ok: bool,
    fixes: Vec<Fix>,
    pending_entry: Option<Entry>,
    /// Set around inprocessing: the engine neither reads the trail nor
    /// propagates; `resync` rebuilds it afterwards.
    pub suspended: bool,
    masters: Vec<Master>,
    cons: Vec<Con>,
    lits: Vec<u32>,
    /// Per position of `lits`: the external literal.
    ext: Vec<i32>,
    /// Per internal literal: the constraints watching it. A constraint
    /// watches its first need + 1 literals.
    watch: Vec<Vec<u32>>,
    /// Per variable: a constraint that forces its value from literals
    /// earlier on the trail, where the solver's own reason is a clause.
    alt: Vec<u32>,
    pub cursor: usize,
    /// Constraints to look at: at or past the point of forcing.
    check: Vec<u32>,
    /// Assigned variables whose reason, or alternative reason, is a
    /// constraint of the engine. Zero: no conflict can involve the engine.
    natives: u64,
    /// The constraint behind the conflict the engine handed to kissat.
    from_engine: u32,
    /// A violated constraint found while catching up on kissat's conflict.
    lifted: u32,
    // the analysis
    coef: Vec<i64>,
    vars: Vec<u32>,
    in_vars: Vec<bool>,
    pending: Option<(Vec<u32>, u32)>,
    refuted: bool,
    /// Hashes of the constraints kept, so that one is not kept twice.
    known: crate::fixedhash::HashSet<u64>,
    /// A test hook (SAT_CUTS_MODEL names a file with a model of the input,
    /// one literal a token): every learned constraint over input variables
    /// is checked against it, and a constraint the model breaks ends the
    /// run. Empty without the hook.
    model: Vec<i8>,
    /// Sums over the kept constraints, for the report.
    kept_literals: u64,
    kept_need: u64,
    work: u64,
    /// Work charged since the engine's limits were last looked at.
    unchecked: u64,
    /// The store could not grow (src/room.rs) in a helper, whose log must
    /// stay whole: nothing more is learned there. (In the main search the
    /// engine stops for the run instead and gives its memory back.)
    full: bool,
    /// How many constraints it held when it stopped, for the report.
    held_at_stop: u64,
    pub s: Stats,
}

/// The recovered constraints, from the structure pass's readers: every
/// count with need >= 2, and every column of a grid (literals of which at
/// most one is true) with three or more literals.
pub fn take(solver: &mut Solver, reading: &crate::cardread::Reading, grids: &[crate::gridread::Grid]) {
    if solver.cuts.log.is_some() {
        return;
    }
    let g = &mut solver.cuts;
    let mut seen: crate::fixedhash::HashSet<u64> = crate::fixedhash::HashSet::default();
    let mut push = |g: &mut State, lits: Vec<i32>, need: i32| {
        if need < 2 || (need as usize) > lits.len() {
            return;
        }
        let h = hash_ext(&lits, need);
        if !seen.insert(h) {
            return;
        }
        g.masters.push(Master { lits, need, learned: false, used: 0 });
    };
    for c in &reading.found {
        push(g, c.lits.clone(), c.need);
    }
    for grid in grids {
        for col in &grid.cols {
            if col.lits.len() >= 3 {
                let lits: Vec<i32> = col.lits.iter().map(|&l| -l).collect();
                let need = lits.len() as i32 - 1;
                push(g, lits, need);
            }
        }
    }
    g.s.recovered = g.masters.len() as u64;
}

/// The test hook's check: does the model satisfy "at least `need` of
/// `lits`"? A constraint with a variable the model does not have (one the
/// solver made) is not checked.
fn holds(model: &[i8], lits: &[i32], need: i32) -> bool {
    let mut t = 0i32;
    for &l in lits {
        let v = l.unsigned_abs() as usize;
        if v >= model.len() || model[v] == 0 {
            return true;
        }
        if (model[v] > 0) == (l > 0) {
            t += 1;
        }
    }
    t >= need
}

/// Constraints for a helper solver (src/structplanes.rs): "at least `need`
/// of `lits`" each, in the order given (a master's index is its place in
/// that list), with the log on.
pub fn give(solver: &mut Solver, constraints: &[(Vec<i32>, i32)]) {
    let g = &mut solver.cuts;
    g.masters.clear();
    for (lits, need) in constraints {
        g.masters.push(Master { lits: lits.clone(), need: *need, learned: false, used: 0 });
    }
    g.s.recovered = g.masters.len() as u64;
    g.log = Some(Vec::new());
}

/// The log of a helper's run, and how many masters were given.
pub fn take_log(solver: &mut Solver) -> Vec<Entry> {
    solver.cuts.log.take().unwrap_or_default()
}

#[inline]
fn ext_of(solver: &Solver, lit: u32) -> i32 {
    let e = solver.export_.get(idx(lit) as usize).copied().unwrap_or(0);
    if negated(lit) != 0 {
        -e.abs()
    } else {
        e.abs()
    }
}

fn hash_ext(lits: &[i32], need: i32) -> u64 {
    let mut sorted: Vec<i32> = lits.to_vec();
    sorted.sort_unstable();
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15 ^ (need as u64);
    for &l in &sorted {
        h ^= l as u32 as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        h ^= h >> 29;
    }
    h
}

/// Before the search: the engine is on when there is something to hold and
/// the run writes no proof (see the head of this file).
pub fn build(solver: &mut Solver) -> bool {
    let consistent = attach(solver);
    charge(solver);
    consistent
}

fn attach(solver: &mut Solver) -> bool {
    solver.cuts.on = false;
    solver.cuts.from_engine = INVALID;
    solver.cuts.lifted = INVALID;
    if solver.options.cuts == 0 || solver.cuts.masters.is_empty() {
        solver.cuts.masters = Vec::new();
        return true;
    }
    if solver.proof.is_some() && solver.cuts.log.is_none() {
        crate::print::message(solver, "cutting-planes engine: not attached, the run writes a proof".to_string());
        solver.cuts.masters = Vec::new();
        return true;
    }
    if !tables_fit(solver) {
        crate::print::message(solver, "cutting-planes engine: not attached, no room for its tables".to_string());
        solver.cuts.masters = Vec::new();
        solver.cuts.s.no_room += 1;
        return true;
    }
    solver.cuts.on = true;
    crate::print::message(
        solver,
        format_args!("cutting-planes engine: {} recovered cardinality constraints", solver.cuts.masters.len()),
    );
    if let Some(path) = std::env::var_os("SAT_CUTS_MODEL") {
        match std::fs::read_to_string(&path) {
            Ok(text) => {
                let mut model: Vec<i8> = Vec::new();
                for tok in text.split_whitespace() {
                    if let Ok(l) = tok.parse::<i64>() {
                        let v = l.unsigned_abs() as usize;
                        if v == 0 {
                            continue;
                        }
                        if model.len() <= v {
                            model.resize(v + 1, 0);
                        }
                        model[v] = if l > 0 { 1 } else { -1 };
                    }
                }
                let mut broken = 0u64;
                for m in &solver.cuts.masters {
                    if !holds(&model, &m.lits, m.need) {
                        broken += 1;
                    }
                }
                println!("c cuts model check: {} values, {} of {} recovered constraints broken", model.iter().filter(|&&x| x != 0).count(), broken, solver.cuts.masters.len());
                solver.cuts.model = model;
            }
            Err(e) => println!("c cuts model check: cannot read the model: {}", e),
        }
    }
    rebuild(solver);
    settle_root(solver)
}

/// Is there room (src/room.rs) for the tables of a rebuild: per variable
/// the two watch lists, the alternative reason, the analysis's coefficient
/// and mark; per literal of a constraint the working copy and its external
/// literal; per constraint its record and a watch entry for need + 1
/// literals?
fn tables_fit(solver: &Solver) -> bool {
    let vars = solver.vars as u64;
    let lits: u64 = solver.cuts.masters.iter().map(|m| m.lits.len() as u64).sum();
    let bytes = vars * (2 * 24 + 4 + 8 + 1) + lits * (4 + 4 + 8) + solver.cuts.masters.len() as u64 * 64;
    has_room(bytes)
}

/// The engine is optional, and the search around it must not die for it:
/// it takes memory only while a quarter of the limit stays free besides
/// (src/room.rs keeps a sixteenth for everybody). Without a limit there is
/// always room.
fn has_room(bytes: u64) -> bool {
    match crate::room::limit() {
        Some(limit) => crate::room::ask(bytes.saturating_add(limit / 4)).is_ok(),
        None => true,
    }
}

/// The value of an external literal: 1, -1, 0 open, 2 no longer in the
/// solver (eliminated, substituted or never imported).
#[inline]
fn ext_value(solver: &Solver, e: i32) -> (i8, u32) {
    let ev = e.unsigned_abs() as usize;
    if ev >= solver.import_.len() {
        return (2, INVALID);
    }
    let imp = &solver.import_[ev];
    if !imp.imported || imp.eliminated {
        return (2, INVALID);
    }
    let lit = if e > 0 { imp.lit } else { imp.lit ^ 1 };
    let v = solver.values[lit as usize];
    if v == 0 && !solver.flags[idx(lit) as usize].active() {
        return (2, INVALID);
    }
    (v, lit)
}

/// The working copy from the masters, at level zero. A literal of a
/// variable the solver no longer has is weakened away; a fixed literal is
/// removed (a true one with one off `need`). A learned constraint that is
/// then a clause or less is dropped; the oldest learned ones go when the
/// store is over its size.
fn rebuild(solver: &mut Solver) {
    debug_assert!(solver.level == 0);
    solver.cuts.s.rebuilds += 1;
    if solver.cuts.log.is_some() {
        rebuild_logged(solver);
        return;
    }
    let masters = std::mem::take(&mut solver.cuts.masters);
    let mut kept: Vec<Master> = Vec::with_capacity(masters.len());
    // the store's size: the oldest learned constraints go first
    let limit = (solver.options.cutskeep as usize).saturating_mul(1000);
    let learned = masters.iter().filter(|m| m.learned).count();
    let mut cut_used = 0u64;
    if learned > limit {
        let mut used: Vec<u64> = masters.iter().filter(|m| m.learned).map(|m| m.used).collect();
        used.sort_unstable();
        // keep the newer half of the limit
        cut_used = used[learned - limit / 2];
    }
    solver.cuts.known.clear();
    let mut work = 0u64;
    for mut m in masters {
        work += m.lits.len() as u64;
        if m.learned && m.used < cut_used {
            solver.cuts.s.dropped += 1;
            continue;
        }
        let mut need = m.need;
        let mut lits: Vec<i32> = Vec::with_capacity(m.lits.len());
        for &e in &m.lits {
            match ext_value(solver, e).0 {
                2 | 1 => need -= 1,
                -1 => {}
                _ => lits.push(e),
            }
        }
        if need < 2 {
            // satisfied for good, or a clause: unit propagation has it
            if need != m.need || lits.len() != m.lits.len() {
                solver.cuts.s.weakened_away += 1;
            }
            // need > len cannot hold here (the root would be a conflict), and
            // need <= 1 says no more than a clause the search has or can learn
            if need >= 1 && need as usize > lits.len() {
                // every literal false at the root and one more wanted: kept so
                // that `settle_root` sees the contradiction
                m.lits = lits;
                m.need = need;
                kept.push(m);
            }
            continue;
        }
        m.lits = lits;
        m.need = need;
        if !solver.cuts.known.insert(hash_ext(&m.lits, m.need)) {
            solver.cuts.s.duplicates += 1;
            continue;
        }
        kept.push(m);
    }
    let vars = solver.vars as usize;
    let g = &mut solver.cuts;
    g.cons.clear();
    g.lits.clear();
    g.ext.clear();
    g.watch.clear();
    g.watch.resize_with(2 * vars, Vec::new);
    g.alt.clear();
    g.alt.resize(vars, INVALID);
    g.coef.clear();
    g.coef.resize(vars, 0);
    g.in_vars.clear();
    g.in_vars.resize(vars, false);
    g.vars.clear();
    g.check.clear();
    g.natives = 0;
    g.from_engine = INVALID;
    g.lifted = INVALID;
    g.pending = None;
    g.masters = kept;
    g.full = false;
    for mi in 0..solver.cuts.masters.len() {
        let start = solver.cuts.lits.len() as u32;
        let n = solver.cuts.masters[mi].lits.len();
        for j in 0..n {
            let e = solver.cuts.masters[mi].lits[j];
            let (_, lit) = ext_value(solver, e);
            debug_assert!(lit != INVALID);
            solver.cuts.lits.push(lit);
            solver.cuts.ext.push(e);
        }
        let c = solver.cuts.cons.len() as u32;
        let need = solver.cuts.masters[mi].need as u32;
        for j in 0..(need as usize + 1).min(n) {
            let lit = solver.cuts.lits[start as usize + j];
            solver.cuts.watch[lit as usize].push(c);
        }
        let queued = need as usize >= n;
        solver.cuts.cons.push(Con { start, len: n as u32, need, next: 0, queued, master: mi as u32 });
        if queued {
            solver.cuts.check.push(c);
        }
        work += n as u64;
    }
    // every literal left is unassigned: nothing of the trail is to be read
    solver.cuts.cursor = solver.trail.len();
    solver.cuts.work += work;
    charge(solver);
}

/// The working copy with a log: every master as it was given or learned,
/// since the proof's constraints are those. A literal fixed at the root
/// stays in its constraint (it is false or true like any assigned
/// literal). A master with a variable the solver no longer has gets no
/// working copy (a helper runs without elimination, so there is none).
fn rebuild_logged(solver: &mut Solver) {
    let vars = solver.vars as usize;
    let g = &mut solver.cuts;
    g.cons.clear();
    g.lits.clear();
    g.ext.clear();
    g.watch.clear();
    g.watch.resize_with(2 * vars, Vec::new);
    g.alt.clear();
    g.alt.resize(vars, INVALID);
    g.coef.clear();
    g.coef.resize(vars, 0);
    g.in_vars.clear();
    g.in_vars.resize(vars, false);
    g.vars.clear();
    g.check.clear();
    g.natives = 0;
    g.from_engine = INVALID;
    g.lifted = INVALID;
    g.pending = None;
    g.pending_entry = None;
    g.known.clear();
    let mut work = 0u64;
    for mi in 0..solver.cuts.masters.len() {
        let n = solver.cuts.masters[mi].lits.len();
        let need = solver.cuts.masters[mi].need;
        work += n as u64;
        let h = hash_ext(&solver.cuts.masters[mi].lits, need);
        solver.cuts.known.insert(h);
        if need < 1 || (0..n).any(|j| ext_value(solver, solver.cuts.masters[mi].lits[j]).0 == 2) {
            continue;
        }
        let start = solver.cuts.lits.len() as u32;
        for j in 0..n {
            let e = solver.cuts.masters[mi].lits[j];
            let (_, lit) = ext_value(solver, e);
            solver.cuts.lits.push(lit);
            solver.cuts.ext.push(e);
        }
        let c = solver.cuts.cons.len() as u32;
        for j in 0..(need as usize + 1).min(n) {
            let lit = solver.cuts.lits[start as usize + j];
            solver.cuts.watch[lit as usize].push(c);
        }
        // looked at once: a literal fixed at the root may be among the watched
        solver.cuts.cons.push(Con { start, len: n as u32, need: need as u32, next: 0, queued: true, master: mi as u32 });
        solver.cuts.check.push(c);
    }
    solver.cuts.cursor = solver.trail.len();
    solver.cuts.work += work;
    charge(solver);
}

/// What the constraints say at level zero right after a rebuild: units,
/// or a contradiction. False when the formula is refuted.
fn settle_root(solver: &mut Solver) -> bool {
    debug_assert!(solver.level == 0);
    if let Some(_conflict) = propagate(solver) {
        if !solver.inconsistent {
            solver.inconsistent = true;
            if solver.proof.is_some() {
                crate::proof::add_empty_to_proof(solver);
            }
        }
        return false;
    }
    !solver.inconsistent
}

/// After inprocessing (at level zero): the variables the solver still has
/// may have changed, and units were assigned without the engine.
pub fn resync(solver: &mut Solver) {
    if !solver.cuts.on || solver.inconsistent {
        return;
    }
    if !tables_fit(solver) {
        // at level zero no assignment has a constraint as its reason
        solver.cuts.s.no_room += 1;
        stop(solver, "no room for its tables after inprocessing");
        return;
    }
    rebuild(solver);
    let _ = settle_root(solver);
    charge(solver);
}

/// The engine's work so far goes on the solver's clocks. **Every hook the
/// solver calls ends with this, on every one of its exits** (the hooks
/// that have several are a wrapper around their body): a run can end
/// right after any of them, and what is still pending then is work the
/// run did and does not report (`pending` in the report line; the tests
/// and the fuzzer fail on a value other than 0).
fn charge(solver: &mut Solver) {
    let work = std::mem::take(&mut solver.cuts.work);
    solver.statistics.cuts_ticks += work;
    solver.statistics.ticks += work;
    solver.cuts.unchecked += work;
}

/// The engine's work limit (option cutseffort, per mille of the search
/// ticks, with a start allowance): past it the engine stops for the run.
/// What it learned stays true, and every literal it assigned gets its
/// clause first.
fn over_limit(solver: &mut Solver) -> bool {
    charge(solver);
    let effort = solver.options.cutseffort as u64;
    let over_effort = effort != 0 && solver.statistics.cuts_ticks > (solver.statistics.search_ticks / 1000).saturating_mul(effort).saturating_add(20_000_000);
    let over_run = solver.limited.ticks && solver.statistics.work_clock() >= solver.limits.ticks;
    if !(over_effort || over_run || solver.termination.flagged.load(std::sync::atomic::Ordering::Relaxed)) {
        return false;
    }
    stop(solver, if over_effort { "its work is over cutseffort" } else { "the work limit or a termination request" });
    true
}

fn stop(solver: &mut Solver, why: &str) {
    // off first: a reason made into a clause below is no alternative reason
    solver.cuts.on = false;
    for i in 0..solver.trail.len() {
        let lit = solver.trail[i];
        let a = solver.assigned[idx(lit) as usize];
        if a.gauss() && a.cuts() {
            materialize_reason(solver, lit);
        }
    }
    solver.cuts.on = false;
    solver.cuts.pending = None;
    solver.cuts.pending_entry = None;
    solver.cuts.from_engine = INVALID;
    // its memory goes back (the numbers for the report stay)
    let held = solver.cuts.cons.len() as u64;
    let g = &mut solver.cuts;
    g.masters = Vec::new();
    g.cons = Vec::new();
    g.lits = Vec::new();
    g.ext = Vec::new();
    g.watch = Vec::new();
    g.alt = Vec::new();
    g.check = Vec::new();
    g.coef = Vec::new();
    g.vars = Vec::new();
    g.in_vars = Vec::new();
    g.known = crate::fixedhash::HashSet::default();
    g.held_at_stop = held;
    // (the reasons made into clauses above were work)
    charge(solver);
    crate::print::message(solver, format_args!("cutting-planes engine off: {}", why));
}

/// The new part of the trail: a watched literal that became false gives
/// its place to a literal of its constraint that is not false. A
/// constraint without one has at most `need` literals that are not false:
/// it forces them, or is violated, and is queued for a look.
fn read_trail(solver: &mut Solver) {
    let end = solver.trail.len();
    let mut i = solver.cuts.cursor;
    let mut work = 0u64;
    while i < end {
        let t = solver.trail[i];
        i += 1;
        let f = not(t);
        if f as usize >= solver.cuts.watch.len() || solver.cuts.watch[f as usize].is_empty() {
            continue;
        }
        // a literal that takes a watch over is never `f`: nothing is pushed
        // to this list while it is out
        let mut list = std::mem::take(&mut solver.cuts.watch[f as usize]);
        let mut keep = 0usize;
        for j in 0..list.len() {
            let c = list[j] as usize;
            let (start, len, need) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize, solver.cuts.cons[c].need as usize);
            let watched = (need + 1).min(len);
            let mut at = usize::MAX;
            for p in start..start + watched {
                if solver.cuts.lits[p] == f {
                    at = p;
                    break;
                }
            }
            work += 1 + (watched as u64) / 4;
            if at == usize::MAX {
                // (not watched any more: the entry goes)
                continue;
            }
            let rest = len - watched;
            let mut found = usize::MAX;
            if rest != 0 {
                let from = (solver.cuts.cons[c].next as usize) % rest;
                for step in 0..rest {
                    let p = start + watched + (from + step) % rest;
                    if solver.values[solver.cuts.lits[p] as usize] >= 0 {
                        found = p;
                        work += step as u64 / 4;
                        solver.cuts.cons[c].next = ((from + step + 1) % rest) as u32;
                        break;
                    }
                }
                if found == usize::MAX {
                    work += rest as u64 / 4;
                }
            }
            // (a watch list that cannot grow keeps the watch where it is: the
            // constraint may then force a literal late, never wrongly)
            let moved = found != usize::MAX && {
                let new = solver.cuts.lits[found];
                crate::room::try_make_room(&mut solver.cuts.watch[new as usize], 1)
            };
            if moved {
                solver.cuts.lits.swap(at, found);
                solver.cuts.ext.swap(at, found);
                let new = solver.cuts.lits[at];
                debug_assert!(new != f);
                solver.cuts.watch[new as usize].push(c as u32);
            } else {
                list[keep] = c as u32;
                keep += 1;
                if !solver.cuts.cons[c].queued && crate::room::try_make_room(&mut solver.cuts.check, 1) {
                    solver.cuts.cons[c].queued = true;
                    solver.cuts.check.push(c as u32);
                }
            }
        }
        list.truncate(keep);
        solver.cuts.watch[f as usize] = list;
    }
    solver.cuts.cursor = end;
    solver.cuts.work += work;
}

/// What a look at a constraint finds, from the solver's values (the counts
/// only say when to look): its false literals, and the highest level and
/// the last trail position among those not fixed at the root.
struct Look {
    nfalse: u32,
    level: u32,
    last: u32,
}

fn look(solver: &mut Solver, c: usize) -> Look {
    let (start, len) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize);
    let mut r = Look { nfalse: 0, level: 0, last: 0 };
    for p in start..start + len {
        let l = solver.cuts.lits[p];
        if solver.values[l as usize] < 0 {
            r.nfalse += 1;
            let a = solver.assigned[idx(l) as usize];
            if a.level > 0 {
                if a.level > r.level {
                    r.level = a.level;
                }
                if a.trail > r.last {
                    r.last = a.trail;
                }
            }
        }
    }
    solver.cuts.work += len as u64;
    r
}

/// The constraint forces its non-false literals from literals earlier on
/// the trail: a true one that a clause assigned after them, on a level
/// that falls with them, takes the constraint as its alternative reason.
fn mark_alternatives(solver: &mut Solver, c: usize, at: &Look) {
    let (start, len) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize);
    let mut marked = false;
    for p in start..start + len {
        let l = solver.cuts.lits[p];
        if solver.values[l as usize] <= 0 {
            continue;
        }
        let v = idx(l) as usize;
        let a = solver.assigned[v];
        if a.level == 0 || a.level < at.level || a.trail <= at.last {
            continue;
        }
        if solver.cuts.alt[v] != INVALID || (a.gauss() && a.cuts()) {
            continue;
        }
        if !a.binary() && !a.gauss() && a.reason == DECISION_REASON {
            continue;
        }
        solver.cuts.alt[v] = c as u32;
        solver.cuts.natives += 1;
        solver.cuts.s.alternatives += 1;
        marked = true;
    }
    if marked {
        touch(solver, c);
    }
}

#[inline]
fn touch(solver: &mut Solver, c: usize) {
    let m = solver.cuts.cons[c].master as usize;
    solver.cuts.masters[m].used = solver.statistics.conflicts;
}

/// Put the literals into the arena as a redundant clause: the propagated
/// literal first (when there is one), then the false literal of the
/// highest level, then the next highest, so the two watches are sound
/// after a backtrack. Returns the reference (INVALID_REF for a binary
/// clause) and the first two literals.
fn materialize(solver: &mut Solver, lits: &mut [u32], propagated: bool) -> (crate::reference::Reference, u32, u32) {
    let size = lits.len();
    debug_assert!(size >= 2);
    let start = if propagated { 1 } else { 0 };
    let end = (start + 2).min(size);
    for slot in start..end {
        let mut best = slot;
        let mut best_level = solver.assigned[idx(lits[slot]) as usize].level;
        for p in slot + 1..size {
            let level = solver.assigned[idx(lits[p]) as usize].level;
            if level > best_level {
                best_level = level;
                best = p;
            }
        }
        lits.swap(slot, best);
    }
    let a = lits[0];
    let b = lits[1];
    let reference = if size == 2 {
        let _ = crate::clause::new_redundant_clause_from(solver, 1, lits);
        crate::reference::INVALID_REF
    } else {
        let mut levels: Vec<u32> = lits.iter().map(|&l| solver.assigned[idx(l) as usize].level).collect();
        levels.sort_unstable();
        levels.dedup();
        crate::clause::new_redundant_clause_from(solver, levels.len() as u32, lits)
    };
    solver.cuts.work += size as u64;
    (reference, a, b)
}

/// The clause of a reason that is a constraint (the GAUSS and CUTS flags
/// on `lit`'s record): `lit` and the constraint's false literals above the
/// root. The record then points at the clause, and the constraint stays
/// the alternative reason for the engine's own analysis.
pub fn materialize_reason(solver: &mut Solver, lit: u32) {
    let v = idx(lit) as usize;
    let a = solver.assigned[v];
    debug_assert!(a.gauss() && a.cuts() && !a.binary());
    debug_assert!(solver.values[lit as usize] > 0);
    let c = a.reason as usize;
    let (start, len) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize);
    let mut lits: Vec<u32> = Vec::with_capacity(len);
    lits.push(lit);
    // the false literals that forced it stand before it on the trail. A
    // literal of the constraint that became false later is no part of the
    // reason: after a backtrack that took a true literal of the constraint
    // away and kept `lit`, that literal can come back false on a higher level
    for p in start..start + len {
        let l = solver.cuts.lits[p];
        if l == lit || solver.values[l as usize] >= 0 {
            continue;
        }
        let b = solver.assigned[idx(l) as usize];
        if b.level > 0 && b.trail < a.trail {
            debug_assert!(b.level <= a.level);
            lits.push(l);
        }
    }
    debug_assert!(lits.len() >= 2);
    solver.cuts.s.materialized += 1;
    let (reference, _, other) = materialize(solver, &mut lits, true);
    let a = &mut solver.assigned[v];
    a.set_gauss(false);
    a.set_cuts(false);
    if reference == crate::reference::INVALID_REF {
        a.set_binary(true);
        a.reason = other;
    } else {
        a.reason = reference;
    }
    // the count of native reasons is unchanged: one lazy reason less, one
    // alternative more (not when the engine is being stopped: its tables
    // are on their way out)
    if solver.cuts.on && v < solver.cuts.alt.len() {
        solver.cuts.alt[v] = c as u32;
    }
    charge(solver);
}

/// A look at a queued constraint during propagation. `Ok(true)`: the
/// engine assigned something or backtracked to the root (propagate again).
fn examine(solver: &mut Solver, c: usize) -> Result<bool, Conflict> {
    let (start, len, need) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize, solver.cuts.cons[c].need);
    let at = look(solver, c);
    if at.nfalse + need < len as u32 {
        return Ok(false);
    }
    let learned = solver.cuts.masters[solver.cuts.cons[c].master as usize].learned;
    if at.nfalse + need > len as u32 {
        // violated: any len - need + 1 of its false literals are a false
        // clause; the earliest ones on the trail give the lowest conflict
        let mut falses: Vec<(u32, u32, u32)> = Vec::with_capacity(at.nfalse as usize);
        for p in start..start + len {
            let l = solver.cuts.lits[p];
            if solver.values[l as usize] < 0 {
                let a = solver.assigned[idx(l) as usize];
                falses.push((if a.level == 0 { 0 } else { 1 }, if a.level == 0 { 0 } else { a.trail }, l));
            }
        }
        falses.sort_unstable();
        // (a constraint that wants more literals than it has, after its
        // root-false ones were dropped at a rebuild, is violated by nothing
        // at all: the empty clause, a contradiction at the root)
        falses.truncate((len + 1).saturating_sub(need as usize));
        let mut lits: Vec<u32> = falses.iter().filter(|f| f.0 != 0).map(|f| f.2).collect();
        solver.cuts.s.conflicts += 1;
        if learned {
            solver.cuts.s.learned_conflicts += 1;
        }
        touch(solver, c);
        if lits.is_empty() {
            // false at the root alone: the formula is refuted. Back to the
            // root first: the solver's analysis expects an inconsistent
            // solver there (review round 9: with decision levels still
            // open its assertion failed in a debug build; the release
            // build answered, with a proof the gate accepts).
            // The conflict is then one at level zero, and whoever called
            // marks the solver inconsistent and writes the empty clause,
            // once, as for any conflict there (the search's propagation,
            // `settle_root`).
            if solver.level > 0 {
                crate::backtrack::backtrack_after_conflict(solver, 0);
            }
            let _ = crate::propsearch::binary_conflict(solver, 0, 0);
            return Err(Conflict::Binary);
        }
        if lits.len() == 1 {
            // a unit the assignment contradicts: at the root it holds
            let lit = lits[0];
            solver.cuts.s.units += 1;
            crate::backtrack::backtrack_after_conflict(solver, 0);
            crate::assign::learned_unit(solver, lit);
            // at the root the constraint may now force its other literals
            let _ = examine(solver, c)?;
            return Ok(true);
        }
        solver.cuts.from_engine = c as u32;
        let (reference, a, b) = materialize(solver, &mut lits, false);
        return Err(if reference == crate::reference::INVALID_REF {
            crate::propsearch::binary_conflict(solver, a, b)
        } else {
            Conflict::Clause(reference)
        });
    }
    // exactly `need` literals are not false: each of them is forced
    let mut assigned_any = false;
    for p in start..start + len {
        let l = solver.cuts.lits[p];
        if solver.values[l as usize] != 0 {
            continue;
        }
        solver.cuts.s.propagations += 1;
        if learned {
            solver.cuts.s.learned_propagations += 1;
        }
        if at.level == 0 {
            solver.cuts.s.units += 1;
            crate::assign::learned_unit(solver, l);
        } else {
            let probing = solver.probing;
            crate::assign::assign(solver, probing, at.level, false, l, c as u32);
            let a = &mut solver.assigned[idx(l) as usize];
            a.set_gauss(true);
            a.set_cuts(true);
            solver.cuts.natives += 1;
        }
        assigned_any = true;
    }
    if assigned_any {
        touch(solver, c);
    }
    mark_alternatives(solver, c, &at);
    Ok(assigned_any)
}

/// Called after clause propagation reached a fixpoint: read the trail,
/// look at the constraints that reached the point of forcing. What the
/// engine assigns is propagated by the caller, which then calls again.
pub fn propagate(solver: &mut Solver) -> Option<Conflict> {
    if !solver.cuts.on || solver.cuts.suspended {
        return None;
    }
    read_trail(solver);
    let mut i = 0;
    let mut result = None;
    while i < solver.cuts.check.len() {
        let c = solver.cuts.check[i] as usize;
        match examine(solver, c) {
            Err(conflict) => {
                // this constraint and the ones not looked at stay queued: a
                // backtrack may leave them at the point of forcing with no
                // new false literal to bring them back
                result = Some(conflict);
                break;
            }
            Ok(_) => {
                solver.cuts.cons[c].queued = false;
                i += 1;
            }
        }
    }
    solver.cuts.check.drain(0..i);
    // the work goes on the clocks at every call, so that a run that ends
    // here, or a signal, loses none of it; the limits every so often
    charge(solver);
    if solver.cuts.unchecked >= 1 << 16 {
        solver.cuts.unchecked = 0;
        if over_limit(solver) {
            return result;
        }
    }
    result
}

/// The solver unassigned this literal (backtracking): its alternative
/// reason, or its reason, is a constraint no longer.
#[inline]
pub fn unassigned(solver: &mut Solver, lit: u32) {
    let v = idx(lit) as usize;
    if v >= solver.cuts.alt.len() {
        return;
    }
    if solver.cuts.alt[v] != INVALID {
        solver.cuts.alt[v] = INVALID;
        solver.cuts.natives -= 1;
    } else {
        let a = solver.assigned[v];
        if a.gauss() && a.cuts() {
            solver.cuts.natives -= 1;
        }
    }
}

/// The trail was cut back to `new_end`; the positions from there on hold
/// the assignments the backtrack kept (those of a lower level, with
/// chronological backtracking). They are read again: a false watched
/// literal among them may now have a literal to give its place to.
pub fn backtracked(solver: &mut Solver, new_end: usize) {
    if solver.cuts.cursor > new_end {
        solver.cuts.cursor = new_end;
    }
}

/// The root literals on the trail are about to be flushed: read them first.
pub fn flushing(solver: &mut Solver) {
    if !solver.cuts.suspended {
        read_trail(solver);
        charge(solver);
    }
}

/// The variables were renumbered (compaction): the internal literals of
/// the constraints, and the tables per variable, follow.
pub fn compacted(solver: &mut Solver) {
    let old_vars = solver.cuts.alt.len();
    let vars = solver.vars as usize;
    // the map from old to new variables needs a table too
    let fits = has_room(4 * old_vars as u64) && tables_fit(solver);
    let mut map: Vec<u32> = if fits { vec![INVALID; old_vars] } else { Vec::new() };
    // the literals in place: this needs no memory
    for p in 0..solver.cuts.lits.len() {
        let old = solver.cuts.lits[p];
        let e = solver.cuts.ext[p];
        let ev = e.unsigned_abs() as usize;
        let imp = &solver.import_[ev];
        let new = if e > 0 { imp.lit } else { imp.lit ^ 1 };
        solver.cuts.lits[p] = new;
        if fits && (idx(old) as usize) < old_vars {
            map[idx(old) as usize] = idx(new);
        }
    }
    solver.cuts.work += solver.cuts.lits.len() as u64;
    solver.cuts.pending = None;
    solver.cuts.pending_entry = None;
    if !fits {
        // every reason that is a constraint gets its clause from the
        // renumbered literals, and the engine is off for the run
        solver.cuts.s.no_room += 1;
        stop(solver, "no room for its tables after a renumbering");
        charge(solver);
        return;
    }
    let mut alt = vec![INVALID; vars];
    for old in 0..old_vars {
        let new = map[old];
        if new == INVALID || new as usize >= vars {
            continue;
        }
        if solver.cuts.alt[old] != INVALID {
            alt[new as usize] = solver.cuts.alt[old];
        }
    }
    solver.cuts.alt = alt;
    solver.cuts.coef = vec![0; vars];
    solver.cuts.in_vars = vec![false; vars];
    solver.cuts.vars.clear();
    solver.cuts.watch.clear();
    solver.cuts.watch.resize_with(2 * vars, Vec::new);
    for c in 0..solver.cuts.cons.len() {
        let (start, len, need) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize, solver.cuts.cons[c].need as usize);
        for p in start..start + (need + 1).min(len) {
            let l = solver.cuts.lits[p] as usize;
            solver.cuts.watch[l].push(c as u32);
        }
    }
    charge(solver);
}

// ---------------------------------------------------------------------
// The analysis

struct Sum {
    degree: i64,
    /// The conflict level, and how many literals of the sum are false on it.
    level: u32,
    count: i64,
    /// A constraint of the engine was added.
    native: bool,
    /// No coefficient is larger than this.
    largest: i64,
    work: u64,
}

/// The literal a signed coefficient of variable `v` stands for.
#[inline]
fn lit_of(v: usize, coef: i64) -> u32 {
    (2 * v as u32) | (coef < 0) as u32
}

#[inline]
fn false_on(solver: &Solver, v: usize, coef: i64, level: u32) -> bool {
    coef != 0 && solver.values[lit_of(v, coef) as usize] < 0 && solver.assigned[v].level == level
}

/// Add `c` times `lit` to the sum. A literal fixed at the root is left
/// out with its fact (a true one takes `c` off the right-hand side). A
/// literal meeting its negation cancels into a constant.
///
/// `name` is the literal as the proof knows it. A clause's literal is
/// named by the solver's own table (0 here: looked up). A constraint's
/// literal has to be named by the constraint (`State::ext`): after a
/// renumbering every variable fixed at the root is one internal variable,
/// and the table then names the first of them for all (review round 6:
/// the proof weakened the wrong variable and VeriPB rejected it).
#[inline]
fn add_term(solver: &mut Solver, s: &mut Sum, lit: u32, c: i64, name: i32) {
    let v = idx(lit) as usize;
    let val = solver.values[lit as usize];
    if val != 0 && solver.assigned[v].level == 0 {
        if val > 0 {
            s.degree -= c;
        }
        if solver.cuts.log.is_some() {
            let e = if name != 0 { name } else { ext_of(solver, lit) };
            solver.cuts.fixes.push((e, c, val > 0));
        }
        return;
    }
    let old = solver.cuts.coef[v];
    if !solver.cuts.in_vars[v] {
        solver.cuts.in_vars[v] = true;
        solver.cuts.vars.push(v as u32);
    }
    let signed = if negated(lit) != 0 { -c } else { c };
    let was = s.level != 0 && false_on(solver, v, old, s.level);
    if old != 0 && (old > 0) != (signed > 0) {
        s.degree -= old.abs().min(c);
    }
    let new = old + signed;
    solver.cuts.coef[v] = new;
    if new.abs() > s.largest {
        s.largest = new.abs();
    }
    let is = s.level != 0 && false_on(solver, v, new, s.level);
    s.count += is as i64 - was as i64;
}

fn add_con(solver: &mut Solver, s: &mut Sum, c: usize, mult: i64) {
    let (start, len, need) = (solver.cuts.cons[c].start as usize, solver.cuts.cons[c].len as usize, solver.cuts.cons[c].need);
    for p in start..start + len {
        let l = solver.cuts.lits[p];
        let name = solver.cuts.ext[p];
        add_term(solver, s, l, mult, name);
    }
    s.degree += mult * need as i64;
    s.native = true;
    s.work += len as u64;
    touch(solver, c);
}

fn clear_sum(solver: &mut Solver) {
    let vars = std::mem::take(&mut solver.cuts.vars);
    for &v in &vars {
        solver.cuts.coef[v as usize] = 0;
        solver.cuts.in_vars[v as usize] = false;
    }
    solver.cuts.vars = vars;
    solver.cuts.vars.clear();
}

/// No coefficient above the right-hand side.
fn saturate(solver: &mut Solver, s: &mut Sum) {
    let d = s.degree;
    if d <= 0 || s.largest <= d {
        return;
    }
    s.largest = d;
    s.work += solver.cuts.vars.len() as u64;
    for i in 0..solver.cuts.vars.len() {
        let v = solver.cuts.vars[i] as usize;
        let c = solver.cuts.coef[v];
        if c > d {
            solver.cuts.coef[v] = d;
        } else if c < -d {
            solver.cuts.coef[v] = -d;
        }
    }
}

/// The second analysis of a conflict, before kissat's own (which
/// backtracks): generalized resolution along the conflict level. The
/// result waits in `pending` until `learned` adds it after the backjump.
/// Whatever way the analysis ends, its work goes on the clock here (review
/// round 7: three of its exits left it pending, and a run that ended
/// before the engine's next call reported less than it had done).
pub fn conflict(solver: &mut Solver, conflict: Conflict) {
    analyse(solver, conflict);
    charge(solver);
}

fn analyse(solver: &mut Solver, conflict: Conflict) {
    solver.cuts.pending = None;
    let from_engine = std::mem::replace(&mut solver.cuts.from_engine, INVALID);
    if solver.cuts.suspended || solver.level == 0 || solver.cuts.full {
        return;
    }
    solver.cuts.lifted = INVALID;
    if from_engine == INVALID {
        // kissat's propagation stopped at a false clause: the engine has not
        // read the end of the trail yet
        read_trail(solver);
        for i in 0..solver.cuts.check.len() {
            let c = solver.cuts.check[i] as usize;
            let (len, need) = (solver.cuts.cons[c].len, solver.cuts.cons[c].need);
            let at = look(solver, c);
            if at.nfalse + need > len {
                if solver.cuts.lifted == INVALID && at.level > 0 {
                    solver.cuts.lifted = c as u32;
                }
            } else if at.nfalse + need == len {
                mark_alternatives(solver, c, &at);
            }
        }
    }
    let start = if from_engine != INVALID { from_engine } else { solver.cuts.lifted };
    if start == INVALID && solver.cuts.natives == 0 {
        return;
    }
    // The run's work limit (a helper's, or SAT_LIMIT_TICKS) holds for one
    // analysis too. The search looks at that limit between conflicts only,
    // and one analysis on a large formula can cost millions of units (a
    // step sums a reason and saturates the whole sum): on
    // `satcoin-genesis-UNSAT-17400` eleven conflicts in a row cost 110M
    // under a helper's limit of 22M (2026-12-09, found in the census of the
    // pass). What is left of the limit is all an analysis may do, and with
    // nothing left it does not start.
    let allow = if solver.limited.ticks {
        solver.limits.ticks.saturating_sub(solver.statistics.work_clock().saturating_add(solver.cuts.work))
    } else {
        u64::MAX
    };
    if allow == 0 {
        return;
    }
    solver.cuts.s.analyses += 1;
    let mut s = Sum { degree: 0, level: 0, count: 0, native: false, largest: 0, work: 0 };
    debug_assert!(solver.cuts.vars.is_empty());
    let logging = solver.cuts.log.is_some();
    if logging {
        solver.cuts.cur = Entry::default();
        solver.cuts.cur_ok = true;
        solver.cuts.fixes.clear();
        solver.cuts.pending_entry = None;
    }
    if start != INVALID {
        if from_engine == INVALID {
            solver.cuts.s.lifted += 1;
        }
        add_con(solver, &mut s, start as usize, 1);
        if logging {
            solver.cuts.cur.start = Some(Src::Con(solver.cuts.cons[start as usize].master));
        }
    } else {
        let size = crate::analyze::conflict_size(solver, conflict);
        let mut ext: Vec<i32> = Vec::new();
        for i in 0..size {
            let l = crate::analyze::conflict_lit(solver, conflict, i);
            add_term(solver, &mut s, l, 1, 0);
            if logging {
                ext.push(ext_of(solver, l));
            }
        }
        s.degree += 1;
        s.work += size as u64;
        if logging {
            solver.cuts.cur.start = Some(Src::Clause(ext));
        }
    }
    if logging {
        solver.cuts.cur.start_fixes = std::mem::take(&mut solver.cuts.fixes);
    }
    // the conflict level: the highest level of a false literal of the sum
    for i in 0..solver.cuts.vars.len() {
        let v = solver.cuts.vars[i] as usize;
        let c = solver.cuts.coef[v];
        if c != 0 && solver.values[lit_of(v, c) as usize] < 0 {
            let level = solver.assigned[v].level;
            if level > s.level {
                s.level = level;
            }
        }
    }
    if s.level == 0 {
        clear_sum(solver);
        return;
    }
    for i in 0..solver.cuts.vars.len() {
        let v = solver.cuts.vars[i] as usize;
        if false_on(solver, v, solver.cuts.coef[v], s.level) {
            s.count += 1;
        }
    }
    let max_steps = solver.options.cutssteps as u64;
    let mut steps = 0u64;
    let mut ok = true;
    let mut t = solver.trail.len();
    while s.count > 1 && t > 0 {
        t -= 1;
        let l = solver.trail[t];
        let v = idx(l) as usize;
        let a = solver.assigned[v];
        if a.level != s.level {
            continue;
        }
        let c = solver.cuts.coef[v];
        // the negation of `l` is in the sum when the coefficient's literal is false
        if c == 0 || lit_of(v, c) == l {
            continue;
        }
        let mult = c.abs();
        let alt = solver.cuts.alt[v];
        let src: Option<Src>;
        if alt != INVALID {
            add_con(solver, &mut s, alt as usize, mult);
            src = if logging { Some(Src::Con(solver.cuts.cons[alt as usize].master)) } else { None };
        } else if a.gauss() && a.cuts() {
            add_con(solver, &mut s, a.reason as usize, mult);
            src = if logging { Some(Src::Con(solver.cuts.cons[a.reason as usize].master)) } else { None };
        } else if a.gauss() {
            let lits = crate::gauss::reason_literals(solver, l);
            for &m in &lits {
                add_term(solver, &mut s, m, mult, 0);
            }
            s.degree += mult;
            s.work += lits.len() as u64;
            // a row of the parity engine has no line in the solver's proof
            // (a helper runs without that engine): no derivation is kept
            src = None;
            solver.cuts.cur_ok = false;
        } else if a.binary() {
            add_term(solver, &mut s, l, mult, 0);
            add_term(solver, &mut s, a.reason, mult, 0);
            s.degree += mult;
            s.work += 2;
            src = if logging { Some(Src::Clause(vec![ext_of(solver, l), ext_of(solver, a.reason)])) } else { None };
        } else if a.reason == DECISION_REASON {
            break;
        } else {
            let r = a.reason;
            let size = solver.arena.clause(r).size();
            let mut ext: Vec<i32> = Vec::new();
            for i in 0..size {
                let m = solver.arena.clause(r).lit(i);
                add_term(solver, &mut s, m, mult, 0);
                if logging {
                    ext.push(ext_of(solver, m));
                }
            }
            s.degree += mult;
            s.work += size as u64;
            src = if logging { Some(Src::Clause(ext)) } else { None };
        }
        if logging {
            let fixes = std::mem::take(&mut solver.cuts.fixes);
            match src {
                Some(src) => solver.cuts.cur.steps.push(StepLog { src, mult, fixes }),
                None => solver.cuts.cur_ok = false,
            }
        }
        debug_assert!(solver.cuts.coef[v] == 0);
        steps += 1;
        if s.degree > 1 << 40 || s.degree <= 0 || steps > max_steps || solver.cuts.vars.len() as u64 > 4 * max_steps || s.work > allow {
            ok = false;
            break;
        }
        saturate(solver, &mut s);
    }
    solver.cuts.s.steps += steps;
    solver.cuts.s.literals_summed += s.work;
    solver.cuts.work += s.work + (solver.trail.len() - t) as u64 / 8;
    if !ok {
        solver.cuts.s.aborted += 1;
        clear_sum(solver);
        return;
    }
    if !s.native {
        solver.cuts.s.clausal += 1;
        clear_sum(solver);
        return;
    }
    if steps == 0 {
        // the constraint itself: nothing new
        clear_sum(solver);
        return;
    }
    reduce(solver, &s);
    clear_sum(solver);
}

/// The sum as the strongest cardinality constraint it implies, into
/// `pending` when it is worth keeping.
fn reduce(solver: &mut Solver, s: &Sum) {
    let d = s.degree;
    let mut terms: Vec<(i64, u32)> = Vec::with_capacity(solver.cuts.vars.len());
    for i in 0..solver.cuts.vars.len() {
        let v = solver.cuts.vars[i] as usize;
        let c = solver.cuts.coef[v];
        if c != 0 {
            terms.push((c.abs().min(d), lit_of(v, c)));
        }
    }
    solver.cuts.work += terms.len() as u64;
    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    // need: the fewest largest coefficients that reach the right-hand side
    let mut sum = 0i64;
    let mut need = 0usize;
    for (i, t) in terms.iter().enumerate() {
        sum += t.0;
        if sum >= d {
            need = i + 1;
            break;
        }
    }
    if need == 0 {
        // every literal true does not reach the right-hand side: the sum has
        // no solution, and it is implied by the formula
        if solver.cuts.log.is_some() {
            if !solver.cuts.cur_ok {
                // no derivation to show for it: the search goes on without it
                return;
            }
            let mut e = std::mem::take(&mut solver.cuts.cur);
            e.master = INVALID;
            e.divisor = 1;
            e.at = crate::proof::captured_len(solver);
            if let Some(log) = solver.cuts.log.as_mut() {
                log.push(e);
            }
        }
        solver.cuts.refuted = true;
        return;
    }
    if need == 1 {
        solver.cuts.s.clauses += 1;
        return;
    }
    // the largest need - 1 coefficients together: a smaller right-hand side
    // than this would lower `need`
    let below: i64 = terms[..need - 1].iter().map(|t| t.0).sum();
    let mut d = d;
    let mut n = terms.len();
    while n > need {
        let smallest = terms[n - 1].0;
        if below >= d - smallest {
            break;
        }
        d -= smallest;
        n -= 1;
    }
    solver.cuts.s.cards += 1;
    let limit = solver.options.cutssize as usize;
    if limit != 0 && n > limit {
        solver.cuts.s.too_long += 1;
        return;
    }
    if solver.cuts.log.is_some() {
        if !solver.cuts.cur_ok {
            return;
        }
        // the proof of the reduction: the terms past `n` are weakened away;
        // the largest need - 1 coefficients are lowered to the next one, a;
        // then every coefficient is at most a, the right-hand side is
        // (need - 1) a plus something in 1..=a, and a division by a gives
        // "at least need of these"
        let a = terms[need - 1].0;
        let mut e = std::mem::take(&mut solver.cuts.cur);
        e.drops = terms[n..].iter().map(|t| (t.0, ext_of(solver, t.1))).collect();
        e.lowered = terms[..need - 1].iter().filter(|t| t.0 > a).map(|t| (t.0 - a, ext_of(solver, t.1))).collect();
        e.divisor = a;
        solver.cuts.pending_entry = Some(e);
    }
    terms.truncate(n);
    let lits: Vec<u32> = terms.iter().map(|t| t.1).collect();
    solver.cuts.pending = Some((lits, need as u32));
}

/// After kissat's analysis and its backjump: the constraint the engine's
/// analysis ended with joins the store. Returns true when that analysis
/// refuted the formula (the solver is then inconsistent at level zero).
pub fn learned(solver: &mut Solver) -> bool {
    let refuted = join(solver);
    charge(solver);
    refuted
}

fn join(solver: &mut Solver) -> bool {
    if std::mem::take(&mut solver.cuts.refuted) {
        if solver.level > 0 {
            crate::backtrack::backtrack_after_conflict(solver, 0);
        }
        if !solver.inconsistent {
            solver.inconsistent = true;
            if solver.proof.is_some() {
                crate::proof::add_empty_to_proof(solver);
            }
        }
        return true;
    }
    let entry = solver.cuts.pending_entry.take();
    let Some((mut lits, need)) = solver.cuts.pending.take() else {
        return false;
    };
    if solver.cuts.log.is_some() && entry.is_none() {
        return false;
    }
    // the watched literals come first: true ones, then unassigned ones, then
    // the false ones that were assigned last (a backtrack that brings an
    // unwatched false literal back then brings every false watched one back)
    lits.sort_by_key(|&l| {
        let val = solver.values[l as usize];
        let a = solver.assigned[idx(l) as usize];
        if val > 0 {
            (0u8, 0u32, 0u32)
        } else if val == 0 {
            (1, 0, 0)
        } else {
            (2, u32::MAX - a.level, u32::MAX - a.trail)
        }
    });
    let mut ext: Vec<i32> = Vec::with_capacity(lits.len());
    for &l in &lits {
        let e = solver.export_.get(idx(l) as usize).copied().unwrap_or(0);
        if e == 0 {
            return false;
        }
        ext.push(if negated(l) != 0 { -e.abs() } else { e.abs() });
    }
    let hash = hash_ext(&ext, need as i32);
    if solver.cuts.known.contains(&hash) {
        solver.cuts.s.duplicates += 1;
        return false;
    }
    // the store's hard size: past twice the limit nothing more is kept
    // until the next rebuild drops the oldest
    let limit = (solver.options.cutskeep as usize).saturating_mul(2000);
    if solver.cuts.masters.len() > limit.saturating_add(solver.cuts.s.recovered as usize) {
        solver.cuts.s.dropped += 1;
        return false;
    }
    // room for it (src/room.rs): the pooled literals, its record, its place
    // in the queue, its external copy, its watch entries, its line in the
    // set of hashes and, with a log, its derivation. Without room it is not
    // kept, and nothing more is analysed until a rebuild has made room.
    let n = lits.len();
    let logged = entry.as_ref().map(|e| 64 + e.steps.iter().map(|st| 48 + 16 * st.fixes.len() as u64 + match &st.src { Src::Clause(c) => 4 * c.len() as u64, Src::Con(_) => 0 }).sum::<u64>()).unwrap_or(0);
    let fits = crate::room::try_make_room(&mut solver.cuts.lits, n)
        && crate::room::try_make_room(&mut solver.cuts.ext, n)
        && crate::room::try_make_room(&mut solver.cuts.cons, 1)
        && crate::room::try_make_room(&mut solver.cuts.masters, 1)
        && crate::room::try_make_room(&mut solver.cuts.check, 1)
        && has_room(16 * n as u64 + 512 + 2 * logged);
    if !fits {
        solver.cuts.s.no_room += 1;
        if solver.cuts.log.is_some() {
            // a helper of the pass: what it holds is in its log, and the
            // helper's own limits end it soon
            solver.cuts.full = true;
        } else {
            // memory is short: the search needs what there is
            stop(solver, "no room for its store");
            charge(solver);
        }
        return false;
    }
    if !solver.cuts.model.is_empty() && !holds(&solver.cuts.model, &ext, need as i32) {
        println!("c cuts model check: LEARNED CONSTRAINT BROKEN need={} lits={:?}", need, ext);
        std::process::exit(99);
    }
    // only now, kept for sure: the set of hashes grows with the store and
    // with nothing else (its room is part of what was asked for above)
    solver.cuts.known.insert(hash);
    solver.cuts.s.kept += 1;
    solver.cuts.kept_literals += lits.len() as u64;
    solver.cuts.kept_need += need as u64;
    let mi = solver.cuts.masters.len() as u32;
    solver.cuts.masters.push(Master { lits: ext.clone(), need: need as i32, learned: true, used: solver.statistics.conflicts });
    if let Some(mut e) = entry {
        e.master = mi;
        e.lits = ext.clone();
        e.need = need as i32;
        e.at = crate::proof::captured_len(solver);
        if let Some(log) = solver.cuts.log.as_mut() {
            log.push(e);
        }
    }
    let c = solver.cuts.cons.len() as u32;
    let start = solver.cuts.lits.len() as u32;
    for (j, &l) in lits.iter().enumerate() {
        solver.cuts.lits.push(l);
        solver.cuts.ext.push(ext[j]);
        if j <= need as usize {
            solver.cuts.watch[l as usize].push(c);
        }
    }
    // looked at by the next propagation whatever its watches say: it may
    // force a literal, or still be violated, right after the backjump
    solver.cuts.cons.push(Con { start, len: lits.len() as u32, need, next: 0, queued: true, master: mi });
    solver.cuts.check.push(c);
    solver.cuts.work += lits.len() as u64;
    charge(solver);
    false
}

/// The exit report line.
pub fn report(solver: &Solver) {
    let g = &solver.cuts;
    if g.s.recovered == 0 {
        return;
    }
    let s = &g.s;
    println!(
        "c cuts recovered={} held={} no_room={} kept_mean_size={} kept_mean_need={} analyses={} clausal={} clauses={} cards={} kept={} duplicates={} too_long={} aborted={} lifted={} alternatives={} propagations={} learned_propagations={} conflicts={} learned_conflicts={} materialized={} units={} dropped={} weakened_away={} rebuilds={} steps={} summed={} ticks={} pending={}",
        s.recovered,
        g.cons.len() as u64 + g.held_at_stop,
        s.no_room,
        if s.kept != 0 { g.kept_literals / s.kept } else { 0 },
        if s.kept != 0 { g.kept_need / s.kept } else { 0 },
        s.analyses,
        s.clausal,
        s.clauses,
        s.cards,
        s.kept,
        s.duplicates,
        s.too_long,
        s.aborted,
        s.lifted,
        s.alternatives,
        s.propagations,
        s.learned_propagations,
        s.conflicts,
        s.learned_conflicts,
        s.materialized,
        s.units,
        s.dropped,
        s.weakened_away,
        s.rebuilds,
        s.steps,
        s.literals_summed,
        solver.statistics.cuts_ticks,
        g.work
    );
}
