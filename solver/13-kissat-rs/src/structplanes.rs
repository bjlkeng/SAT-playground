//! Not in kissat. The cutting-planes pass (bead SAT-playground-d96.31.3,
//! option `structplanes`, off by default): the cutting-planes engine
//! (src/cuts.rs) run for a short while in a helper solver before the
//! search, with its whole run written as one VeriPB proof.
//!
//! Why a pass. A cardinality constraint the engine learns is derived from
//! clauses the search learned. The solver's proof is in two files: VeriPB
//! lines for what the passes derive from the input, DRAT lines for the
//! search. Neither file can hold such a constraint: the VeriPB file does
//! not have the learned clauses, and DRAT has no cutting planes. So the
//! engine in the main search attaches only without a proof. Here the
//! engine's whole search is short and lives inside the pass's part of the
//! VeriPB file: every clause the helper learned is a `rup` line there
//! (unit propagation over clauses and cardinality constraints alike), and
//! every cardinality constraint it learned is a `pol` line at the place
//! where it was learned.
//!
//! What it does:
//! 1. Takes the cardinality constraints the readers recovered ("at least
//!    need of these" with need >= 2, and at-most-one constraints over three
//!    or more literals).
//! 2. Loads the formula into a helper solver with no inprocessing and no
//!    other pass or engine, gives it those constraints, and lets it search
//!    under a conflict limit and a work limit.
//! 3. No answer within the limits: nothing is derived, and the main search
//!    is the one without the pass (its work clock higher by the helper's
//!    work).
//! 4. The helper refuted the formula: the pass proves the recovered
//!    constraints from the input (the readers' own proofs), then replays
//!    the helper's proof lines in order, each as `rup`, with each learned
//!    constraint's derivation between them, and hands the empty clause
//!    over.
//!
//! A learned constraint's lines (`write_entry`): the clauses its analysis
//! used are restated by `rup` (so the line needs no clause numbers of the
//! helper), then one `pol` line adds the constraints up as the analysis
//! did: after each reason a saturation; a literal fixed at the root is
//! taken out with its unit clause (false) or weakened (true); at the end
//! the dropped terms are weakened away, the largest coefficients are
//! lowered to the divisor, and a division gives the cardinality
//! constraint. An `e` line then pins the result: the checker's constraint
//! has to be the one the engine kept, term for term.
//!
//! With `structplanes=0` nothing here runs.

use crate::cuts::{Entry, Fix, Src};
use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::sync::atomic::AtomicBool;

/// Where a recovered constraint's proof comes from.
enum Source {
    /// Count `i` of the count reader.
    Count(usize),
    /// Column `c` of grid `g`: at most one of its literals.
    Col(usize, usize),
}

fn lit_str(l: i32) -> String {
    if l > 0 {
        format!("x{}", l)
    } else {
        format!("~x{}", -l)
    }
}

/// The lines of one learned constraint. `ids` are the proof ids of the
/// engine's constraints by master index; the new one's id is appended.
fn write_entry(w: &mut Writer, e: &Entry, ids: &mut Vec<u64>) -> std::io::Result<()> {
    let mut temps: Vec<u64> = Vec::new();
    // every clause used, restated, and every root unit, before the `pol` line
    let id_of = |w: &mut Writer, src: &Src, temps: &mut Vec<u64>| -> std::io::Result<u64> {
        match src {
            Src::Con(m) => {
                let id = ids.get(*m as usize).copied().unwrap_or(0);
                if id == 0 {
                    return Err(std::io::Error::new(std::io::ErrorKind::Other, "a constraint without a proof"));
                }
                Ok(id)
            }
            Src::Clause(lits) => {
                let id = w.rup(lits)?;
                temps.push(id);
                Ok(id)
            }
        }
    };
    let fix_tokens = |w: &mut Writer, fixes: &[Fix], temps: &mut Vec<u64>| -> std::io::Result<String> {
        let mut out = String::new();
        for &(lit, c, is_true) in fixes {
            if is_true {
                // weakened: c times "the negation is at least 0"
                out.push_str(&format!(" {} {} * +", lit_str(-lit), c));
            } else {
                let id = w.rup(&[-lit])?;
                temps.push(id);
                out.push_str(&format!(" {} {} * +", id, c));
            }
        }
        Ok(out)
    };
    let Some(start) = e.start.as_ref() else {
        return Err(std::io::Error::new(std::io::ErrorKind::Other, "a derivation without a start"));
    };
    let mut expr = format!("{}", id_of(w, start, &mut temps)?);
    expr.push_str(&fix_tokens(w, &e.start_fixes, &mut temps)?);
    for step in &e.steps {
        let id = id_of(w, &step.src, &mut temps)?;
        expr.push_str(&format!(" {} {} * +", id, step.mult));
        expr.push_str(&fix_tokens(w, &step.fixes, &mut temps)?);
        expr.push_str(" s");
    }
    for &(a, lit) in &e.drops {
        expr.push_str(&format!(" {} {} * +", lit_str(-lit), a));
    }
    for &(by, lit) in &e.lowered {
        expr.push_str(&format!(" {} {} * +", lit_str(-lit), by));
    }
    if e.divisor > 1 {
        expr.push_str(&format!(" {} d", e.divisor));
    }
    let id = w.pol(&expr)?;
    if e.master != u32::MAX {
        w.equals_card(&e.lits, e.need as i64, id)?;
        let m = e.master as usize;
        if ids.len() <= m {
            ids.resize(m + 1, 0);
        }
        ids[m] = id;
    }
    w.delete(&temps)?;
    Ok(())
}

/// A fingerprint of a constraint that is the same for every order of its
/// literals (two sums of mixed literals, the count of literals and what
/// is asked for).
fn fingerprint(lits: impl Iterator<Item = i32>, need: i32) -> (u64, u64, i32) {
    #[inline]
    fn mix(x: u64) -> u64 {
        let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    let (mut a, mut b, mut n) = (0u64, 0u64, 0u64);
    for l in lits {
        let x = l as i64 as u64;
        a = a.wrapping_add(mix(x));
        b = b.wrapping_add(mix(x ^ 0x5851_F42D_4C95_7F2D));
        n += 1;
    }
    (a, b ^ n, need)
}

/// The pass. `budget` is the work-clock count it may reach, `work` the
/// solver's tick counter.
#[allow(clippy::too_many_arguments)]
pub fn run(
    f: &Formula,
    reading: &mut crate::cardread::Reading,
    grids: &[crate::gridread::Grid],
    derived: &mut Derived,
    conflicts: u64,
    budget: u64,
    work: &mut u64,
    stop: &AtomicBool,
    short: &dyn Fn() -> bool,
) -> Option<Vec<bool>> {
    let stopped = |work: u64| work >= budget || stop.load(std::sync::atomic::Ordering::Relaxed);
    // What there is to take is counted first, a length for each recovered
    // constraint and nothing copied; with nothing to take the pass does no
    // work at all.
    let (mut candidates, mut cand_lits) = (0u64, 0u64);
    for c in reading.found.iter() {
        if c.need >= 2 && c.need as usize <= c.lits.len() {
            candidates += 1;
            cand_lits += c.lits.len() as u64;
        }
    }
    for grid in grids.iter() {
        for col in grid.cols.iter() {
            if col.lits.len() >= 3 {
                candidates += 1;
                cand_lits += col.lits.len() as u64;
            }
        }
    }
    if candidates == 0 {
        println!("c structplanes status=none");
        return None;
    }
    // The readers list a constraint once for every grid it stands in (a
    // formula of 480 variables: 200,000 entries, 80 constraints), so the
    // entries are told apart first, by a fingerprint that does not depend on
    // the order of the literals and with nothing copied: a step for every
    // literal of every entry, paid before it is done. (Two different
    // constraints with one fingerprint would cost the helper a constraint,
    // which is sound.)
    let before = *work;
    let scan = cand_lits + candidates;
    if stopped(work.saturating_add(scan)) {
        println!("c structplanes status={} where=start constraints={}", if short() { "no-room" } else { "stopped" }, candidates);
        return None;
    }
    if crate::room::ask(48 * candidates).is_err() {
        println!("c structplanes status=no-room where=start constraints={}", candidates);
        return None;
    }
    *work += scan;
    let mut sources: Vec<Source> = Vec::new();
    let mut literals = 0u64;
    {
        let mut seen: crate::fixedhash::HashSet<(u64, u64, i32)> = crate::fixedhash::HashSet::default();
        for (i, c) in reading.found.iter().enumerate() {
            if c.need < 2 || c.need as usize > c.lits.len() {
                continue;
            }
            if seen.insert(fingerprint(c.lits.iter().copied(), c.need)) {
                literals += c.lits.len() as u64;
                sources.push(Source::Count(i));
            }
        }
        for (g, grid) in grids.iter().enumerate() {
            for (ci, col) in grid.cols.iter().enumerate() {
                if col.lits.len() < 3 {
                    continue;
                }
                if seen.insert(fingerprint(col.lits.iter().map(|&l| -l), col.lits.len() as i32 - 1)) {
                    literals += col.lits.len() as u64;
                    sources.push(Source::Col(g, ci));
                }
            }
        }
    }
    // Copying the constraints that are kept and loading the formula into
    // the helper (every literal, and a table over the variable numbers)
    // are the pass's work. They are one piece: done only when the limit
    // covers it, and not charged otherwise, so a formula too large for the
    // limit is not loaded at all.
    // A model of the helper has to be read out and checked against every
    // clause, and that is a piece of the pass's work as well: it is set
    // aside here, so that a model that is found can always be checked
    // (review round 6: the check ran past the limit).
    let load = 3 * literals + 2 * f.lits.len() as u64 + f.vars.max(0) as u64;
    let check = f.vars.max(0) as u64 + f.lits.len() as u64;
    if stopped(work.saturating_add(load).saturating_add(check)) {
        println!("c structplanes status={} where=start constraints={} ticks={}", if short() { "no-room" } else { "stopped" }, sources.len(), *work - before);
        return None;
    }
    // room (src/room.rs), asked before anything is made or charged: the
    // constraints and the helper, a second copy of the formula with its
    // tables
    if crate::room::ask(16 * literals + 96 * sources.len() as u64).is_err() || !crate::room::helper(f.vars as u64, f.lits.len() as u64) {
        println!("c structplanes status=no-room where=helper constraints={} ticks={}", sources.len(), *work - before);
        return None;
    }
    *work += load;
    let mut constraints: Vec<(Vec<i32>, i32)> = Vec::with_capacity(sources.len());
    for src in &sources {
        match src {
            Source::Count(i) => {
                let c = &reading.found[*i];
                constraints.push((c.lits.clone(), c.need));
            }
            Source::Col(g, ci) => {
                let col = &grids[*g].cols[*ci];
                constraints.push((col.lits.iter().map(|&l| -l).collect(), col.lits.len() as i32 - 1));
            }
        }
    }
    let mut sub = Box::new(crate::internal::init());
    for (name, value) in [
        ("quiet", 1),
        // no inprocessing: every line of the helper's proof is then a clause
        // that unit propagation gives, no variable is added or eliminated, and
        // the engine's constraints stay as they were given
        ("simplify", 0),
        ("preprocess", 0),
        ("factor", 0),
        ("preprocessfactor", 0),
        ("factortwin", 0),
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
        ("structenum", 0),
        ("structenumwide", 0),
        ("gausssubsumed", 0),
        ("structparts", 0),
        ("gauss", 0),
        ("card", 0),
        ("freewalk", 0),
        ("ctlsplit", 0),
        ("cuts", 1),
    ] {
        crate::internal::set_option(&mut sub, name, value);
    }
    crate::internal::set_conflict_limit(&mut sub, conflicts.min(u32::MAX as u64) as u32);
    // three quarters of what is left for the search of the helper: a
    // refutation has to be written as a proof within the limit too
    // (php18-mixed-15percent-blocked: 11.5M ticks of search, 0.8M of proof)
    let left = budget.saturating_sub(*work);
    crate::internal::set_ticks_limit(&mut sub, (left / 4 * 3).min(left.saturating_sub(check)));
    crate::proof::init_captured_proof(&mut sub);
    crate::cuts::give(&mut sub, &constraints);
    sub.parent_stop = stop as *const AtomicBool as usize;
    sub.parent_ticks_base = *work;
    sub.parent_ticks = work as *mut u64 as usize;
    for i in 0..f.len() {
        // a tautology of the input is an empty slot of the formula: it says
        // nothing, and loaded as it stands it would be the empty clause
        if f.taut[i] {
            continue;
        }
        for &l in f.clause(i) {
            crate::internal::add(&mut sub, l);
        }
        crate::internal::add(&mut sub, 0);
    }
    let res = crate::internal::solve(&mut sub);
    *work = sub.parent_ticks_base.saturating_add(sub.statistics.work_clock());
    // a model of the helper is a model of the formula once it satisfies
    // every clause of it
    let mut model: Option<Vec<bool>> = None;
    // (the helper looks at its limit between two propagations, so it can
    // end a little past it: a check that no longer fits is not made)
    let checked = res == 10 && work.saturating_add(check) <= budget;
    if checked {
        *work += check;
        let mut m = vec![false; f.vars.max(0) as usize + 1];
        for v in 1..=f.vars {
            m[v as usize] = crate::internal::value(&mut sub, v) > 0;
        }
        let holds = (0..f.len()).all(|i| f.taut[i] || f.clause(i).iter().any(|&l| m[l.unsigned_abs() as usize] == (l > 0)));
        if holds {
            model = Some(m);
        }
    }
    let helper_conflicts = sub.statistics.conflicts;
    let kept = sub.cuts.s.kept;
    let analyses = sub.cuts.s.analyses;
    let lines = crate::proof::take_captured_proof(&mut sub);
    let log = crate::cuts::take_log(&mut sub);
    crate::internal::release(*sub);
    // (the pass's whole work so far goes into each line as `ticks`, read
    // when the line is printed: the proof of a refutation is work too)
    let tail = format!("constraints={} conflicts={} analyses={} learned={} lines={}", constraints.len(), helper_conflicts, analyses, kept, lines.len());
    if res == 10 {
        let status = if model.is_some() {
            "model"
        } else if checked {
            "model-refused"
        } else {
            "no-budget-for-model"
        };
        println!("c structplanes status={} {} ticks={}", status, tail, *work - before);
        return model;
    }
    if res != 20 {
        println!("c structplanes status=open {} ticks={}", tail, *work - before);
        return None;
    }
    let Some(mut w) = derived.proof.take() else {
        // a run without a proof file: the helper's word is the answer, once
        // the empty clause has its room (bead 8e2)
        if !derived.room_for(1) {
            println!("c structplanes status=no-room where=proof {} ticks={}", tail, *work - before);
            return None;
        }
        derived.add(&[], 0);
        derived.notes.push(format!("structplanes refuted {} ticks={}", tail, *work - before));
        println!("c structplanes status=refuted proof=none {} ticks={}", tail, *work - before);
        return None;
    };
    // The proof is work of the pass too and has to fit its limit. The
    // replay is one piece: its terms are counted first, and it is written
    // only when the limit covers it (a refutation whose proof does not fit
    // is no refutation: the search gets the formula as it would have).
    let replay: u64 = lines.iter().map(|l| l.len() as u64 + 1).sum::<u64>()
        + log
            .iter()
            .map(|e| {
                let clause = |s: &Src| match s {
                    Src::Clause(c) => c.len() as u64 + 2,
                    Src::Con(_) => 2,
                };
                4 + e.start.as_ref().map(clause).unwrap_or(0)
                    + 3 * e.start_fixes.len() as u64
                    + e.steps.iter().map(|st| clause(&st.src) + 3 * st.fixes.len() as u64 + 1).sum::<u64>()
                    + 3 * (e.drops.len() + e.lowered.len()) as u64
                    + e.lits.len() as u64
            })
            .sum::<u64>();
    // The recovered constraints' own proofs are work as well, and what they
    // cost is known before a line is written: the readers' plans, as the
    // count engine charges them (src/card.rs: a count's planned terms; a
    // column's pair lines and the terms of its sum). Review round 5: they
    // were measured in proof lines against a limit in ticks, and a column
    // of 200 literals was one line and 40,000 units of work.
    let recovered: u64 = sources
        .iter()
        .map(|src| match src {
            Source::Count(i) => reading.terms(*i).saturating_add(1),
            Source::Col(g, c) => {
                let col = &grids[*g].cols[*c];
                let n = col.lits.len() as u64;
                crate::gridread::col_lines(col).saturating_mul(3).saturating_add(n * n + 5 * n + 2)
            }
        })
        .fold(0u64, |a, b| a.saturating_add(b));
    if work.saturating_add(replay).saturating_add(recovered) > budget {
        derived.proof = Some(w);
        println!("c structplanes status=no-budget-for-proof {} ticks={}", tail, *work - before);
        return None;
    }
    // the room for the empty clause and its kept line, before the first
    // line of the refutation (bead 8e2)
    if !crate::structure::room_for(&mut derived.clauses, Some(&mut w), 1) {
        derived.proof = Some(w);
        println!("c structplanes status=no-room where=proof {} ticks={}", tail, *work - before);
        return None;
    }
    // paid before the writers run; what they count themselves goes nowhere
    // (the plan is the charge, as in the count engine)
    *work += recovered;
    let mut counted = 0u64;
    let mut ids: Vec<u64> = Vec::with_capacity(constraints.len() + log.len());
    let mut ok = true;
    let mut next_var = derived.last_var;
    for src in &sources {
        let id = match src {
            Source::Count(i) => reading.prove(*i, &mut w, &mut next_var, u64::MAX, &mut counted),
            Source::Col(g, c) => crate::gridread::prove_col(&grids[*g].cols[*c], &mut w, u64::MAX, &mut counted),
        };
        match id {
            Some(id) => ids.push(id),
            None => {
                ok = false;
                break;
            }
        }
    }
    derived.last_var = next_var;
    let mut written = 0u64;
    if ok {
        *work += replay;
        let mut next = 0usize;
        let mut result: std::io::Result<()> = Ok(());
        'lines: for (i, line) in lines.iter().enumerate() {
            while next < log.len() && log[next].at <= i {
                result = write_entry(&mut w, &log[next], &mut ids);
                next += 1;
                if result.is_err() {
                    break 'lines;
                }
            }
            if line.is_empty() {
                break;
            }
            if let Err(e) = w.rup(line) {
                result = Err(e);
                break;
            }
            written += 1;
        }
        while result.is_ok() && next < log.len() {
            result = write_entry(&mut w, &log[next], &mut ids);
            next += 1;
        }
        if result.is_ok() {
            match w.rup(&[]) {
                Ok(id) => {
                    derived.proof = Some(w);
                    derived.add(&[], id);
                    derived.notes.push(format!("structplanes refuted {} ticks={}", tail, *work - before));
                    println!("c structplanes status=refuted replayed={} {} ticks={}", written, tail, *work - before);
                    return None;
                }
                Err(_) => ok = false,
            }
        } else {
            ok = false;
        }
    }
    derived.proof = Some(w);
    let _ = ok;
    // the proof could not be written (the limit, or a write that failed):
    // no answer from the pass
    println!("c structplanes status=proof-failed {} ticks={}", tail, *work - before);
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structure::testing::{assert_no_empty_clause_without_its_room, formula, php};

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: the helper refutes the pigeons with one recovered
        // cardinality constraint a hole; the room for the empty clause and,
        // with a proof, its kept line is asked before the proof's first line
        // (and before the empty clause is handed over without a proof file)
        for n in [6, 9] {
            let f = formula(&php(n));
            let stop = AtomicBool::new(false);
            assert_no_empty_clause_without_its_room(&f, "structplanes", None, &|d| {
                let mut work = 0u64;
                let mut reading = crate::cardread::read(&f, u64::MAX, &mut work, &stop);
                let grids = crate::gridread::read(&f, u64::MAX, &mut work, &stop);
                let model = run(&f, &mut reading, &grids, d, 20_000, 30_000_000_000, &mut work, &stop, &|| false);
                assert!(model.is_none());
            });
        }
    }
}
