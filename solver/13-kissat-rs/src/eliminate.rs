// Port of src/eliminate.c (kissat 4.0.4).
//
// Bounded variable elimination (BVE) driver.
//
// PORT NOTE: the C file-local `eliminate` (static) clashes with the public
// kissat_eliminate after prefix-dropping; it is named `eliminate_inner` here
// (same pattern as flags.rs::activate_literal_inner).
// PORT NOTE (quirk ported): in eliminate_variables the C code declares an
// OUTER `unsigned last_round_eliminated = 0;` which is SHADOWED by a fresh
// `unsigned last_round_eliminated = 0;` inside the round loop, so the final
// `complete = !remain && !last_round_eliminated` always reads 0 from the
// outer one — i.e. completeness is decided by `!remain` alone.  Ported
// exactly (`last_round_eliminated_outer` stays 0).
// PORT NOTE: kissat_check_statistics is `#ifndef NDEBUG` — compiled out.
// PORT NOTE: GET (eliminations) is a COUNTER (real); phase messages print
// the count.  INC (gates_eliminated) targets a STATISTIC-tier counter (kept
// as a real, never-printed field); the METRICS-only *solver->gate_eliminated
// increment is compiled out (gate_eliminated is a bool in this build).

use crate::internal::{Solver, INVALID};
use crate::profile::Prof;
use crate::reference::Reference;
use crate::terminated;
use crate::watch::{watch_is_binary, watch_lit, watch_ref};

/// Port of `kissat_eliminating`.
pub fn eliminating(solver: &mut Solver) -> bool {
    if !solver.enabled.eliminate {
        return false;
    }
    if solver.statistics.clauses_irredundant == 0 {
        return false;
    }
    let conflicts = solver.statistics.conflicts;
    if solver.last.conflicts.reduce == conflicts {
        return false;
    }
    // Not in kissat: RL scheduler chokepoint (plan §2.3, `due(eliminate)`);
    // the "variables changed" test below stays stock.
    let limit = if solver.policy.on {
        crate::policy::effective_limit(solver, crate::policy::Timer::Eliminate)
    } else {
        solver.limits.eliminate.conflicts
    };
    if limit > conflicts {
        return false;
    }
    if solver.limits.eliminate.variables.eliminate < solver.statistics.variables_eliminate {
        return true;
    }
    solver.limits.eliminate.variables.subsume < solver.statistics.variables_subsume
}

// static inline double variable_score (kissat *, unsigned idx)
fn variable_score(solver: &Solver, idx: u32) -> f64 {
    let lit = crate::literal::lit(idx);
    let not_lit = crate::literal::not(lit);
    let occlim = solver.options.eliminateocclim as u64; // size_t occlim
    let mut pos = solver.watches[lit as usize].size() as u64;
    let mut neg = solver.watches[not_lit as usize].size() as u64;
    if pos > occlim {
        pos = occlim;
    }
    if neg > occlim {
        neg = occlim;
    }
    let prod = (pos * neg) as f64;
    let sum = (pos + neg) as f64;
    let occlim2 = occlim as f64 * occlim as f64;
    debug_assert!(prod <= occlim2);
    let score = prod - sum;
    debug_assert!(score <= occlim2);
    let relevancy = if solver.stable {
        crate::heap::get_heap_score(&solver.scores, idx)
    } else {
        solver.links[idx as usize].stamp as f64
    };
    relevancy + score - occlim2
}

// static inline update_variable_score + kissat_update_variable_score
/// Port of `kissat_update_variable_score`.
pub fn update_variable_score(solver: &mut Solver, idx: u32) {
    debug_assert!(solver.schedule.size != 0);
    let new_score = variable_score(solver, idx);
    crate::heap::update_heap(&mut solver.schedule, idx, -new_score);
}

// static inline void update_after_adding_stack (kissat *, unsigneds *stack)
// — only ever called with &solver->clause; iterated by index.
fn update_after_adding_stack(solver: &mut Solver) {
    debug_assert!(!solver.probing);
    if solver.schedule.size == 0 {
        return;
    }
    for i in 0..solver.clause.len() {
        let lit = solver.clause[i];
        update_variable_score(solver, crate::literal::idx(lit));
    }
}

// static inline void update_after_removing_variable (kissat *, unsigned idx)
fn update_after_removing_variable(solver: &mut Solver, idx: u32) {
    if solver.schedule.size == 0 {
        return;
    }
    debug_assert!(!solver.probing);
    let f = solver.flags[idx as usize];
    if f.fixed() {
        return;
    }
    debug_assert!(!f.eliminated());
    update_variable_score(solver, idx);
    if !crate::heap::heap_contains(&solver.schedule, idx) {
        crate::heap::push_heap(&mut solver.schedule, idx);
    }
}

// static inline void update_after_removing_clause (kissat *, clause *c,
//                                                  unsigned except)
fn update_after_removing_clause(solver: &mut Solver, ref_: Reference, except: u32) {
    if solver.schedule.size == 0 {
        return;
    }
    debug_assert!(solver.arena.clause(ref_).garbage());
    let size = solver.arena.clause(ref_).size();
    for i in 0..size {
        let lit = solver.arena.clause(ref_).lit(i);
        if lit != except {
            update_after_removing_variable(solver, crate::literal::idx(lit));
        }
    }
}

/// Port of `kissat_eliminate_binary`.
pub fn eliminate_binary(solver: &mut Solver, lit: u32, other: u32) {
    crate::watch::disconnect_binary(solver, other, lit);
    crate::clause::delete_binary(solver, lit, other);
    update_after_removing_variable(solver, crate::literal::idx(other));
}

/// Port of `kissat_eliminate_clause`.
pub fn eliminate_clause(solver: &mut Solver, ref_: Reference, lit: u32) {
    crate::clause::mark_clause_as_garbage(solver, ref_);
    update_after_removing_clause(solver, ref_, lit);
}

// static unsigned schedule_variables (kissat *)
fn schedule_variables(solver: &mut Solver) -> u32 {
    debug_assert!(solver.schedule.size == 0);

    crate::heap::resize_heap(&mut solver.schedule, solver.vars);

    let mut scheduled: u64 = 0; // size_t
    for idx in 0..solver.vars {
        let flags = solver.flags[idx as usize];
        if !flags.active() {
            continue;
        }
        if !flags.eliminate() {
            continue;
        }
        scheduled += 1;
        update_after_removing_variable(solver, idx);
    }
    debug_assert!(scheduled == crate::heap::size_heap(&solver.schedule) as u64);
    // #ifndef QUIET
    let active = solver.active;
    crate::print::phase(
        solver,
        "eliminate",
        solver.statistics.eliminations, // GET (eliminations)
        format_args!(
            "scheduled {} variables {:.0}%",
            scheduled,
            crate::format::percent(scheduled as f64, active as f64)
        ),
    );
    scheduled as u32
}

/// Port of `kissat_flush_units_while_connected`.
pub fn flush_units_while_connected(solver: &mut Solver) {
    let propagate = solver.propagate;
    let end_trail = solver.trail.len();
    debug_assert!(propagate <= end_trail);
    let units = end_trail - propagate;
    if units == 0 {
        return;
    }
    if !crate::propdense::dense_propagate(solver) {
        return;
    }
    // marking and flushing unit satisfied clauses
    let end_trail = solver.trail.len();
    let mut propagate = propagate;
    while propagate != end_trail {
        let unit = solver.trail[propagate];
        propagate += 1;
        let v = solver.watches[unit as usize];
        let begin = v.begin;
        let end = v.end;
        if begin == end {
            continue;
        }
        let mut q = begin;
        let mut p = begin;
        while p != end {
            // const watch watch = *q++ = *p++;
            let watch = solver.vectors.stack[p];
            solver.vectors.stack[q] = watch;
            q += 1;
            p += 1;
            if watch_is_binary(watch) {
                let other = watch_lit(watch);
                if solver.values[other as usize] == 0 {
                    update_after_removing_variable(solver, crate::literal::idx(other));
                }
            } else {
                let ref_ = watch_ref(watch);
                if !solver.arena.clause(ref_).garbage() {
                    eliminate_clause(solver, ref_, unit);
                }
                debug_assert!(solver.arena.clause(ref_).garbage());
                q -= 1;
            }
        }
        debug_assert!(q <= end);
        let flushed = end - q;
        if flushed == 0 {
            continue;
        }
        crate::vector::resize_vector(solver, unit, q - begin); // SET_END_OF_WATCHES
    }
}

// static void connect_resolvents (kissat *)
fn connect_resolvents(solver: &mut Solver) {
    debug_assert!(solver.clause.is_empty());
    let mut satisfied = false;
    for i in 0..solver.resolvents.len() {
        let other = solver.resolvents[i];
        if other == INVALID {
            if satisfied {
                satisfied = false;
            } else {
                let size = solver.clause.len();
                if size == 0 {
                    debug_assert!(!solver.inconsistent);
                    // CHECK_AND_ADD_EMPTY: compiled out (NDEBUG).
                    if solver.proof.is_some() {
                        crate::proof::add_empty_to_proof(solver);
                    }
                    solver.inconsistent = true;
                    break;
                } else if size == 1 {
                    let unit = solver.clause[0]; // PEEK_STACK (solver->clause, 0)
                    crate::assign::learned_unit(solver, unit);
                } else {
                    debug_assert!(size > 1);
                    // Not in kissat (src/room.rs): a large clause goes on
                    // the list of each of its literals here.  A push for
                    // which there is no memory at all is dropped
                    // (`Vectors::fallible`): the round ends right after this
                    // variable (eliminate_variable), and the lists are
                    // thrown away with it.  Not for a clause of two
                    // literals: its watches are the search's own.
                    solver.vectors.fallible = size > 2;
                    let _ = crate::clause::new_irredundant_clause(solver);
                    solver.vectors.fallible = false;
                    update_after_adding_stack(solver);
                }
            }
            solver.clause.clear();
        } else if !satisfied {
            let value = solver.values[other as usize];
            if value > 0 {
                satisfied = true;
            } else if value < 0 {
                // dropping now falsified literal
            } else {
                solver.clause.push(other);
            }
        }
    }
    solver.resolvents.clear();
}

// static void weaken_clauses (kissat *, unsigned lit)
fn weaken_clauses(solver: &mut Solver, lit: u32) {
    let not_lit = crate::literal::not(lit);

    debug_assert!(solver.values[lit as usize] == 0);

    let v = solver.watches[lit as usize];
    let (begin, end) = (v.begin, v.end);
    let mut p = begin;
    while p != end {
        let watch = solver.vectors.stack[p];
        p += 1;
        if watch_is_binary(watch) {
            let other = watch_lit(watch);
            let value = solver.values[other as usize];
            if value <= 0 {
                crate::weaken::weaken_binary(solver, lit, other);
            }
            eliminate_binary(solver, lit, other);
        } else {
            let ref_ = watch_ref(watch);
            if solver.arena.clause(ref_).garbage() {
                continue;
            }
            let mut satisfied = false;
            for &other in solver.arena.clause(ref_).lits() {
                let value = solver.values[other as usize];
                if value <= 0 {
                    continue;
                }
                satisfied = true;
                break;
            }
            if !satisfied {
                crate::weaken::weaken_clause(solver, lit, ref_);
            }
            eliminate_clause(solver, ref_, lit);
        }
    }
    crate::vector::release_vector(solver, lit); // RELEASE_WATCHES (*pos_watches)

    let optimize = solver.options.incremental == 0;
    let v = solver.watches[not_lit as usize];
    let (begin, end) = (v.begin, v.end);
    let mut p = begin;
    while p != end {
        let watch = solver.vectors.stack[p];
        p += 1;
        if watch_is_binary(watch) {
            let other = watch_lit(watch);
            let value = solver.values[other as usize];
            if !optimize && value <= 0 {
                crate::weaken::weaken_binary(solver, not_lit, other);
            }
            eliminate_binary(solver, not_lit, other);
        } else {
            let ref_ = watch_ref(watch);
            if solver.arena.clause(ref_).garbage() {
                continue;
            }
            let mut satisfied = false;
            for &other in solver.arena.clause(ref_).lits() {
                let value = solver.values[other as usize];
                if value <= 0 {
                    continue;
                }
                satisfied = true;
                break;
            }
            if !optimize && !satisfied {
                crate::weaken::weaken_clause(solver, not_lit, ref_);
            }
            eliminate_clause(solver, ref_, not_lit);
        }
    }
    if optimize && !solver.watches[not_lit as usize].empty() {
        crate::weaken::weaken_unit(solver, not_lit);
    }
    crate::vector::release_vector(solver, not_lit); // RELEASE_WATCHES (*neg_watches)

    flush_units_while_connected(solver);
}

// static void try_to_eliminate_all_variables_again (kissat *)
fn try_to_eliminate_all_variables_again(solver: &mut Solver) {
    for idx in 0..solver.vars {
        solver.flags[idx as usize].set_eliminate(true);
    }
    solver.limits.eliminate.variables.eliminate = 0;
}

// static void set_next_elimination_bound (kissat *, bool complete)
fn set_next_elimination_bound(solver: &mut Solver, complete: bool) {
    let max_bound = solver.options.eliminatebound as u32;
    let current_bound = solver.bounds.eliminate.additional_clauses;
    debug_assert!(current_bound <= max_bound);

    if complete {
        if current_bound == max_bound {
            crate::print::phase(
                solver,
                "eliminate",
                solver.statistics.eliminations, // GET (eliminations)
                format_args!("completed maximum elimination bound {}", current_bound),
            );
            solver.limits.eliminate.variables.eliminate =
                solver.statistics.variables_eliminate;
            solver.limits.eliminate.variables.subsume = solver.statistics.variables_subsume;
            // #ifndef QUIET
            let first = solver.bounds.eliminate.max_bound_completed == 0;
            solver.bounds.eliminate.max_bound_completed += 1;
            crate::report::report(solver, !first, if first { '!' } else { ':' });
        } else {
            let next_bound = if current_bound == 0 {
                1
            } else {
                std::cmp::min(2 * current_bound, max_bound)
            };
            crate::print::phase(
                solver,
                "eliminate",
                solver.statistics.eliminations,
                format_args!(
                    "completed elimination bound {} next {}",
                    current_bound, next_bound
                ),
            );
            solver.bounds.eliminate.additional_clauses = next_bound;
            try_to_eliminate_all_variables_again(solver);
            crate::report::report(solver, false, '^'); // REPORT (0, '^')
        }
    } else {
        crate::print::phase(
            solver,
            "eliminate",
            solver.statistics.eliminations,
            format_args!("incomplete elimination bound {}", current_bound),
        );
    }
}

// static bool can_eliminate_variable (kissat *, unsigned idx)
fn can_eliminate_variable(solver: &Solver, idx: u32) -> bool {
    let flags = solver.flags[idx as usize];

    if !flags.active() {
        return false;
    }
    if !flags.eliminate() {
        return false;
    }
    // Not in kissat: a column of the parity engine stays (src/gauss.rs)
    if solver.gauss.frozen.get(idx as usize).copied().unwrap_or(false) {
        return false;
    }
    // Not in kissat: so does a variable frozen for assumptions (src/assume.rs)
    if flags.frozen() {
        return false;
    }
    // Not in kissat: nor is a real unknown that is kept (src/guide.rs; off by default)
    if solver.guide.protect && crate::guide::prefers(solver, idx) {
        return false;
    }

    true
}

// static bool eliminate_variable (kissat *, unsigned idx)
fn eliminate_variable(solver: &mut Solver, idx: u32) -> bool {
    debug_assert!(!solver.inconsistent);
    debug_assert!(can_eliminate_variable(solver, idx));

    solver.flags[idx as usize].set_eliminate(false);

    let mut lit: u32 = 0;
    if !crate::resolve::generate_resolvents(solver, idx, &mut lit) {
        return false;
    }
    // Not in kissat (src/room.rs): room for what this elimination adds is
    // taken before it adds the first thing, because none of it can be left
    // half done.  Without it the variable stays, and the round is over.
    if !room_for_this_elimination(solver, lit) {
        solver.resolvents.clear();
        crate::room::must_stop(solver);
        return false;
    }
    // Not in kissat: a variable that goes while two clauses make it equal to
    // another is replaced by that one, for the count by role (src/roles.rs;
    // off by default)
    if solver.roles.follow {
        crate::roles::eliminating(solver, idx);
    }
    connect_resolvents(solver);
    if solver.vectors.failed {
        // a list could not grow for one of the new clauses: no further
        // variable is eliminated on lists that are not whole
        solver.vectors.failed = false;
        crate::room::must_stop(solver);
    }
    if !solver.inconsistent {
        weaken_clauses(solver, lit);
    }
    solver.statistics.eliminated += 1; // INC (eliminated)
    crate::flags::mark_eliminated_variable(solver, idx);
    if solver.gate_eliminated {
        solver.statistics.gates_eliminated += 1; // INC (gates_eliminated): STATISTIC kept
        // METRICS-only *solver->gate_eliminated += 1 — compiled out.
    }
    true
}

/// Not in kissat (src/room.rs; bead qu3.4).  A store was full and could not
/// double.  kissat keeps what a round removes until the round is over: the
/// removed clauses stay in the clause store as garbage, and a list that
/// grew leaves its old place in the watch store as a hole.  On
/// `pj2002_k500` with 30 GB that was 92% of an 8 GiB clause store and 65%
/// of an 8 GiB watch store when the run died asking for 16.
///
/// So, between two variables, when nothing is half done:
///   - if an eighth of the clause store is garbage, the round's collection
///     is done now: the clauses are taken off their lists, the store is
///     compacted, and they are put back, as at the start of a round;
///   - if half of the watch store is holes, it is compacted too, once in a
///     round.  (Not more often: the compaction also takes away the spare
///     room at the end of each list, a list that grows next moves and
///     doubles again, and the holes are back after a few variables.  Seen:
///     332 compactions for 49,000 variables.)
/// After either the round goes on as if nothing had been refused.  When
/// neither is worth doing and a store had to take from the reserve, memory
/// is short for real: the poll after this call ends the round, and
/// elimination is off for the rest of the run.
fn make_room_in_round(solver: &mut Solver) {
    debug_assert!(!solver.watching);
    debug_assert!(solver.level == 0);
    solver.room.mark_gentle = crate::room::gentle();
    if solver.room.stop {
        return; // something is unfinished: no going on
    }
    let ward = crate::arena::BYTES_PER_WARD as u64;
    let held = solver.arena.size_wards() * ward;
    let garbage = solver.statistics.arena_garbage;
    let mut made = false;
    if held != 0 && garbage >= held / 8 {
        crate::room::trace(solver, "eliminate-sweep");
        crate::watch::flush_large_connected(solver);
        crate::collect::dense_collect(solver);
        // from here a "no" is a new one: the clauses go back on their lists
        // (into the places they had), and if even that finds no room the
        // round ends with `stop` set, because not all of them are connected
        solver.room.mark = crate::room::refusals();
        crate::watch::connect_irredundant_large_clauses(solver);
        made = true;
    }
    let entries = solver.vectors.stack.len() as u64;
    let holes = solver.vectors.usable;
    if !solver.room.stop && !solver.room.defragged && entries != 0 && holes >= entries / 2 {
        // the compaction takes memory of its own for a moment; it runs
        // only when that is well inside what is left
        if crate::collect::room_to_defrag(solver) {
            crate::room::trace(solver, "eliminate-defrag");
            crate::collect::defrag_watches(solver);
            solver.room.defragged = true;
            made = true;
        }
    }
    if made && !solver.room.stop {
        solver.room.mark = crate::room::refusals();
        solver.room.mark_gentle = crate::room::gentle();
        solver.room.swept += 1;
        crate::room::trace(solver, "eliminate-made-room");
    }
}

/// Not in kissat: what elimination takes at once for tables of its own, in
/// bytes.  A list that is filled by `push` can hold twice its length, so
/// each such list counts twice.  For every variable: the schedule (a place
/// and a score, 12 bytes, and the heap, 4, pushed) and the definition
/// checker's table (up to 8): 32.  For every irredundant clause: the
/// subsumption's candidates (4, pushed) with their sorted copy (4) and the
/// clauses it shortens to two literals (8, pushed): 32.  And a megabyte
/// for the buffer of one variable's resolvents: up to 2,016 of them (the
/// limit on a variable's clauses and the most that may be added), 100
/// literals each at the most.  What it adds to the two stores is not in
/// here: they say so themselves when they cannot grow.
fn bytes_at_entry(solver: &Solver) -> u64 {
    32 * solver.vars as u64 + 32 * solver.statistics.clauses_irredundant + (1 << 20)
}

/// Not in kissat (src/room.rs; review round 9).  What the elimination of
/// one variable adds: its resolvents to the clause store, and the clauses
/// it removes to the stack kept for the model.  A clause that is being made
/// and a model that is being recorded cannot be left half done, and what is
/// needed at the moment can be more than all the memory that is left.  So
/// the room is taken here, before anything is added; false when there is
/// none.  With the room already there (the usual case) this only adds up
/// sizes.
fn room_for_this_elimination(solver: &mut Solver, lit: u32) -> bool {
    // the clause store: every resolvent of three literals or more, at its
    // length before literals that are false by now are dropped
    let mut wards = 0u64;
    let mut size = 0u32;
    for &other in solver.resolvents.iter() {
        if other == INVALID {
            if size >= 3 {
                wards += (crate::clause::bytes_of_clause(size) / crate::arena::BYTES_PER_WARD) as u64;
            }
            size = 0;
        } else {
            size += 1;
        }
    }
    if wards != 0 && !crate::arena::try_room(solver, wards) {
        return false;
    }
    // the stack for the model, as weaken_clauses fills it: every clause of
    // this literal (its witness and its other literals: as many entries as
    // it has literals), and for the other literal one entry in all, or its
    // clauses too in the incremental mode.  (Counting both sides always
    // took 1.6 MB for a variable in 100,000 clauses of one side where one
    // entry is written: review round 11.)
    let both = solver.options.incremental != 0;
    let mut entries = 1usize;
    for (k, side) in [lit, crate::literal::not(lit)].into_iter().enumerate() {
        if k == 1 && !both {
            break;
        }
        let v = solver.watches[side as usize];
        for p in v.begin..v.end {
            let watch = solver.vectors.stack[p];
            if watch_is_binary(watch) {
                entries += 2;
            } else {
                let c = solver.arena.clause(watch_ref(watch));
                if !c.garbage() {
                    entries += c.size() as usize;
                }
            }
        }
    }
    crate::room::try_make_room(&mut solver.extend, entries)
}

// static void eliminate_variables (kissat *)
fn eliminate_variables(solver: &mut Solver) {
    crate::print::very_verbose(
        solver,
        format_args!(
            "trying to eliminate variables with bound {}",
            solver.bounds.eliminate.additional_clauses
        ),
    );
    debug_assert!(!solver.inconsistent);
    // #ifndef QUIET
    let before = solver.active;
    let mut eliminated: u32 = 0;
    let mut tried: u64 = 0;
    // QUIRK ported: outer counter is shadowed in the loop and stays 0.
    let last_round_eliminated_outer: u32 = 0;

    // SET_EFFORT_LIMIT (resolution_limit, eliminate, eliminate_resolutions)
    let resolution_limit =
        crate::set_effort_limit!(solver, eliminate, eliminateeffort, eliminate_resolutions);

    let mut complete: bool;
    let mut round: i32 = 0;

    let forward = solver.options.forward != 0;

    loop {
        round += 1;
        solver.room.defragged = false; // not in kissat: see make_room_in_round
        // Not in kissat (src/room.rs): the room asked for when the step
        // began may be taken by now (the stores grew in the round before).
        // A later round asks again before its subsumption takes its lists;
        // refused, no further round starts.
        if round > 1 && crate::room::ask(32 * solver.statistics.clauses_irredundant).is_err() {
            break;
        }

        if forward {
            let propagate = solver.propagate;
            complete = crate::forward::forward_subsume_during_elimination(solver);
            if solver.inconsistent {
                break;
            }
            crate::watch::flush_large_connected(solver);
            crate::watch::connect_irredundant_large_clauses(solver);
            solver.propagate = propagate;
            flush_units_while_connected(solver);
            if solver.inconsistent {
                break;
            }
        } else {
            crate::watch::connect_irredundant_large_clauses(solver);
            complete = true;
        }

        // Not in kissat (src/room.rs): memory ran short in the subsumption
        // or while the clauses were connected (then not all of them are).
        // The round ends before it schedules a variable.
        // The schedule asks again right before it is made, for the same
        // reason: putting the clauses on their lists can have taken the
        // room that was there when the step began (review round 4: 15,000
        // long clauses did, and the heap's allocation failed).
        let last_round_scheduled = if crate::room::stopping(solver)
            || crate::room::ask(24 * solver.vars as u64).is_err()
        {
            complete = false;
            0
        } else {
            schedule_variables(solver)
        };
        crate::room::trace(solver, "eliminate-round-scheduled");
        {
            let active = solver.active;
            crate::print::very_verbose(
                solver,
                format_args!(
                    "scheduled {} variables {:.0}% to eliminate in round {}",
                    last_round_scheduled,
                    crate::format::percent(last_round_scheduled as f64, active as f64),
                    round
                ),
            );
        }

        let mut last_round_eliminated: u32 = 0; // shadows the outer (C quirk)

        while !solver.inconsistent && !crate::heap::empty_heap(&solver.schedule) {
            // Not in kissat: a store could not double.  Most of what fills
            // them in a round is what the round has removed already.
            if crate::room::gentle() != solver.room.mark_gentle || crate::room::stopping(solver) {
                make_room_in_round(solver);
            }
            if terminated!(solver, eliminate_terminated_1) {
                complete = false;
                break;
            }
            let idx = crate::heap::pop_max_heap(&mut solver.schedule);
            if !can_eliminate_variable(solver, idx) {
                continue;
            }
            if solver.statistics.eliminate_resolutions > resolution_limit {
                crate::print::extremely_verbose(
                    solver,
                    format_args!(
                        "eliminate round {} hits resolution limit {} at {} resolutions",
                        round, resolution_limit, solver.statistics.eliminate_resolutions
                    ),
                );
                complete = false;
                break;
            }
            tried += 1;
            if eliminate_variable(solver, idx) {
                last_round_eliminated += 1;
            }
            if solver.inconsistent {
                break;
            }
            flush_units_while_connected(solver);
        }

        if last_round_eliminated != 0 {
            complete = false;
            eliminated += last_round_eliminated;
        }

        if !solver.inconsistent {
            crate::watch::flush_large_connected(solver);
            crate::collect::dense_collect(solver);
        }

        crate::print::phase(
            solver,
            "eliminate",
            solver.statistics.eliminations,
            format_args!(
                "eliminated {} variables {:.0}% in round {}",
                last_round_eliminated,
                crate::format::percent(
                    last_round_eliminated as f64,
                    last_round_scheduled as f64
                ),
                round
            ),
        );
        crate::report::report(solver, last_round_eliminated == 0, 'e');

        if solver.inconsistent {
            break;
        }
        crate::heap::release_heap(&mut solver.schedule);
        if complete {
            break;
        }
        if round == solver.options.eliminaterounds {
            break;
        }
        if solver.statistics.eliminate_resolutions > resolution_limit {
            break;
        }
        if terminated!(solver, eliminate_terminated_2) {
            break;
        }
    }

    let remain = crate::heap::size_heap(&solver.schedule) as u32;
    crate::heap::release_heap(&mut solver.schedule);
    // #ifndef QUIET
    {
        let active = solver.active;
        crate::print::very_verbose(
            solver,
            format_args!(
                "eliminated {} variables {:.0}% of {} tried ({} remain {:.0}%)",
                eliminated,
                crate::format::percent(eliminated as f64, tried as f64),
                tried,
                remain,
                crate::format::percent(remain as f64, active as f64)
            ),
        );
        crate::print::phase(
            solver,
            "eliminate",
            solver.statistics.eliminations,
            format_args!(
                "eliminated {} variables {:.0}% out of {} in {} rounds",
                eliminated,
                crate::format::percent(eliminated as f64, before as f64),
                before,
                round
            ),
        );
    }
    if !solver.inconsistent {
        let complete = remain == 0 && last_round_eliminated_outer == 0;
        set_next_elimination_bound(solver, complete);
        if !complete {
            let mut dropped: u32 = 0;
            for idx in 0..solver.vars {
                let f = &mut solver.flags[idx as usize];
                if f.eliminate() {
                    f.set_eliminate(false);
                    dropped += 1;
                }
            }
            crate::print::very_verbose(
                solver,
                format_args!("dropping {} eliminate candidates", dropped),
            );
        }
    }
}

// static void init_map_and_kitten (kissat *)
fn init_map_and_kitten(solver: &mut Solver) {
    if solver.options.definitions == 0 {
        return;
    }
    debug_assert!(solver.kitten.is_none());
    solver.kitten = Some(crate::kitten::kitten_embedded());
}

// static void reset_map_and_kitten (kissat *)
fn reset_map_and_kitten(solver: &mut Solver) {
    if let Some(kitten) = solver.kitten.take() {
        crate::kitten::kitten_release(kitten);
    }
}

// static void eliminate (kissat *) — renamed, see module PORT NOTE.
fn eliminate_inner(solver: &mut Solver) {
    crate::backtrack::backtrack_propagate_and_flush_trail(solver);
    debug_assert!(!solver.inconsistent);
    // STOP_SEARCH_AND_START_SIMPLIFIER (eliminate)
    crate::profile::stop_search_and_start_simplifier_checked(solver, Prof::eliminate);
    crate::print::phase(
        solver,
        "eliminate",
        solver.statistics.eliminations,
        format_args!(
            "elimination limit of {} conflicts hit",
            solver.limits.eliminate.conflicts
        ),
    );
    // Not in kissat (src/room.rs): without room for its tables the step is
    // skipped, and one that was cut short for memory stays off
    let bytes = bytes_at_entry(solver);
    if crate::room::enter(solver, crate::room::Step::Eliminate, bytes) {
        init_map_and_kitten(solver);
        crate::room::trace(solver, "eliminate-start");
        crate::dense::enter_dense_mode(solver, None);
        eliminate_variables(solver);
        crate::room::trace(solver, "eliminate-before-sparse");
        crate::dense::resume_sparse_mode(solver, true, None);
        crate::room::trace(solver, "eliminate-end");
        reset_map_and_kitten(solver);
        crate::room::leave(solver);
    }
    // kissat_check_statistics: compiled out (NDEBUG).
    // STOP_SIMPLIFIER_AND_RESUME_SEARCH (eliminate)
    crate::profile::stop_simplifier_and_resume_search_checked(solver, Prof::eliminate);
}

/// Port of `kissat_eliminate`.
pub fn eliminate(solver: &mut Solver) -> i32 {
    debug_assert!(!solver.inconsistent);
    solver.statistics.eliminations += 1; // INC (eliminations)
    eliminate_inner(solver);
    crate::classify::classify(solver);
    // UPDATE_CONFLICT_LIMIT (eliminate, eliminations, NLOG2N, true)
    crate::update_conflict_limit!(
        solver,
        eliminate,
        eliminateint,
        eliminations,
        |n| crate::kimits::nlogpown(n, 2),
        true
    );
    solver.last.ticks.eliminate = solver.statistics.search_ticks;
    if solver.inconsistent {
        20
    } else {
        0
    }
}
