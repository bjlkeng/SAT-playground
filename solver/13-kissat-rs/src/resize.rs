// Port of src/resize.c (kissat 4.0.4).
//
// PORT NOTES:
//  - CREALLOC_* (calloc + copy) → Vec::resize with zeroed/default tails;
//    NREALLOC_* (realloc, tail uninitialized in C, always written before
//    read) → Vec::resize with default tails too (semantically identical).
//    Capacity policy is free per CONVENTIONS.md; only the enlarge cadence of
//    kissat_enlarge_variables (power-of-two doubling) is observable and is
//    ported exactly.
//  - reallocate_trail: the C trail is a fixed preallocated array with a
//    `propagate` cursor pointer; the port's trail is a Vec plus the
//    `propagate` index (internal.rs), so reallocation preserves the cursor
//    by construction and needs no code.
//  - decrease_size truncates (NREALLOC to the smaller size keeps the prefix).

use crate::internal::Solver;

/// Port of `kissat_increase_size`.
pub fn increase_size(solver: &mut Solver, new_size: u32) {
    debug_assert!(solver.vars <= new_size);
    let old_size = solver.size;
    if old_size >= new_size {
        return;
    }

    let n = new_size as usize;

    // Not in kissat (src/room.rs): each table is taken at exactly the new
    // size, as the C's realloc takes it.  `Vec::resize` alone grows a full
    // table to twice what it holds: for 8 million variables whose tables
    // were full, one new variable asked 512 MB for the watch table where
    // the next power of two needs 12 MB more (review round 11), and
    // `room_for_a_variable` below asks for the sizes this function takes.
    fn exactly<T: Clone>(table: &mut Vec<T>, n: usize, value: T) {
        if n > table.len() {
            table.reserve_exact(n - table.len());
        }
        table.resize(n, value);
    }

    // CREALLOC_VARIABLE_INDEXED (assigned, assigned);
    exactly(&mut solver.assigned, n, Default::default());
    // CREALLOC_VARIABLE_INDEXED (flags, flags);
    exactly(&mut solver.flags, n, Default::default());
    // NREALLOC_VARIABLE_INDEXED (links, links);
    exactly(&mut solver.links, n, Default::default());

    // CREALLOC_LITERAL_INDEXED (mark, marks);
    exactly(&mut solver.marks, 2 * n, 0);
    // CREALLOC_LITERAL_INDEXED (value, values);
    exactly(&mut solver.values, 2 * n, 0);
    // CREALLOC_LITERAL_INDEXED (watches, watches);
    exactly(&mut solver.watches, 2 * n, Default::default());

    // reallocate_trail (solver, old_size, new_size): the C trail is a fixed
    // array of `size` entries so PUSH_ARRAY is an unchecked store; keep the
    // Vec's capacity at >= size so assign.rs can push unchecked too.
    if solver.trail.capacity() < n {
        let len = solver.trail.len();
        solver.trail.reserve_exact(n - len);
    }
    debug_assert!(solver.trail.capacity() >= n);
    crate::heap::resize_heap(&mut solver.scores, new_size); // kissat_resize_heap (SCORES)
    crate::phases::increase_phases(solver, new_size);

    solver.size = new_size;
}

/// Port of `kissat_decrease_size`.
pub fn decrease_size(solver: &mut Solver) {
    let old_size = solver.size;
    let new_size = solver.vars;
    let _ = old_size;

    let n = new_size as usize;

    // NREALLOC_VARIABLE_INDEXED (assigned/flags/links);
    solver.assigned.truncate(n);
    solver.flags.truncate(n);
    solver.links.truncate(n);

    // NREALLOC_LITERAL_INDEXED (marks/values/watches);
    solver.marks.truncate(2 * n);
    solver.values.truncate(2 * n);
    solver.watches.truncate(2 * n);

    // reallocate_trail (solver, old_size, new_size): no-op (see PORT NOTES).
    crate::heap::resize_heap(&mut solver.scores, new_size); // grow-only: no-op here
    crate::phases::decrease_phases(solver, new_size);

    solver.size = new_size;
}

/// The size `kissat_enlarge_variables` gives the tables when they have
/// `old_size` slots and `new_vars` variables are wanted: the next power of
/// two.
fn enlarged_size(old_size: u64, new_vars: u64) -> u64 {
    if old_size == 0 {
        return new_vars;
    }
    // kissat_is_power_of_two (old_size)
    let mut ns: u64 = if old_size & (old_size - 1) == 0 {
        debug_assert!(old_size <= u32::MAX as u64 / 2);
        2 * old_size
    } else {
        debug_assert!(old_size > 1);
        2
    };
    while ns < new_vars {
        debug_assert!(ns <= u32::MAX as u64 / 2);
        ns *= 2;
    }
    ns
}

/// Port of `kissat_enlarge_variables`.
pub fn enlarge_variables(solver: &mut Solver, new_vars: u32) {
    if solver.vars >= new_vars {
        return;
    }
    debug_assert!(new_vars <= crate::literal::INTERNAL_MAX_VAR + 1);
    let old_size = solver.size as u64;
    if old_size < new_vars as u64 {
        let new_size = enlarged_size(old_size, new_vars as u64);
        increase_size(solver, new_size as u32);
    }
    solver.vars = new_vars;
}

/// Not in kissat (src/room.rs): whether a step may make one more variable.
/// Yes while the tables have a free slot.  When they are full, one more
/// variable doubles every table that has a slot for each variable or
/// literal (`increase_size` above; about 85 bytes a slot, 5.7 GiB for 67
/// million slots), so the step asks first and makes no variable when the
/// answer is no.
pub fn room_for_a_variable(solver: &Solver) -> bool {
    let old = solver.size as u64;
    if (solver.vars as u64) < old {
        return true;
    }
    let new = enlarged_size(old, solver.vars as u64 + 1);
    use std::mem::size_of;
    // the tables of `increase_size`, in bytes a slot
    let tables: [u64; 12] = [
        size_of::<crate::internal::Assigned>() as u64,
        size_of::<crate::flags::Flags>() as u64,
        size_of::<crate::queue::Links>() as u64,
        2,                                               // marks, a literal each
        2,                                               // values
        2 * size_of::<crate::watch::Watches>() as u64, // watches
        4,                                               // the trail
        4,                                               // the heap of scores: places
        8,                                               // and scores
        1,                                               // phases: best,
        1,                                               // saved,
        1,                                               // target
    ];
    let mut bytes = 0u64;
    for per_slot in tables {
        bytes += crate::room::growth(old * per_slot, new * per_slot);
    }
    crate::room::ask(bytes).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Not in kissat (src/room.rs; review round 11): the tables with a slot
    /// for every variable are taken at exactly the new size, also when they
    /// were full at a size that is no power of two (as after a file's header
    /// reserved them).  Grown by `Vec::resize` alone they would hold twice
    /// the old size, and the question before a new variable is made asks
    /// only for the new size.
    #[test]
    fn the_tables_of_the_variables_grow_to_exactly_the_new_size() {
        let mut solver = crate::internal::init();
        increase_size(&mut solver, 1000);
        assert_eq!(solver.size, 1000);
        assert_eq!(solver.assigned.capacity(), 1000);
        assert_eq!(solver.watches.capacity(), 2000);
        let new = enlarged_size(1000, 1001);
        assert_eq!(new, 1024, "the next power of two");
        increase_size(&mut solver, new as u32);
        assert_eq!(solver.assigned.capacity(), 1024, "not twice the old size");
        assert_eq!(solver.flags.capacity(), 1024);
        assert_eq!(solver.links.capacity(), 1024);
        assert_eq!(solver.marks.capacity(), 2048);
        assert_eq!(solver.values.capacity(), 2048);
        assert_eq!(solver.watches.capacity(), 2048);
        assert_eq!(solver.phases.saved.capacity(), 1024);
        assert!(room_for_a_variable(&solver), "a free slot needs no question");
    }
}
