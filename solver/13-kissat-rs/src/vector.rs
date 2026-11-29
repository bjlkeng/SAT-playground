// Port of src/vector.h + src/vector.c + src/inlinevector.h (kissat 4.0.4).
//
// Build configuration: 64-bit, COMPACT **not** defined.  The C
// `struct vector` holds raw begin/end pointers into the shared vectors stack
// (solver->vectors.stack); this port stores *word offsets* instead.
// Consequences (all semantics-preserving):
//
//  - fix_vector_pointers_after_moving_stack becomes a no-op (offsets are
//    stable across reallocation); the surrounding INC/phase effects remain.
//  - The C "null vector" test `!vector->begin` maps to `begin == 0`:
//    stack word 0 is a reserved sentinel (kissat_push_vectors pushes a 0
//    entry on first use, and defrag compacts starting at offset 1), so no
//    live vector ever begins at offset 0.
//
// The C stack growth policy (ENLARGE_STACK doubling from an initial capacity
// of BYTES_PER_ELEMENT == sizeof (unsigned) == 4 entries; SHRINK_STACK to
// the power-of-two ceiling) is replicated via an explicit `capacity` mirror,
// because FULL_STACK decides whether kissat_push_vectors appends in place or
// relocates+doubles the vector, which changes hole layout and `usable`
// accounting and hence defrag timing — all trajectory-relevant.
//
// PORT NOTES:
//  - Vectors are identified by the literal owning the watch list
//    (solver.watches[lit]); watches are the only users of `vector` in kissat.
//  - INC (vectors_enlarged) / INC (defragmentations) are METRIC counters,
//    compiled out in the reference build; GET (...) in the phase calls yields
//    UINT64_MAX ("no count" in kissat_phase) — hardcoded u64::MAX.
//  - RADIX_SORT rank in C is the absolute begin *address* (uintptr_t);
//    ranking by the begin offset yields the identical order (single shared
//    base).  Pass structure may differ in skipped high bytes only; the
//    resulting permutation is identical.
//  - START/STOP (defrag) and (radix) map to crate::profile::
//    {start,stop}_checked, which carry the C macros' GET_OPTION (profile)
//    level guard.
//  - CHECK_VECTORS / kissat_check_vectors: not defined in the reference
//    build; no-ops, omitted.

use crate::internal::Solver;

pub const LD_MAX_VECTORS: u32 = 48; // sizeof (word) == 8, non-COMPACT
pub const MAX_VECTORS: u64 = 1u64 << LD_MAX_VECTORS;

pub const INVALID_VECTOR_ELEMENT: u32 = u32::MAX;


// kissat_log2_ceiling_of_word (utilities.h).
#[inline]
fn log2_ceiling_u64(x: u64) -> u32 {
    if x == 0 {
        return 0;
    }
    let floor = 63 - x.leading_zeros();
    floor + if x != (1u64 << floor) { 1 } else { 0 }
}

// kissat_percent (utilities.h).
#[inline]
fn percent(a: f64, b: f64) -> f64 {
    if b != 0.0 {
        100.0 * a / b
    } else {
        0.0
    }
}

/// C `struct vector` (non-COMPACT: begin/end pointers) as word offsets into
/// Vectors::stack.  `begin == 0` encodes the C NULL begin ("null vector").
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Vector {
    pub begin: usize,
    pub end: usize,
}

impl Vector {
    /// kissat_size_vector.
    #[inline]
    pub fn size(&self) -> usize {
        self.end - self.begin
    }
    /// kissat_empty_vector.
    #[inline]
    pub fn empty(&self) -> bool {
        self.end == self.begin
    }
    /// C `!vector->begin` (null pointer test).
    #[inline]
    pub fn is_null(&self) -> bool {
        self.begin == 0
    }
    /// kissat_last_vector_pointer, as a word offset.
    #[inline]
    pub fn last_offset(&self) -> usize {
        debug_assert!(!self.empty());
        self.end - 1
    }
}

/// C `struct vectors`: the shared u32 stack backing every watch list plus the
/// count of usable (INVALID-marked) holes.
pub struct Vectors {
    pub stack: crate::uvec::UVec<u32>,
    /// CAPACITY_STACK mirror (entries); see module PORT NOTES.
    capacity: usize,
    pub usable: u64, // C: size_t usable
    /// Not in kissat (src/room.rs).  While this is set, a push that needs
    /// the store to grow and finds no memory for it is dropped, and `failed`
    /// is set, where otherwise the run ends.  Set only around pushes that
    /// may be lost: the lists of large clauses that a step builds for
    /// itself and throws away when it winds down (every clause on the list
    /// of each of its literals).  Never around a watch of the search: a
    /// lost watch would be a wrong answer.  One list that moves to the end
    /// of the store can be larger than all that is left (review round 9).
    pub fallible: bool,
    pub failed: bool,
}

impl Default for Vectors {
    fn default() -> Self {
        Self::new()
    }
}

impl Vectors {
    pub fn new() -> Self {
        Vectors {
            stack: crate::uvec::UVec::new(),
            capacity: 0,
            usable: 0,
            fallible: false,
            failed: false,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    #[inline]
    fn full(&self) -> bool {
        self.stack.len() == self.capacity // FULL_STACK
    }

    /// The capacity after one ENLARGE_STACK step (doubling; initial capacity
    /// 4 entries).
    fn doubled(capacity: usize) -> usize {
        if capacity != 0 {
            2 * capacity
        } else {
            4 // ENLARGE_STACK quirk: BYTES_PER_ELEMENT == sizeof (unsigned)
        }
    }

    /// One ENLARGE_STACK step.
    fn enlarge_stack(&mut self) {
        if !self.enlarge_to(Self::doubled(self.capacity)) {
            crate::room::out_of_memory(Self::doubled(self.capacity) as u64 * 4);
        }
    }

    /// The store grows to `new_capacity` entries; false when there is no
    /// memory for that and the push at hand may be dropped (`fallible`).
    /// Otherwise the run ends there, and the line it prints says which step
    /// ran (src/room.rs).
    fn enlarge_to(&mut self, new_capacity: usize) -> bool {
        debug_assert!(new_capacity > self.capacity);
        let len = self.stack.len();
        if self.stack.try_reserve_exact(new_capacity - len).is_err() {
            if self.fallible {
                self.failed = true;
                return false;
            }
            crate::room::out_of_memory(new_capacity as u64 * 4);
        }
        self.capacity = new_capacity;
        true
    }

    /// `*stack->end++ = e` when `!full()`: the capacity mirror guarantees
    /// room, so skip Vec::push's grow check (it was a visible share of
    /// propagate's instructions through watch_large_delayed).
    #[inline(always)]
    pub fn push_unchecked(&mut self, e: u32) {
        let len = self.stack.len();
        debug_assert!(len < self.capacity && len < self.stack.capacity());
        unsafe {
            std::ptr::write(self.stack.as_mut_ptr().add(len), e);
            self.stack.set_len(len + 1);
        }
    }

    /// PUSH_STACK on the shared stack (sentinel push only).
    fn push_stack(&mut self, e: u32) {
        if self.full() {
            self.enlarge_stack();
        }
        self.stack.push(e);
    }

    /// SHRINK_STACK (stack.h) for the unsigned stack.
    fn shrink_stack(&mut self) {
        if self.full() {
            return;
        }
        let old_bytes = self.capacity * 4;
        let old_size = self.stack.len();
        if old_size == 0 {
            self.stack = Default::default(); // kissat_free + INIT_STACK
            self.capacity = 0;
            return;
        }
        if old_bytes <= 8 {
            return; // OLD_BYTES <= sizeof (void *)
        }
        let new_capacity = 1usize << log2_ceiling_u64(old_size as u64);
        let new_bytes = new_capacity * 4;
        // Not in kissat (src/room.rs): `>=` for kissat's `==`.  A store that
        // grew by less than a doubling holds no power of two, and the power
        // of two above its size can be more than it holds: then there is
        // nothing to give back (and the capacity recorded here must never
        // be more than what is held).
        if new_bytes >= old_bytes {
            return;
        }
        self.stack.shrink_to(new_capacity);
        self.capacity = new_capacity;
    }

    /// kissat_inc_usable.
    #[inline]
    pub fn inc_usable(&mut self) {
        self.usable += 1;
    }
    /// kissat_add_usable.
    #[inline]
    pub fn add_usable(&mut self, inc: u64) {
        self.usable += inc;
    }
    /// kissat_dec_usable.
    #[inline]
    pub fn dec_usable(&mut self) {
        debug_assert!(self.usable > 0);
        self.usable -= 1;
    }
}

/// The shared stack is full: it grows, as kissat's does when there is room
/// for that.  Apart from `enlarge_vector` so that the usual path (a list
/// that moves to the end of a stack with room) stays as short as it was.
#[cold]
#[inline(never)]
fn grow_stack(solver: &mut Solver, old_stack_size: usize, new_vector_size: usize) -> bool {
    let mut capacity = solver.vectors.capacity;
    #[allow(unused_assignments)]
    let mut available = capacity - old_stack_size;
    let old_ptr = solver.vectors.stack.as_ptr();
    let mut enlarged = 0u32;
    // kissat doubles until the list fits
    let old_capacity = capacity;
    loop {
        if capacity as u64 == MAX_VECTORS {
            let bytes_str =
                crate::format::format_bytes(&mut solver.format, MAX_VECTORS * 4);
            crate::error::fatal(format_args!(
                "maximum vector stack size of 2^{} entries {} exhausted",
                LD_MAX_VECTORS, bytes_str
            ));
        }
        enlarged += 1;
        capacity = Vectors::doubled(capacity);
        available = capacity - old_stack_size;
        if new_vector_size <= available {
            break;
        }
    }
    // Not in kissat (src/room.rs): without room for that the store
    // takes less, and a step that can be dropped is told to stop
    let needed = old_stack_size + new_vector_size;
    let (bytes, gentle) = crate::room::target(
        old_capacity as u64 * 4,
        needed as u64 * 4,
        capacity as u64 * 4,
    );
    if gentle {
        capacity = ((bytes / 4) as usize).max(needed).min(capacity);
        available = capacity - old_stack_size;
    }
    if !solver.vectors.enlarge_to(capacity) {
        return false;
    }
    if enlarged != 0 {
        solver.statistics.vectors_enlarged += 1; // INC (vectors_enlarged): METRIC, re-enabled
        let moved = solver.vectors.stack.as_ptr() != old_ptr;
        let count_str = crate::format::format_count(&mut solver.format, capacity as u64);
        let bytes_str = crate::format::format_bytes(&mut solver.format, capacity as u64 * 4);
        // GET (vectors_enlarged): IGNOREd METRIC -> UINT64_MAX.
        crate::print::phase(
            solver,
            "vectors",
            u64::MAX,
            format_args!(
                "enlarged to {} entries {} ({})",
                count_str,
                bytes_str,
                if moved { "moved" } else { "in place" }
            ),
        );
        // fix_vector_pointers_after_moving_stack: no-op (offsets).
        if capacity as u64 * 4 >= 256 << 20 {
            crate::room::trace(solver, "watch-store-grew");
        }
    }
    debug_assert!((capacity as u64) <= MAX_VECTORS);
    debug_assert!(new_vector_size <= available);
    true
}

/// kissat_enlarge_vector: doubles solver.watches[lit] by relocating it to the
/// end of the shared stack; returns the word offset of the first free slot
/// (C: pointer just past the copied old contents), which holds
/// INVALID_VECTOR_ELEMENT.
pub fn enlarge_vector(solver: &mut Solver, lit: u32) -> usize {
    let old_vector_size = solver.watches[lit as usize].size();
    debug_assert!((old_vector_size as u64) < MAX_VECTORS / 2);
    let new_vector_size = if old_vector_size != 0 {
        2 * old_vector_size
    } else {
        1
    };
    let old_stack_size = solver.vectors.stack.len();
    let capacity = solver.vectors.capacity;
    debug_assert!((capacity as u64) <= MAX_VECTORS);
    let available = capacity - old_stack_size;
    if new_vector_size > available && !grow_stack(solver, old_stack_size, new_vector_size) {
        // only with `fallible` set, and then `room_to_push` has grown the
        // stack before this call: not reached
        crate::room::out_of_memory((old_stack_size + new_vector_size) as u64 * 4);
    }
    let begin_old_vector = solver.watches[lit as usize].begin;
    let begin_new_vector = solver.vectors.stack.len();
    let middle_new_vector = begin_new_vector + old_vector_size;
    let end_new_vector = begin_new_vector + new_vector_size;
    if old_vector_size != 0 {
        let stack = &mut solver.vectors.stack;
        // memcpy old contents to the fresh region ...
        stack.extend_from_within(begin_old_vector..begin_old_vector + old_vector_size);
        // ... then memset the old region to 0xff.
        for w in &mut stack[begin_old_vector..begin_old_vector + old_vector_size] {
            *w = INVALID_VECTOR_ELEMENT;
        }
    }
    solver.vectors.usable += old_vector_size as u64; // holes left behind
    solver
        .vectors
        .add_usable((new_vector_size - old_vector_size) as u64);
    // memset (middle..end, 0xff) + stack->end = end_new_vector:
    solver
        .vectors
        .stack
        .resize(end_new_vector, INVALID_VECTOR_ELEMENT);
    solver.watches[lit as usize] = Vector {
        begin: begin_new_vector,
        end: middle_new_vector,
    };
    debug_assert!(solver.watches[lit as usize].size() == old_vector_size);
    middle_new_vector
}

/// kissat_push_vectors (inlinevector.h): append `e` to solver.watches[lit].
#[inline(always)]
pub fn push_vectors(solver: &mut Solver, lit: u32, e: u32) {
    debug_assert!(e != INVALID_VECTOR_ELEMENT);
    if solver.watches[lit as usize].is_null() {
        if solver.vectors.stack.is_empty() {
            solver.vectors.push_stack(0); // reserved sentinel word 0
        }
        if solver.vectors.full() {
            let end = enlarge_vector(solver, lit);
            debug_assert!(solver.vectors.stack[end] == INVALID_VECTOR_ELEMENT);
            solver.vectors.stack[end] = e;
            solver.vectors.dec_usable();
        } else {
            // *(vector->begin = stack->end++) = e;
            let begin = solver.vectors.stack.len();
            solver.watches[lit as usize].begin = begin;
            solver.vectors.push_unchecked(e);
        }
        // vector->end = vector->begin;
        let begin = solver.watches[lit as usize].begin;
        solver.watches[lit as usize].end = begin;
    } else {
        let end = solver.watches[lit as usize].end;
        if end == solver.vectors.stack.len() {
            if solver.vectors.full() {
                let end = enlarge_vector(solver, lit);
                debug_assert!(solver.vectors.stack[end] == INVALID_VECTOR_ELEMENT);
                solver.vectors.stack[end] = e;
                solver.vectors.dec_usable();
            } else {
                solver.vectors.push_unchecked(e); // *stack->end++ = e
            }
        } else {
            let end = if solver.vectors.stack[end] != INVALID_VECTOR_ELEMENT {
                enlarge_vector(solver, lit)
            } else {
                end
            };
            debug_assert!(solver.vectors.stack[end] == INVALID_VECTOR_ELEMENT);
            solver.vectors.stack[end] = e;
            solver.vectors.dec_usable();
        }
    }
    solver.watches[lit as usize].end += 1;
}

/// Not in kissat (src/room.rs): for a push that may be dropped
/// (`Vectors::fallible`).  Whether `push_vectors` on this list will find
/// its room.  When the push has to move the list to the end of the stack
/// and the stack is too short for that, the stack is grown here, fallibly;
/// false when there is no memory for it (`failed` is set then, and the
/// caller does not push).  Kept apart from `push_vectors`, which is inlined
/// into the search's propagation: a test for this in there cost up to 0.7%
/// more instructions.
///
/// When the stack was grown here, the list is moved here too.  kissat moves
/// the last list of the stack only when the stack is full, and after the
/// growth it no longer is: `push_vectors` would append in place, and the
/// store would be laid out as kissat's never is (review round 13: four
/// pushes into one list gave begin 1, length 5, no free slot, where kissat's
/// give begin 4, length 10, five free slots; with that the compactions come
/// at other moments).  After the move `push_vectors` finds the free slot
/// behind the list's end, which is what kissat's own push writes to.
#[cold]
#[inline(never)]
pub fn room_to_push(solver: &mut Solver, lit: u32) -> bool {
    let v = solver.watches[lit as usize];
    let stack_len = solver.vectors.stack.len();
    if stack_len == 0 {
        return true; // the first entry of all: a few bytes
    }
    let moves = if v.is_null() {
        solver.vectors.full()
    } else if v.end == stack_len {
        solver.vectors.full()
    } else {
        solver.vectors.stack[v.end] != INVALID_VECTOR_ELEMENT
    };
    if !moves {
        return true;
    }
    let old = v.size();
    let new = if old != 0 { 2 * old } else { 1 };
    if new <= solver.vectors.capacity - stack_len {
        return true;
    }
    if !grow_stack(solver, stack_len, new) {
        return false;
    }
    let _ = enlarge_vector(solver, lit);
    true
}

/// Not in kissat: `push_vectors`, or nothing when the push may be dropped
/// and there is no memory for it.
pub fn push_or_drop(solver: &mut Solver, lit: u32, e: u32) {
    if solver.vectors.fallible && !room_to_push(solver, lit) {
        return;
    }
    push_vectors(solver, lit, e);
}

/// kissat_remove_from_vector: remove the first occurrence of `remove`,
/// shifting the tail left (relative order preserved) and poisoning the freed
/// last slot.
pub fn remove_from_vector(solver: &mut Solver, lit: u32, remove: u32) {
    let v = solver.watches[lit as usize];
    let begin = v.begin;
    let end = v.end;
    debug_assert!(begin != end);
    {
        let stack = &mut solver.vectors.stack;
        let mut p = begin;
        while stack[p] != remove {
            p += 1;
            debug_assert!(p != end);
        }
        p += 1;
        while p != end {
            stack[p - 1] = stack[p];
            p += 1;
        }
        stack[p - 1] = INVALID_VECTOR_ELEMENT;
    }
    debug_assert!(v.begin < v.end);
    solver.watches[lit as usize].end = end - 1;
    solver.vectors.inc_usable();
}

/// kissat_resize_vector (shrink only).
pub fn resize_vector(solver: &mut Solver, lit: u32, new_size: usize) {
    let v = solver.watches[lit as usize];
    let old_size = v.size();
    debug_assert!(new_size <= old_size);
    if new_size == old_size {
        return;
    }
    solver.watches[lit as usize].end = v.begin + new_size;
    let delta = old_size - new_size;
    solver.vectors.add_usable(delta as u64);
    // memset (end, 0xff, delta * sizeof (unsigned)):
    let stack = &mut solver.vectors.stack;
    for w in &mut stack[v.begin + new_size..v.begin + old_size] {
        *w = INVALID_VECTOR_ELEMENT;
    }
}

/// kissat_release_vector (inlinevector.h).
pub fn release_vector(solver: &mut Solver, lit: u32) {
    resize_vector(solver, lit, 0);
}

/// kissat_defrag_vectors.  C signature is (solver, size_unsorted, unsorted);
/// the only caller passes (LITS, solver->watches), which is what this
/// operates on directly.
pub fn defrag_vectors(solver: &mut Solver) {
    let size_vectors = solver.vectors.stack.len();
    if size_vectors < 2 {
        return;
    }
    // START (defrag).
    crate::profile::start_checked(solver, crate::profile::Prof::defrag);
    solver.statistics.defragmentations += 1; // INC (defragmentations): METRIC, re-enabled (GET stays u64::MAX)
    let size_unsorted = solver.watches.len(); // C: LITS
    let mut sorted: Vec<u32> = Vec::with_capacity(size_unsorted); // kissat_malloc
    for i in 0..size_unsorted {
        let v = &mut solver.watches[i];
        if v.empty() {
            // C (non-COMPACT): vector->begin = vector->end = 0;
            v.begin = 0;
            v.end = 0;
        } else {
            sorted.push(i as u32);
        }
    }
    // RADIX_SORT (unsigned, uintptr_t, size_sorted, sorted, RANK_OFFSET);
    // rank = begin offset (see module PORT NOTES).  START/STOP (radix) lives
    // inside the C macro; hoisted here (level guard in start/stop_checked).
    crate::profile::start_checked(solver, crate::profile::Prof::radix);
    {
        let watches = &solver.watches;
        crate::sort::radix_sort::<u32, u64, _>(&mut sorted, |&i| watches[i as usize].begin as u64);
    }
    crate::profile::stop_checked(solver, crate::profile::Prof::radix);
    let mut p: usize = 1; // old_begin_stack + 1 (skip the sentinel word)
    {
        let watches = &mut solver.watches;
        let stack = &mut solver.vectors.stack;
        for k in 0..sorted.len() {
            let j = sorted[k] as usize;
            let size = watches[j].size();
            if size == 0 {
                // Dead in practice (sorted holds only non-empty vectors) but
                // present in the C non-COMPACT branch; ported as-is.
                watches[j].begin = 0;
                watches[j].end = 0;
                continue;
            }
            let q = watches[j].begin;
            let new_end_of_vector = p + size;
            watches[j].begin = p;
            watches[j].end = new_end_of_vector;
            stack.copy_within(q..q + size, p); // memmove
            p = new_end_of_vector;
        }
    }
    drop(sorted); // kissat_free
    let freed = solver.vectors.stack.len() - p; // END_STACK - p (pre-truncate)
    let freed_fraction = percent(freed as f64, size_vectors as f64);
    let bytes_str = crate::format::format_bytes(&mut solver.format, freed as u64 * 4);
    // GET (defragmentations): IGNOREd METRIC -> UINT64_MAX.
    crate::print::phase(
        solver,
        "defrag",
        u64::MAX,
        format_args!(
            "freed {} usable entries {:.0}% thus {}",
            freed, freed_fraction, bytes_str
        ),
    );
    solver.vectors.stack.truncate(p); // SET_END_OF_STACK
    solver.vectors.shrink_stack(); // SHRINK_STACK
    // fix_vector_pointers_after_moving_stack: no-op (offsets).
    solver.vectors.usable = 0;
    // STOP (defrag).
    crate::profile::stop_checked(solver, crate::profile::Prof::defrag);
}

/// kissat_release_vectors.
pub fn release_vectors(solver: &mut Solver) {
    solver.vectors.stack = Default::default(); // RELEASE_STACK
    solver.vectors.capacity = 0;
    solver.vectors.usable = 0;
}

/// Not in kissat (src/room.rs): the store given back and taken again at the
/// same capacity, empty.  For a moment when no list holds anything (the
/// caller has set every list to the empty one): the holes that lists left
/// as they grew and were emptied are gone, and what comes next starts at
/// the front.  The new block is the size of the one just freed, so it takes
/// no room that was not held before.
pub fn renew_vectors(solver: &mut Solver) {
    let capacity = solver.vectors.capacity;
    release_vectors(solver);
    solver.vectors.stack.reserve_exact(capacity);
    solver.vectors.capacity = capacity;
}

/// Hoisted state for a run of `push_vectors` calls (see the PERF NOTE in
/// `watch::watch_large_clauses`).  `base`/`len` mirror `solver.vectors.stack`
/// (`len` is written back with `set_len`), `dec_usable` accumulates the
/// `kissat_dec_usable` calls; `store` (or a fallback) syncs them into the
/// solver.  Invariant between `load` and `store`: the stack's Vec length is
/// stale (<= `len`) but every element below `len` is initialized; no other
/// code touches `solver.vectors` in between.
pub struct PushCursor {
    base: *mut u32,
    len: usize,
    cap: usize,
    dec_usable: u64,
}

impl PushCursor {
    /// The capacity of the shared stack as this cursor knows it.  It moves
    /// whenever the stack has grown (src/room.rs: a loop that connects many
    /// clauses looks at the memory only then).
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.cap
    }

    #[inline(always)]
    pub fn load(solver: &mut Solver) -> Self {
        PushCursor {
            base: solver.vectors.stack.as_mut_ptr(),
            len: solver.vectors.stack.len(),
            cap: solver.vectors.capacity(),
            dec_usable: 0,
        }
    }

    #[inline(always)]
    pub fn store(&mut self, solver: &mut Solver) {
        debug_assert!(self.len <= solver.vectors.stack.capacity());
        unsafe { solver.vectors.stack.set_len(self.len) };
        for _ in 0..self.dec_usable {
            solver.vectors.dec_usable();
        }
        self.dec_usable = 0;
    }

    /// kissat_push_vectors (inlinevector.h) with the common cases inline.
    /// For the watches of the search: never dropped.
    #[inline(always)]
    pub fn push(&mut self, solver: &mut Solver, lit: u32, e: u32) {
        debug_assert!(!solver.vectors.fallible);
        self.push_with::<false>(solver, lit, e);
    }

    /// Not in kissat (src/room.rs): `push` for a list that a step builds
    /// for itself and throws away when it winds down.  While
    /// `Vectors::fallible` is set, a push for which the store would have to
    /// grow and finds no memory is dropped (`Vectors::failed` says so).
    #[inline(always)]
    pub fn push_or_drop(&mut self, solver: &mut Solver, lit: u32, e: u32) {
        self.push_with::<true>(solver, lit, e);
    }

    #[inline(always)]
    fn push_with<const MAY_DROP: bool>(&mut self, solver: &mut Solver, lit: u32, e: u32) {
        debug_assert!(e != INVALID_VECTOR_ELEMENT);
        let v = solver.watches[lit as usize];
        if v.begin != 0 {
            let end = v.end;
            if end == self.len {
                if self.len != self.cap {
                    // *stack->end++ = e
                    unsafe { *self.base.add(end) = e };
                    self.len += 1;
                    solver.watches[lit as usize].end = end + 1;
                    return;
                }
            } else if unsafe { *self.base.add(end) } == INVALID_VECTOR_ELEMENT {
                unsafe { *self.base.add(end) = e };
                self.dec_usable += 1;
                solver.watches[lit as usize].end = end + 1;
                return;
            }
        }
        // Slow paths (null vector, full stack, hole exhausted): sync, run the
        // reference implementation (may relocate the stack), reload.  All of
        // it stays inline, and the cursor's address is never given to a
        // function: with `&mut self` handed to a slow path that was not
        // inlined, the same search took 0.6 to 1.3% more clock ticks at
        // fewer instructions.  A push that may be dropped (not in kissat,
        // src/room.rs) asks first, and only while `fallible` is set.
        self.store(solver);
        if MAY_DROP && solver.vectors.fallible && !room_to_push(solver, lit) {
            // dropped: there is no memory for the stack to grow
        } else {
            push_vectors(solver, lit, e);
        }
        *self = PushCursor::load(solver);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The watch lists of a few literals after a run of pushes: where each
    /// list begins and ends, the length of the store, its free slots.
    fn shape(solver: &Solver, lits: u32) -> (Vec<(usize, usize)>, usize, u64) {
        let lists = (0..lits)
            .map(|l| (solver.watches[l as usize].begin, solver.watches[l as usize].end))
            .collect();
        (lists, solver.vectors.stack.len(), solver.vectors.usable)
    }

    /// Not in kissat (src/room.rs; review round 13).  With memory at hand a
    /// push that may be dropped leaves the watch store exactly as kissat's
    /// push leaves it: the same lists at the same places, the same length,
    /// the same count of free slots.  Whatever pattern of pushes: one list
    /// alone (the last list of a full store, the case that went wrong), and
    /// several lists in turn (lists in the middle of the store, lists not
    /// made yet).
    #[test]
    fn a_push_that_may_be_dropped_lays_the_store_out_as_kissats_push_does() {
        let patterns: Vec<Vec<u32>> = vec![
            vec![0, 0, 0, 0],
            vec![0; 40],
            (0..200).map(|i| i % 3).collect(),
            (0..300).map(|i| (i * 7 + i / 5) % 6).collect(),
            (0..64).map(|i| if i % 9 == 0 { 5 } else { i % 2 }).collect(),
        ];
        for (k, pattern) in patterns.iter().enumerate() {
            for cursor in [false, true] {
                let mut plain = crate::internal::init();
                crate::resize::increase_size(&mut plain, 8);
                let mut droppy = crate::internal::init();
                crate::resize::increase_size(&mut droppy, 8);
                droppy.vectors.fallible = true;
                for (i, &lit) in pattern.iter().enumerate() {
                    push_vectors(&mut plain, lit, 1000 + i as u32);
                }
                if cursor {
                    let mut cur = PushCursor::load(&mut droppy);
                    for (i, &lit) in pattern.iter().enumerate() {
                        cur.push_or_drop(&mut droppy, lit, 1000 + i as u32);
                    }
                    cur.store(&mut droppy);
                } else {
                    for (i, &lit) in pattern.iter().enumerate() {
                        push_or_drop(&mut droppy, lit, 1000 + i as u32);
                    }
                }
                assert!(!droppy.vectors.failed);
                assert_eq!(
                    shape(&plain, 6),
                    shape(&droppy, 6),
                    "pattern {k}, through the cursor: {cursor}"
                );
                assert_eq!(plain.vectors.capacity(), droppy.vectors.capacity(), "pattern {k}");
                assert_eq!(&plain.vectors.stack[..], &droppy.vectors.stack[..], "pattern {k}");
            }
        }
        // the case of the review, by its numbers
        let mut solver = crate::internal::init();
        crate::resize::increase_size(&mut solver, 8);
        solver.vectors.fallible = true;
        for e in 1..=4 {
            push_or_drop(&mut solver, 0, e);
        }
        assert_eq!(
            (solver.watches[0].begin, solver.vectors.stack.len(), solver.vectors.usable),
            (4, 10, 5)
        );
    }
}
