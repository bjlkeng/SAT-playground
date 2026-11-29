// Port of src/frames.h (kissat 4.0.4).
// PORT NOTE: the `#ifndef NDEBUG` member `saved` is omitted (NDEBUG build).
// The FRAME(LEVEL) macro is direct indexing at call sites:
// `solver.frames[level as usize]`.
// kissat_push_frame lives in inlineframes.h and is ported with that file's
// module, not here.

/// C `struct frame`.
#[derive(Clone, Copy, Default)]
pub struct Frame {
    pub promote: bool,
    pub decision: u32,
    pub trail: u32,
    pub used: u32,
}

/// C `typedef STACK (frame) frames`.
pub type Frames = Vec<Frame>;

/// Port of inlineframes.h `kissat_push_frame`.
#[inline]
pub fn push_frame(solver: &mut crate::internal::Solver, decision: u32) {
    debug_assert!(solver.level == 0 || decision != u32::MAX);
    let trail = solver.trail.len() as u32;
    // Not in kissat (src/room.rs): one entry a decision level, and a run of
    // decisions down every variable (the lucky phases, the warm-up of the
    // walk, a search without conflicts) makes it 16 bytes a variable.  It
    // doubles as before when there is room for that and takes less when
    // there is not.
    crate::room::make_room(&mut solver.frames, 1);
    solver.frames.push(Frame {
        decision,
        promote: false,
        trail,
        used: 0,
    });
}

/// Not in kissat: a level with no decision and nothing on it, for an
/// assumption that is already true when its turn comes (src/assume.rs).
/// Its `decision` is INVALID; no literal ever has this level.
#[inline]
pub fn push_empty_frame(solver: &mut crate::internal::Solver) {
    debug_assert!(solver.level != 0);
    let trail = solver.trail.len() as u32;
    crate::room::make_room(&mut solver.frames, 1); // not in kissat: src/room.rs
    solver.frames.push(Frame {
        decision: u32::MAX,
        promote: false,
        trail,
        used: 0,
    });
}
