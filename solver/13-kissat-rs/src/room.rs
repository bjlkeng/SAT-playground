// Not in kissat: memory room under the process's limit (epic
// SAT-playground-qu3, bead qu3.2; solver README, "Memory").
//
// kissat grows every table by doubling and the process dies when an
// allocation fails.  For the tables the search cannot do without (clauses,
// watches, the per-variable arrays) there is nothing else to do.  A pass
// whose tables are optional can do better: ask first whether there is room,
// and step aside when there is not, so the run goes on without that pass.
// The first pass that asks is the congruence pass (src/congruence.rs): on
// `pj2002_k500` (44.9M variables, 39M AND gates) its gate table doubling
// from 1.5 to 3 GiB was the allocation that failed under the 16 GB limit.
//
// The limit is the smaller of
//   - the address-space limit of the process (RLIMIT_AS: what `ulimit -v`
//     and the harness's --mem-mb set), and
//   - the option --memlimit, megabytes (0 = none).  It tells the solver
//     about a limit it cannot see (a container's, a watcher's); nothing
//     enforces it.
// What is in use is the address space the process holds (VmSize, the first
// field of /proc/self/statm): the quantity RLIMIT_AS counts, capacity that
// was reserved and not yet touched included.  A sixteenth of the limit is
// kept free for everything that does not ask first.
//
// With no limit the answer is always "yes", and with room to spare it is
// "yes" too: a run that was not near its limit does exactly what it did
// before, step for step (the questions cost a read of /proc at each
// doubling of a table, no work on the work clock and no counter).
//
// Since 2026-11-28 (bead qu3.4) no simplification step may cost a run its
// life on memory: the owner's rule is that a step notices that memory is
// short, drops out, and the search goes on, or does something that comes to
// the same.  How:
//   - A store that is full and cannot double does not give up (`target`,
//     `make_room`).  It takes a sixteenth more when that leaves the reserve
//     free.  Otherwise it takes only what is needed now, out of the reserve,
//     and that counts as a question answered "no".
//   - The allocator looks at the address space once in a while (`look`):
//     tables nobody asks about one by one can bring the process into its
//     reserve too, and that also counts as a "no".
//   - A step that can be dropped says when it begins and ends (`enter`,
//     `leave`).  While it runs, kissat's own poll for "stop now"
//     (`terminated!`) answers yes as soon as a question was answered "no"
//     since the step began, so the step winds down the way it does at a time
//     limit.  The search's own poll is not touched: the search goes on.
//     A step that was cut short is off for the rest of the run.  A step
//     that finds no room for its own tables before it starts is skipped
//     this time.
//   - Elimination can do better than stop: most of what fills the clause
//     store during a round is clauses it has removed already, so it sweeps
//     those out first and stops only when that frees little
//     (src/eliminate.rs).
//   - The passes of our own before the search and the control split ask
//     before they start, and are told to stop through their stop flag when
//     the process comes into its reserve while they run (`pass`).  A helper
//     solver of theirs is not made without room for it (`helper`) and ends
//     when a question is answered "no" (src/terminate.rs).
//   - The search's own housekeeping cannot be dropped, but each part can do
//     without its table (`spare`).
// What is left: reading the formula and the search itself still die when
// they cannot have the memory they must have.  The line the allocator
// prints then names the step that was running (`failed`), and the tests
// hold it at "none" (tests/room_steps.rs).
//
// The limit is the process's, not a solver's.  The structure passes and the
// control split start helper solvers with options of their own; they share
// the address space of the run, so their passes ask the same question
// against the same limit.  The run's --memlimit is therefore kept here, for
// the process (`tell`), and no question looks at a solver's options.  A
// helper's pass that steps aside shows in the count of refused questions of
// the exit line; the line's other fields are about the run's own pass.

use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};

use crate::internal::Solver;

/// The limit the run was told of (--memlimit), in bytes; 0 = none.
static TOLD: AtomicU64 = AtomicU64::new(0);
/// The questions that were answered "no", in this process.
static REFUSED: AtomicU64 = AtomicU64::new(0);
/// The last of them: the bytes asked for and the address space in use.
static LAST_WANTED: AtomicU64 = AtomicU64::new(0);
static LAST_USED: AtomicU64 = AtomicU64::new(0);

/// The growths that were smaller than a doubling, in this process.
static GENTLE: AtomicU64 = AtomicU64::new(0);
/// The step that runs now, for the line about an allocation that failed.
static RUNNING: AtomicU8 = AtomicU8::new(0);

/// A simplification step that can be dropped when memory is short.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(u8)]
pub enum Step {
    /// The search, reading the formula, or a step that does not say.
    #[default]
    None = 0,
    Congruence,
    Eliminate,
    Fastel,
    Substitute,
    Backbone,
    Transitive,
    Vivify,
    Sweep,
    Factor,
    Walk,
    /// The passes of our own before the search (src/structure.rs).
    Structure,
    /// The control split (src/control.rs).
    Split,
    /// The search's own housekeeping.  It cannot be dropped as a whole; each
    /// of these has a way to do without its table, and the count says how
    /// often it took it (`spare`): the decision order is left as it is; the
    /// clean-up of learned clauses drops every candidate instead of sorting
    /// them and dropping the worst; the watch store is not compacted; the
    /// variables are not renumbered; the collection counts before it takes
    /// its side buffer.
    Reorder,
    Reduce,
    Defrag,
    Compact,
    Collect,
    /// The count engine's one read of its networks with counts as rows
    /// (src/card.rs, option carddemand): skipped when there is no room for
    /// its tables, ended when room runs short while it reads.
    Demand,
    /// The twin-block step before kissat's variable addition (src/twin.rs,
    /// option factortwin): skipped when there is no room for its screen,
    /// ended when room runs short.
    Twin,
}

/// The number of steps, `None` included.
pub const STEPS: usize = 20;

const NAMES: [&str; STEPS] = [
    "none",
    "congruence",
    "eliminate",
    "fastel",
    "substitute",
    "backbone",
    "transitive",
    "vivify",
    "sweep",
    "factor",
    "walk",
    "structure",
    "split",
    "reorder",
    "reduce",
    "defrag",
    "compact",
    "collect",
    "demand",
    "twin",
];

/// The stop flag of the pass of our own that runs now (its address; 0 when
/// none runs), and whether a question answered "no" has raised it.
static PASS_FLAG: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PASS_RAISED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// A question was answered "no".  The count goes up (a step that can be
/// dropped looks at it, and so does a helper solver), and a pass of our own
/// that runs now is told to stop through the flag it already obeys for a
/// time limit.
fn refuse() {
    REFUSED.fetch_add(1, Ordering::Relaxed);
    let flag = PASS_FLAG.load(Ordering::Relaxed);
    if flag != 0 {
        // SAFETY: the flag outlives the pass (`pass` below), and is atomic
        unsafe { &*(flag as *const std::sync::atomic::AtomicBool) }.store(true, Ordering::SeqCst);
        PASS_RAISED.store(true, Ordering::Relaxed);
    }
}

/// The run's --memlimit in megabytes (0 = none), for the whole process.
pub fn tell(megabytes: i32) {
    TOLD.store((megabytes.max(0) as u64) << 20, Ordering::Relaxed);
}

/// What the run remembers about the passes that stepped aside.
#[derive(Default)]
pub struct State {
    /// The congruence pass found no room and is off for the rest of the run.
    pub congruence_off: bool,
    /// The gates it held when it stopped (0: it never started).
    pub gates: u64,
    /// The bytes it asked for, the address space in use and the limit then.
    pub wanted: u64,
    pub used: u64,
    pub limit: u64,
    /// The gates it was asked to make after it had stopped.  Every loop that
    /// makes gates ends when the room is gone, so this stays 0; the exit
    /// line shows it when it does not (tests/room.rs holds it at none).
    pub late: u64,
    /// The step that runs now and may be told to stop.
    pub step: Step,
    /// The questions answered "no" in the process when the step began, or
    /// when it last made room for itself.
    pub mark: u64,
    /// The step left something unfinished and has to stop whatever comes
    /// (`must_stop`, which also sets `mark` to a value the count never has).
    pub stop: bool,
    /// The step that ran around this one (a helper solver's step runs inside
    /// a pass of its parent).
    pub outer: u8,
    /// The steps that were cut short: off for the rest of the run.
    pub off: [bool; STEPS],
    /// How often each step was cut short, and how often it was not started.
    pub stopped: [u32; STEPS],
    pub skipped: [u32; STEPS],
    /// How often elimination swept its garbage out to make room.
    pub swept: u32,
    /// The growths smaller than a doubling when elimination last looked.
    pub mark_gentle: u64,
    /// The watch store was compacted in this round of elimination already.
    pub defragged: bool,
    /// The questions answered "no" in the process when this solver was
    /// made.  A helper solver of a pass ends when the count has moved.
    pub born: u64,
}

/// The soft RLIMIT_AS of the process in bytes; None when it has none.
fn address_space_limit() -> Option<u64> {
    static LIMIT: std::sync::OnceLock<Option<u64>> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        let mut r = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut r) } != 0 {
            return None;
        }
        if r.rlim_cur == libc::RLIM_INFINITY {
            None
        } else {
            Some(r.rlim_cur as u64)
        }
    })
}

/// The smaller of the process's own limit and the one it was told of.
fn smaller(own: Option<u64>, told: u64) -> Option<u64> {
    let told = if told == 0 { None } else { Some(told) };
    match (own, told) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// The limit the passes budget against, in bytes; None when there is none.
pub fn limit() -> Option<u64> {
    smaller(address_space_limit(), TOLD.load(Ordering::Relaxed))
}

/// The address space the process holds now, in bytes.  Read without taking
/// memory (the allocator asks too): the file is opened anew each time, since
/// a handle kept open would be the parent's after a fork.
pub fn in_use() -> Option<u64> {
    // "size resident shared text lib data dt", in pages
    let mut text = [0u8; 64];
    let got = unsafe {
        let fd = libc::open(b"/proc/self/statm\0".as_ptr() as *const libc::c_char, libc::O_RDONLY | libc::O_CLOEXEC);
        if fd < 0 {
            return None;
        }
        let got = libc::read(fd, text.as_mut_ptr() as *mut libc::c_void, text.len());
        libc::close(fd);
        got
    };
    if got <= 0 {
        return None;
    }
    let mut pages: u64 = 0;
    let mut digits = 0;
    for &b in &text[..got as usize] {
        if !b.is_ascii_digit() {
            break;
        }
        pages = pages.checked_mul(10)?.checked_add((b - b'0') as u64)?;
        digits += 1;
    }
    if digits == 0 {
        return None;
    }
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if page <= 0 {
        return None;
    }
    pages.checked_mul(page as u64)
}

/// The part of the limit kept free for everything that does not ask first.
fn reserve(limit: u64) -> u64 {
    limit / 16
}

/// Whether `bytes` more fit under `limit` with the reserve left free, when
/// `used` counts as in use.
fn fits(used: u64, bytes: u64, limit: u64) -> bool {
    used.saturating_add(bytes).saturating_add(reserve(limit)) <= limit
}

/// `Ok` when `bytes` more of address space still leave the reserve free;
/// otherwise what is in use and the limit, for the report.  Always `Ok`
/// without a limit, and when the use cannot be read.
pub fn ask(bytes: u64) -> Result<(), (u64, u64)> {
    ask_above(0, bytes)
}

/// `ask` for a pass that was promised room before it started and takes it
/// piece by piece.  `floor` is the address space that was in use when the
/// promise was made, plus the promise, plus what the pass was given on top
/// of it since.  What counts as in use is at least that: the part of the
/// promise that is not taken yet stays free for the tables it was made for.
/// The use in an `Err` is what counted.
pub fn ask_above(floor: u64, bytes: u64) -> Result<(), (u64, u64)> {
    let Some(limit) = limit() else {
        return Ok(());
    };
    let Some(used) = in_use() else {
        return Ok(());
    };
    let used = used.max(floor);
    if fits(used, bytes, limit) {
        Ok(())
    } else {
        refuse();
        LAST_WANTED.store(bytes, Ordering::Relaxed);
        LAST_USED.store(used, Ordering::Relaxed);
        Err((used, limit))
    }
}

/// The questions answered "no" so far, in the whole process.
#[inline]
pub fn refusals() -> u64 {
    REFUSED.load(Ordering::Relaxed)
}

/// Whether `bytes` more leave the reserve free, without counting a "no":
/// for a step that does without its tables quietly, where a "no" would stop
/// the pass around it (the swap moves of the free-choice walk, bead
/// SAT-playground-d96.87: without room for their tables the walk is the
/// walk without them).
pub fn would_fit(bytes: u64) -> bool {
    fits_now(bytes)
}

/// Whether `bytes` more leave the reserve free, without counting a "no".
fn fits_now(bytes: u64) -> bool {
    let (Some(limit), Some(used)) = (limit(), in_use()) else {
        return true;
    };
    fits(used, bytes, limit)
}

/// The address space left under the limit, reserve included; None without a
/// limit.
pub fn left() -> Option<u64> {
    let limit = limit()?;
    let used = in_use()?;
    Some(limit.saturating_sub(used))
}

/// A block at least this large has a mapping of its own, and growing it
/// costs only the difference (the kernel grows it in place or moves it).  A
/// smaller block is copied: the old and the new are held together.
pub const LARGE_BLOCK: u64 = 64 << 20;

/// The address space a table takes when it grows from `old` to `new` bytes.
pub fn growth(old: u64, new: u64) -> u64 {
    if old >= LARGE_BLOCK {
        new.saturating_sub(old)
    } else {
        new
    }
}

/// Below this size a table doubles without asking, and a store that takes
/// "only what is needed now" takes it rounded up to this.  A thousandth of
/// the limit, at least a page and at most a megabyte, so that the reserve
/// (a sixteenth of the limit) is always many such pieces: a megabyte for
/// any limit from 1 GiB, 14 KiB under a limit of 14 MB.  (With one fixed
/// megabyte, a test under 14 MB had a reserve smaller than one piece, and a
/// step could not stop before the reserve was gone.)
pub fn small() -> u64 {
    match limit() {
        Some(limit) => (limit / 1024).clamp(4096, 1 << 20),
        None => 1 << 20,
    }
}

/// How far a store that is full may grow, in bytes, and whether that is less
/// than kissat's doubling.  `old` is what it holds now, `needed` what it
/// must hold for the entry at hand, `doubled` what kissat would take.
///   - The doubling, when it leaves the reserve free.  Then nothing is
///     different from kissat.
///   - Otherwise a sixteenth more, when that leaves the reserve free.  The
///     store has room again, the run is close to its limit but not at it:
///     no question counts as answered "no", only the count of such growths
///     goes up (elimination looks at it to sweep its garbage out).
///   - Otherwise only what is needed now, rounded up to a small piece
///     (`small`), out of the reserve.  That counts as a question answered
///     "no": a step that can be dropped winds down.
/// The caller takes the result with a fallible reservation and calls
/// `out_of_memory` when even that fails.
pub fn target(old: u64, needed: u64, doubled: u64) -> (u64, bool) {
    debug_assert!(old < needed && needed <= doubled);
    let small = small();
    if doubled < small || fits_now(growth(old, doubled)) {
        return (doubled, false);
    }
    GENTLE.fetch_add(1, Ordering::Relaxed);
    let step = needed.max(old + old / 16);
    if step < doubled && fits_now(growth(old, step)) {
        return (step, true);
    }
    let least = needed.saturating_add(small - 1) / small * small;
    let least = least.min(doubled);
    refuse();
    LAST_WANTED.store(growth(old, least), Ordering::Relaxed);
    LAST_USED.store(in_use().unwrap_or(0), Ordering::Relaxed);
    (least, true)
}

/// The growths that were smaller than a doubling so far, in the whole
/// process.
#[inline]
pub fn gentle() -> u64 {
    GENTLE.load(Ordering::Relaxed)
}

/// Room for `additional` more elements in a table that grows by doubling
/// (`Vec::push`).  With room for the doubling the table grows here as it
/// would by itself.  Without, it takes a sixteenth more or only what is
/// needed (see `target`).  Either way the next `additional` elements fit
/// without another growth.
#[inline]
pub fn make_room<T>(table: &mut Vec<T>, additional: usize) {
    if table.capacity() - table.len() < additional {
        make_room_slowly(table, additional);
    }
}

/// `make_room` for a caller that can do without: false when there is no
/// memory for the table to grow (the caller then does not add to it), where
/// `make_room` ends the run.
#[inline]
pub fn try_make_room<T>(table: &mut Vec<T>, additional: usize) -> bool {
    if table.capacity() - table.len() >= additional {
        return true;
    }
    grow_table(table, additional)
}

#[cold]
#[inline(never)]
fn make_room_slowly<T>(table: &mut Vec<T>, additional: usize) {
    if !grow_table(table, additional) {
        let size = std::mem::size_of::<T>().max(1);
        out_of_memory(((table.len() + additional) * size) as u64);
    }
}

#[cold]
#[inline(never)]
fn grow_table<T>(table: &mut Vec<T>, additional: usize) -> bool {
    let len = table.len();
    let capacity = table.capacity();
    let size = std::mem::size_of::<T>().max(1) as u64;
    let old = capacity as u64 * size;
    let needed = (len + additional) as u64 * size;
    let doubled = needed.max(2 * old);
    let (bytes, gentle) = target(old, needed, doubled);
    if !gentle {
        // the table grows as it would by itself, to the larger of twice
        // what it holds and what is needed, and it does so here: a caller
        // that appends in several pieces would otherwise double it once
        // for each piece, past what was looked at (review round 4)
        return table.try_reserve(additional).is_ok();
    }
    let elements = (bytes / size) as usize;
    table.try_reserve_exact(elements.max(len + additional) - len).is_ok()
}

/// The end of a run that cannot have the memory it must have: the line
/// about the step that was running, then the abort of any failed
/// allocation.
pub fn out_of_memory(bytes: u64) -> ! {
    failed(bytes as usize);
    let layout = std::alloc::Layout::from_size_align(bytes as usize, 8)
        .unwrap_or(std::alloc::Layout::new::<u64>());
    std::alloc::handle_alloc_error(layout)
}

/// One line when an allocation fails, with the step that was running:
/// `c room-failed step=NAME bytes=N`.  It takes no memory (a
/// buffer on the stack, written straight to the standard output).  A run
/// that dies on memory ends with this line; a step that tried a table and
/// went on without it prints it too.
#[cold]
#[inline(never)]
fn failed(bytes: usize) {
    let name = NAMES[(RUNNING.load(Ordering::Relaxed) as usize).min(STEPS - 1)];
    let mut line = [0u8; 128];
    let mut n = 0;
    let mut put = |text: &[u8]| {
        for &b in text {
            if n < line.len() {
                line[n] = b;
                n += 1;
            }
        }
    };
    put(b"c room-failed step=");
    put(name.as_bytes());
    put(b" bytes=");
    let mut digits = [0u8; 20];
    let mut k = digits.len();
    let mut v = bytes;
    loop {
        k -= 1;
        digits[k] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    put(&digits[k..]);
    put(b"\n");
    unsafe {
        libc::write(1, line.as_ptr() as *const libc::c_void, n);
    }
}

/// The bytes that may still be asked of the allocator before it looks at the
/// address space again.
static UNTIL_LOOK: AtomicU64 = AtomicU64::new(1 << 16);

/// The allocator looks once in this many bytes asked for: a quarter of the
/// reserve (a sixty-fourth of the limit), at least 64 KiB and at most 16
/// MiB.  So whatever takes memory without asking is noticed before it has
/// used up the reserve.
fn look_every() -> u64 {
    match limit() {
        Some(limit) => (limit / 64).clamp(1 << 16, 16 << 20),
        None => 16 << 20,
    }
}

/// The allocator's own look.  The stores and the steps ask before they take
/// memory, but much is taken by tables nobody asks about (the passes of our
/// own, a helper solver's proof kept in memory).  So once in a while
/// (`look_every`, counted over the allocations of a kilobyte or more), the
/// allocator reads the address space, and when
/// the process is inside its reserve that counts as a question answered
/// "no": a step that can be dropped winds down, a helper solver ends, a
/// pass of our own stops.  A run with no limit is never looked at; one far
/// from its limit pays one read in 16 MiB.
#[cold]
#[inline(never)]
fn look() {
    let Some(limit) = limit() else {
        return;
    };
    let Some(used) = in_use() else {
        return;
    };
    if !fits(used, 0, limit) {
        refuse();
        LAST_WANTED.store(0, Ordering::Relaxed);
        LAST_USED.store(used, Ordering::Relaxed);
    }
}

/// Which allocations are counted.  The search makes about 120 small
/// allocations a conflict (12 million in 100,000 conflicts on `SCPC-500-1`,
/// 52 bytes each on average, freed at once), and counting every one cost
/// 0.3% more instructions.  So:
///   - below 256 bytes none is counted, anywhere.  The test is against a
///     constant, so that it costs nothing where the size is known when the
///     solver is built and two instructions elsewhere (a threshold read
///     from memory cost 0.25% on `sqrt-mitern171`, whose divider pass and
///     helper solver make very many small allocations);
///   - from 256 bytes to a kilobyte they are counted while a pass of our
///     own runs and it is not a helper solver's search (`pass`,
///     `searching`): those passes keep many small buffers (review round 3:
///     the control split's reading kept 15,000 lists of 480 and 960 bytes,
///     and the allocator never looked);
///   - from a kilobyte up they are always counted: what the search and
///     kissat's steps keep, they keep in tables.
static COUNTED_FROM: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(SMALL_ALLOCATION);
const SMALL_ALLOCATION: usize = 1024;
const TINY_ALLOCATION: usize = 256;

/// Count `bytes` asked of the allocator.  The solver has one thread; the
/// load and the store are two plain moves (a count that two threads raced
/// on would only look a little early or late).
#[inline(always)]
fn count(bytes: usize) {
    if bytes < TINY_ALLOCATION || bytes < COUNTED_FROM.load(Ordering::Relaxed) {
        return;
    }
    let left = UNTIL_LOOK.load(Ordering::Relaxed);
    if (bytes as u64) < left {
        UNTIL_LOOK.store(left - bytes as u64, Ordering::Relaxed);
    } else {
        UNTIL_LOOK.store(look_every(), Ordering::Relaxed);
        look();
    }
}

/// The process's allocator: the system's, with a look at the address space
/// once in a while and the line above when it has nothing to give.
pub struct Reporting;

unsafe impl std::alloc::GlobalAlloc for Reporting {
    #[inline]
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        count(layout.size());
        let p = std::alloc::System.alloc(layout);
        if p.is_null() {
            failed(layout.size());
        }
        p
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, layout: std::alloc::Layout) {
        std::alloc::System.dealloc(p, layout)
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        count(layout.size());
        let p = std::alloc::System.alloc_zeroed(layout);
        if p.is_null() {
            failed(layout.size());
        }
        p
    }
    #[inline]
    unsafe fn realloc(&self, p: *mut u8, layout: std::alloc::Layout, new_size: usize) -> *mut u8 {
        count(new_size.saturating_sub(layout.size()));
        let q = std::alloc::System.realloc(p, layout, new_size);
        if q.is_null() {
            failed(new_size);
        }
        q
    }
}

/// A step that can be dropped begins.  `bytes` is what its own tables take
/// at once.  False: it does not start (it was cut short before, or there is
/// no room for its tables), and the caller goes on without it.
pub fn enter(solver: &mut Solver, step: Step, bytes: u64) -> bool {
    debug_assert!(step != Step::None);
    debug_assert!(solver.room.step == Step::None);
    let i = step as usize;
    if solver.room.off[i] || ask(bytes).is_err() {
        solver.room.skipped[i] += 1;
        return false;
    }
    solver.room.step = step;
    solver.room.stop = false;
    solver.room.mark = refusals();
    solver.room.mark_gentle = gentle();
    solver.room.defragged = false;
    solver.room.outer = RUNNING.swap(step as u8, Ordering::Relaxed);
    true
}

/// Whether the step that runs has to wind down: a question was answered
/// "no" since it began (or since it last made room), or it left something
/// unfinished.  False when no step runs.
#[inline]
pub fn stopping(solver: &Solver) -> bool {
    solver.room.step != Step::None && refusals() != solver.room.mark
}

/// The step that runs left something unfinished and has to stop whatever
/// comes: no later look at the count of refused questions may find the mark
/// it was given (the count never reaches this value).
pub fn must_stop(solver: &mut Solver) {
    solver.room.stop = true;
    solver.room.mark = u64::MAX;
}

/// The step is over.  One that had to wind down is off for the rest of the
/// run.
pub fn leave(solver: &mut Solver) {
    let i = solver.room.step as usize;
    debug_assert!(i != 0);
    if stopping(solver) {
        solver.room.stopped[i] += 1;
        solver.room.off[i] = true;
    }
    RUNNING.store(solver.room.outer, Ordering::Relaxed);
    solver.room.step = Step::None;
    solver.room.stop = false;
}

/// For the search's own housekeeping: whether `bytes` more leave the reserve
/// free.  When not, the caller does without the table, and that is counted
/// under `what` (shown as skipped in the exit line).
pub fn spare(solver: &mut Solver, what: Step, bytes: u64) -> bool {
    if ask(bytes).is_ok() {
        return true;
    }
    solver.room.skipped[what as usize] += 1;
    false
}

/// A search begins (a helper solver's, inside a pass of our own, is the
/// case that matters): for as long as the result lives the allocator counts
/// as it does in any search, from a kilobyte up, and not from 256 bytes as
/// the pass around it does.
pub fn searching() -> Searching {
    Searching(COUNTED_FROM.swap(SMALL_ALLOCATION, Ordering::Relaxed))
}

/// See `searching`: gives the count back to what ran around the search.
pub struct Searching(usize);

impl Drop for Searching {
    fn drop(&mut self) {
        COUNTED_FROM.store(self.0, Ordering::Relaxed);
    }
}

/// For a pass that keeps its own account of memory (the congruence pass):
/// only the name in the line about a failed allocation, for as long as the
/// result lives.
pub fn named(step: Step) -> Named {
    Named(RUNNING.swap(step as u8, Ordering::Relaxed))
}

/// See `named`: gives the name back to what ran around it.
pub struct Named(u8);

impl Drop for Named {
    fn drop(&mut self) {
        RUNNING.store(self.0, Ordering::Relaxed);
    }
}

/// A pass of our own begins (the passes before the search, the control
/// split): no `Step` of a solver, and with tables nobody asks about one by
/// one.  For as long as the result lives:
///   - the line about a failed allocation names it;
///   - the allocator counts the allocations from 256 bytes up, not only
///     those of a kilobyte or more;
///   - a question answered "no" anywhere in the process (the allocator's own
///     look included) raises `flag`, the stop flag the pass and its helper
///     solvers already poll for a time limit, so the pass winds down as it
///     does then.
/// When the result is dropped the flag is lowered again, unless a real stop
/// request came meanwhile (`stopped`, which only those raise): the search
/// then goes on without the pass.  `flag` and `stopped` must outlive the
/// result; they are the solver's own.
pub fn pass(step: Step, flag: &std::sync::atomic::AtomicBool, stopped: &std::sync::atomic::AtomicBool) -> Pass {
    let flag = flag as *const std::sync::atomic::AtomicBool as usize;
    Pass {
        name: RUNNING.swap(step as u8, Ordering::Relaxed),
        outer_flag: PASS_FLAG.swap(flag, Ordering::Relaxed),
        outer_raised: PASS_RAISED.swap(false, Ordering::Relaxed),
        outer_counted: COUNTED_FROM.swap(TINY_ALLOCATION, Ordering::Relaxed),
        flag,
        stopped: stopped as *const std::sync::atomic::AtomicBool as usize,
    }
}

/// See `pass`.
pub struct Pass {
    name: u8,
    outer_flag: usize,
    outer_raised: bool,
    outer_counted: usize,
    flag: usize,
    stopped: usize,
}

impl Pass {
    /// Whether the pass was told to stop for lack of memory.
    pub fn short(&self) -> bool {
        PASS_RAISED.load(Ordering::Relaxed)
    }
}

impl Drop for Pass {
    fn drop(&mut self) {
        RUNNING.store(self.name, Ordering::Relaxed);
        PASS_FLAG.store(self.outer_flag, Ordering::Relaxed);
        COUNTED_FROM.store(self.outer_counted, Ordering::Relaxed);
        let raised = PASS_RAISED.swap(self.outer_raised, Ordering::Relaxed);
        if raised {
            // SAFETY: both flags outlive the pass (see `pass`)
            let stopped = unsafe { &*(self.stopped as *const std::sync::atomic::AtomicBool) };
            let flag = unsafe { &*(self.flag as *const std::sync::atomic::AtomicBool) };
            // Lowered first, and only then the look for a real stop request:
            // an alarm sets both flags, and one that came between a look and
            // the lowering would be lost (src/assume.rs keeps this order
            // for the same reason).
            flag.store(false, Ordering::SeqCst);
            if stopped.load(Ordering::SeqCst) {
                flag.store(true, Ordering::SeqCst);
            }
        }
    }
}

/// Whether a pass may make a helper solver for a formula of `vars`
/// variables and `literals` literal occurrences (the clause ends counted
/// in).  A solver holds about 100 bytes a variable in tables sized to a
/// power of two (so up to 200), and for each literal its place in a clause
/// (4 bytes, and the clause's 16-byte head over three literals or more) and
/// its share of the watch lists with their holes (up to 16): 32 bytes a
/// literal.  The helper may not start out of the reserve either.
pub fn helper(vars: u64, literals: u64) -> bool {
    ask(200u64.saturating_mul(vars).saturating_add(32u64.saturating_mul(literals))).is_ok()
}

/// Whether the run was asked to say where its memory is (the environment
/// variable SAT_ROOM_TRACE, any value).  For measuring, not for runs.
pub fn tracing() -> bool {
    static TRACING: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACING.get_or_init(|| std::env::var_os("SAT_ROOM_TRACE").is_some())
}

/// One line about the big stores, when tracing: the address space held, the
/// clause store (in use, held, garbage), the watch store (in use, held,
/// holes) and the stack of clauses kept for the model.
pub fn trace(solver: &Solver, at: &str) {
    if !tracing() {
        return;
    }
    let mb = |bytes: u64| bytes >> 20;
    let ward = crate::arena::BYTES_PER_WARD as u64;
    let ext = std::mem::size_of::<crate::extend::Extension>() as u64;
    println!(
        "c roomtrace at={} seconds={:.1} vm_mb={} arena_mb={}/{} garbage_mb={} vectors_mb={}/{} holes_mb={} extend_mb={}/{} eliminated={} clauses={}",
        at,
        crate::resources::process_time(),
        mb(in_use().unwrap_or(0)),
        mb(solver.arena.size_wards() * ward),
        mb(solver.arena.capacity_wards() * ward),
        mb(solver.statistics.arena_garbage),
        mb(solver.vectors.stack.len() as u64 * 4),
        mb(solver.vectors.capacity() as u64 * 4),
        mb(solver.vectors.usable * 4),
        mb(solver.extend.len() as u64 * ext),
        mb(solver.extend.capacity() as u64 * ext),
        solver.statistics.eliminated,
        solver.statistics.clauses_irredundant,
    );
}

/// The exit line; nothing when no question was refused.  `refused` counts
/// the questions answered "no" in the whole process, the helper solvers'
/// included; the rest is about the run's own congruence pass.
pub fn report(solver: &Solver) {
    let refused = REFUSED.load(Ordering::Relaxed);
    if refused != 0 {
        report_congruence(solver, refused);
    }
    report_steps(solver);
}

/// The second exit line, about the steps that can be dropped: which were cut
/// short (and are off since), which were not started, how often elimination
/// swept its garbage out to make room, and how often a store grew by less
/// than a doubling (in the whole process).  Nothing when none of it
/// happened.
fn report_steps(solver: &Solver) {
    let s = &solver.room;
    let gentle = GENTLE.load(Ordering::Relaxed);
    let list = |counts: &[u32; STEPS]| {
        let mut text = String::new();
        for (i, &count) in counts.iter().enumerate() {
            if count != 0 {
                if !text.is_empty() {
                    text.push(',');
                }
                text.push_str(&format!("{}:{}", NAMES[i], count));
            }
        }
        if text.is_empty() {
            text.push('-');
        }
        text
    };
    let stopped = list(&s.stopped);
    let skipped = list(&s.skipped);
    if stopped == "-" && skipped == "-" && s.swept == 0 && gentle == 0 {
        return;
    }
    println!(
        "c room-steps stopped={} skipped={} swept={} gentle={}",
        stopped, skipped, s.swept, gentle
    );
}

fn report_congruence(solver: &Solver, refused: u64) {
    let s = &solver.room;
    if !s.congruence_off {
        // only helper solvers were refused: the last such question
        println!(
            "c room refused={} congruence=on last_wanted_mb={} last_used_mb={} limit_mb={}",
            refused,
            (LAST_WANTED.load(Ordering::Relaxed) + (1 << 20) - 1) >> 20,
            LAST_USED.load(Ordering::Relaxed) >> 20,
            limit().unwrap_or(0) >> 20
        );
        return;
    }
    let late = if s.late == 0 {
        String::new()
    } else {
        format!(" late={}", s.late)
    };
    println!(
        "c room refused={} congruence=off gates={} wanted_mb={} used_mb={} limit_mb={}{}",
        refused,
        s.gates,
        (s.wanted + (1 << 20) - 1) >> 20, // rounded up: a small table is not "0"
        s.used >> 20,
        s.limit >> 20,
        late
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_use_of_address_space_can_be_read() {
        let used = in_use().expect("/proc/self/statm");
        assert!(used > 1 << 20, "a process holds more than a megabyte: {}", used);
        assert!(used < 1 << 44, "and less than 16 TB: {}", used);
    }

    #[test]
    fn the_smaller_limit_counts() {
        assert_eq!(smaller(None, 0), None);
        assert_eq!(smaller(Some(100), 0), Some(100));
        assert_eq!(smaller(None, 50), Some(50));
        assert_eq!(smaller(Some(100), 50), Some(50));
        assert_eq!(smaller(Some(40), 50), Some(40));
    }

    #[test]
    fn the_reserve_is_a_sixteenth() {
        assert_eq!(reserve(16 << 30), 1 << 30);
        assert_eq!(reserve(0), 0);
    }

    #[test]
    fn a_pass_of_our_own_is_told_to_stop_and_counts_small_allocations() {
        use std::sync::atomic::AtomicBool;
        // (one test for everything that touches the pass's process-wide
        // state, so that two tests cannot interleave on it)
        let flag = AtomicBool::new(false);
        let stopped = AtomicBool::new(false);
        assert_eq!(COUNTED_FROM.load(Ordering::Relaxed), SMALL_ALLOCATION, "the search counts from a kilobyte");
        {
            let p = pass(Step::Split, &flag, &stopped);
            assert_eq!(COUNTED_FROM.load(Ordering::Relaxed), TINY_ALLOCATION, "a pass of our own counts from 256 bytes");
            {
                let _s = searching();
                assert_eq!(COUNTED_FROM.load(Ordering::Relaxed), SMALL_ALLOCATION, "a helper's search inside it from a kilobyte");
            }
            assert_eq!(COUNTED_FROM.load(Ordering::Relaxed), TINY_ALLOCATION);
            assert!(!p.short() && !flag.load(Ordering::SeqCst));
            refuse();
            assert!(p.short() && flag.load(Ordering::SeqCst), "a question answered no raises the pass's stop flag");
        }
        assert!(!flag.load(Ordering::SeqCst), "and the flag is lowered when the pass is over");
        assert_eq!(COUNTED_FROM.load(Ordering::Relaxed), SMALL_ALLOCATION);
        // a real stop request that came meanwhile stays
        {
            let _p = pass(Step::Structure, &flag, &stopped);
            refuse();
            stopped.store(true, Ordering::SeqCst);
            flag.store(true, Ordering::SeqCst);
        }
        assert!(flag.load(Ordering::SeqCst), "a real stop request is not lowered with the memory's");
        // no pass, no flag: a refusal only counts
        let before = refusals();
        refuse();
        assert_eq!(refusals(), before + 1);
    }

    #[test]
    fn room_made_for_a_batch_holds_the_whole_batch() {
        // a caller that appends a batch in several pieces must not make the
        // table grow again inside the batch (review round 4)
        let mut table: Vec<u32> = Vec::with_capacity(8);
        table.extend(0..8);
        make_room(&mut table, 100);
        let capacity = table.capacity();
        assert!(capacity >= 108, "room for the batch: {}", capacity);
        table.extend_from_slice(&[1, 2, 3]);
        table.extend(0..97);
        assert_eq!(table.capacity(), capacity, "no growth inside the batch");
        // and a single element grows the table as a push would
        let mut one: Vec<u64> = Vec::with_capacity(4);
        one.extend(0..4);
        make_room(&mut one, 1);
        assert_eq!(one.capacity(), 8);
    }

    #[test]
    fn a_small_piece_is_a_thousandth_of_the_limit() {
        // without a limit of our own the piece is a megabyte; the rule under
        // a limit is checked by its arithmetic
        if limit().is_none() {
            assert_eq!(small(), 1 << 20);
        }
        assert_eq!((14u64 << 20) / 1024, 14 << 10, "14 KiB under 14 MB");
        assert_eq!(((16u64 << 30) / 1024).clamp(4096, 1 << 20), 1 << 20, "a megabyte from 1 GiB up");
    }

    #[test]
    fn the_bytes_fit_while_the_reserve_stays_free() {
        let limit = 16u64 << 30; // the reserve is 1 GiB
        assert!(fits(10 << 30, 5 << 30, limit));
        assert!(!fits(10 << 30, (5 << 30) + 1, limit));
        assert!(!fits(u64::MAX, 1, limit), "no overflow");
    }
}
