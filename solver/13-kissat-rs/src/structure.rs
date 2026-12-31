//! Not in kissat. The structure pass (plan section 11, 2026-10-07; epic
//! SAT-playground-1v2): detect symmetry, parity, counting and CSP structure
//! in the input formula before the solver sees it, and settle what can be
//! settled in seconds.
//!
//! How it fits in. With any `struct*` option on, the parser hands every
//! literal to [`sink`], which buffers the formula instead of adding it to
//! the solver (up to `structclauses` clauses; past that the buffer is
//! flushed into the solver and the pass is off for this run). After the
//! parse, [`run`] gives the buffered formula to each enabled pass. A pass
//! only adds clauses (units, binaries, at most the empty clause) and logs
//! every one in the VeriPB proof (`structproof`). The derived clauses go
//! into the solver first, then the buffered clauses in file order, so the
//! search solves F' = F plus derived and its DRAT proof is a proof of F'.
//! With every option off nothing here runs and the parse path is the stock
//! one, byte for byte.
//!
//! Artifacts next to the DRAT proof path `<proof>`: `<proof>.pbp` (the
//! VeriPB proof) and `<proof>.derived.cnf` (the derived clauses, `p cnf
//! <vars> <k>`); the gate builds F' from the input and this file. Without a
//! proof path the pass runs without artifacts (a SAT answer needs none).

use crate::internal::Solver;
use crate::structproof::Writer;

#[derive(Default)]
pub struct State {
    /// Buffering is on: the parser's literals go to `lits`.
    pub buffering: bool,
    /// The buffer was abandoned (too many clauses); the pass is off.
    pub overflow: bool,
    /// Not in kissat (src/room.rs): the stage is off for lack of memory.
    pub no_room: bool,
    /// Flat literals, every clause terminated by 0, in file order.
    pub lits: Vec<i32>,
    pub clauses: u64,
    pub max_var: i32,
    /// Work units spent by the passes (one per literal visited, roughly).
    pub work: u64,
    pub work_limit: u64,
    /// Clauses buffered at most: `structclauses`, or with the free-choice
    /// reading or walk on the larger `freereadclauses` (past `structclauses`
    /// only the reading runs).
    pub buffer_limit: u64,
}

/// The formula the passes see: clause i is `lits[start[i]..start[i+1]]`,
/// literals deduplicated, tautologies kept as empty slots with `taut[i]`
/// set (so clause i is DIMACS clause i+1 for the proof's constraint ids).
pub struct Formula {
    pub lits: Vec<i32>,
    pub start: Vec<u32>,
    pub taut: Vec<bool>,
    /// The DIMACS clause had a repeated literal: its proof constraint
    /// carries a coefficient above 1, so a proof step that adds it by id
    /// must not assume the deduplicated form.
    pub dup: Vec<bool>,
    pub vars: i32,
}

impl Formula {
    pub fn len(&self) -> usize {
        self.start.len() - 1
    }
    pub fn clause(&self, i: usize) -> &[i32] {
        &self.lits[self.start[i] as usize..self.start[i + 1] as usize]
    }
}

/// What the passes derived, in the order the solver receives it.
pub struct Derived {
    pub clauses: Vec<Vec<i32>>,
    pub proof: Option<Writer>,
    pub refuted: bool,
    /// One line per pass for the `c structure` report.
    pub notes: Vec<String>,
    /// The last variable number the proof has used: the formula's highest
    /// to begin with; a pass that introduces variables of the proof alone
    /// (the arithmetic pass's fresh cells, then the parity engine's chains)
    /// takes the next ones from here, so no two passes share a number.
    pub last_var: i32,
}

/// Room for `n` more derived clauses in `clauses` and, with a proof, for `n`
/// more kept lines in it, asked of the memory guard (`room::try_make_room`).
/// A pass asks this before it writes the first proof line of a refutation:
/// once the empty clause's line is in the proof, the proof concludes "no
/// model", so the empty clause has to be handed over, and `Derived::add`
/// pushes without asking.  With room for the doubling each list grows here
/// exactly as `n` pushes would have grown it.  False when even the least
/// growth cannot be had: then nothing but the lists' capacity has changed,
/// and the pass ends as short of room.
pub fn room_for(clauses: &mut Vec<Vec<i32>>, proof: Option<&mut Writer>, n: usize) -> bool {
    #[cfg(test)]
    {
        let asked = ROOM_FOR_ASKED.with(|c| {
            c.set(c.get() + 1);
            c.get()
        });
        let from = ROOM_FOR_FAILS_FROM.with(|f| f.get());
        if from != 0 && asked >= from {
            return false;
        }
    }
    as_pushed(clauses, n) && proof.map_or(true, |w| as_pushed(&mut w.core, n))
}

/// Room for `n` more entries in `list`, taken one growth at a time as `n`
/// pushes take it: with room for the doubling, the same doublings, so that
/// the list ends with the capacity the pushes would have given it.  Near the
/// limit each growth is the memory guard's (`room::try_make_room`).
fn as_pushed<T>(list: &mut Vec<T>, n: usize) -> bool {
    while list.capacity() - list.len() < n {
        let spare = list.capacity() - list.len();
        if !crate::room::try_make_room(list, spare + 1) {
            return false;
        }
    }
    true
}

impl Derived {
    /// `room_for` on this list and its proof.
    pub fn room_for(&mut self, n: usize) -> bool {
        room_for(&mut self.clauses, self.proof.as_mut(), n)
    }

    /// Add a derived clause to F' after it was logged (`id` is its proof
    /// constraint id, 0 without a proof).
    pub fn add(&mut self, clause: &[i32], id: u64) {
        if let Some(w) = self.proof.as_mut() {
            if id != 0 {
                w.keep(id);
            }
        }
        if clause.is_empty() {
            self.refuted = true;
        }
        self.clauses.push(clause.to_vec());
    }

    /// Add many derived clauses, or none of them. `lits` holds the clauses
    /// one after the other, each ended by a 0, and `ids` the proof line of
    /// each (not looked at without a proof). Where `add` would end the run on an
    /// allocation that fails, this answers false and leaves the list and the
    /// proof's kept lines as they were: every allocation is made before the
    /// first clause counts as added. `go_on` is asked every 4,096 clauses;
    /// when it says no, nothing is added either.
    pub fn add_all(&mut self, lits: &[i32], ids: &[u64], go_on: &mut dyn FnMut() -> bool) -> bool {
        let before = self.clauses.len();
        if !crate::room::try_make_room(&mut self.clauses, ids.len()) || self.proof.as_mut().is_some_and(|w| !w.reserve_kept(ids.len())) {
            return false;
        }
        let (mut at, mut empty) = (0usize, false);
        for i in 0..ids.len() {
            let mut end = at;
            while lits[end] != 0 {
                end += 1;
            }
            let mut clause: Vec<i32> = Vec::new();
            #[cfg(test)]
            let refused = ADD_ALL_FAILS_AT.with(|f| f.get() == i as u64 + 1);
            #[cfg(not(test))]
            let refused = false;
            if refused || clause.try_reserve_exact(end - at).is_err() || (i % 4096 == 4095 && !go_on()) {
                self.clauses.truncate(before);
                return false;
            }
            clause.extend_from_slice(&lits[at..end]);
            empty |= clause.is_empty();
            self.clauses.push(clause);
            at = end + 1;
        }
        // (nothing can fail from here on: the room for the lines is there)
        if let Some(w) = self.proof.as_mut() {
            for &id in ids {
                if id != 0 {
                    w.keep(id);
                }
            }
        }
        self.refuted |= empty;
        true
    }
}

#[cfg(test)]
thread_local! {
    /// For tests: `add_all` is refused the memory of its clause of this
    /// number, counted from 1 (0: never), in the thread that set it.
    pub(crate) static ADD_ALL_FAILS_AT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// For tests: `room_for` answers "no" from its question of this number
    /// on, counted from 1 (0: never), in the thread that set it; the
    /// questions asked so far are counted in `ROOM_FOR_ASKED`.
    pub(crate) static ROOM_FOR_FAILS_FROM: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static ROOM_FOR_ASKED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// For tests: `room_for` refused from its question `from` on (counted from
/// 1) while this lives, and asked as before once it is dropped.
#[cfg(test)]
pub(crate) struct RefuseRoomFor;

#[cfg(test)]
impl RefuseRoomFor {
    pub(crate) fn from(from: u64) -> RefuseRoomFor {
        ROOM_FOR_ASKED.with(|c| c.set(0));
        ROOM_FOR_FAILS_FROM.with(|f| f.set(from));
        RefuseRoomFor
    }
    /// The questions asked since it was made.
    pub(crate) fn asked(&self) -> u64 {
        ROOM_FOR_ASKED.with(|c| c.get())
    }
}

#[cfg(test)]
impl Drop for RefuseRoomFor {
    fn drop(&mut self) {
        ROOM_FOR_FAILS_FROM.with(|f| f.set(0));
    }
}

/// For the passes' tests of the room for the empty clause (bead 8e2).
#[cfg(test)]
pub(crate) mod testing {
    use super::*;

    /// The formula of `clauses` as the stage builds it.
    pub(crate) fn formula(clauses: &[Vec<i32>]) -> Formula {
        let max_var = clauses.iter().flatten().map(|l| l.abs()).max().unwrap_or(0);
        let mut lits: Vec<i32> = Vec::new();
        for c in clauses {
            lits.extend_from_slice(c);
            lits.push(0);
        }
        build_formula(&lits, max_var)
    }

    /// The formula of a file of tests/fixtures, as the stage builds it.
    pub(crate) fn fixture(name: &str) -> Formula {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
        let (mut lits, mut vars): (Vec<i32>, i32) = (Vec::new(), 0);
        for line in text.lines() {
            if let Some(header) = line.strip_prefix("p cnf ") {
                vars = header.split_whitespace().next().unwrap().parse().unwrap();
            } else if !line.starts_with('c') {
                lits.extend(line.split_whitespace().map(|t| t.parse::<i32>().unwrap()));
            }
        }
        build_formula(&lits, vars)
    }

    /// `n` + 1 pigeons in `n` holes: a clause for every pigeon, then "not
    /// both" for every two pigeons of a hole.
    pub(crate) fn php(n: usize) -> Vec<Vec<i32>> {
        let var = |p: usize, h: usize| (p * n + h + 1) as i32;
        let mut clauses: Vec<Vec<i32>> = (0..=n).map(|p| (0..n).map(|h| var(p, h)).collect()).collect();
        for h in 0..n {
            for a in 0..=n {
                for b in a + 1..=n {
                    clauses.push(vec![-var(a, h), -var(b, h)]);
                }
            }
        }
        clauses
    }

    /// `pass` refutes `f` with the room there. With the room for the empty
    /// clause refused, with a proof file and without, it asks for it, hands
    /// over no empty clause, writes no line that derives it, and leaves a
    /// note that contains `note` (when given).
    pub(crate) fn assert_no_empty_clause_without_its_room(f: &Formula, name: &str, note: Option<&str>, pass: &dyn Fn(&mut Derived)) {
        let nothing = |proof: Option<Writer>| Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: f.vars };
        let empty = |d: &Derived| d.clauses.iter().any(|c| c.is_empty());
        let mut free = nothing(None);
        pass(&mut free);
        assert!(free.refuted && empty(&free), "{}: refuted with the room there: {:?}", name, free.notes);
        let path = std::env::temp_dir().join(format!("sat13-{}-{}-no-room.pbp", name, std::process::id()));
        for proof in [false, true] {
            let w = proof.then(|| Writer::create(path.to_str().unwrap(), f.len() as u64).unwrap());
            let mut d = nothing(w);
            let refuse = RefuseRoomFor::from(1);
            pass(&mut d);
            let asked = refuse.asked();
            drop(refuse);
            assert!(asked >= 1, "{}: the room was not asked for", name);
            assert!(!d.refuted && !empty(&d), "{}: an empty clause without its room: {:?}", name, d.notes);
            if let Some(note) = note {
                assert!(d.notes.iter().any(|n| n.contains(note)), "{}: no note with {:?}: {:?}", name, note, d.notes);
            }
            if let Some(w) = d.proof.take() {
                assert!(!w.refuted && !w.failed, "{}: the proof derives the empty clause", name);
                drop(w);
                // (a line of its own: inside a subproof, indented, the empty
                // clause ends a proof by contradiction of one constraint)
                let text = std::fs::read_to_string(&path).unwrap();
                assert!(!text.lines().any(|l| l == "rup >= 1 ;"), "{}: {}", name, text);
            }
        }
        let _ = std::fs::remove_file(&path);
    }
}

pub fn enabled(solver: &Solver) -> bool {
    solver.options.structtensor != 0 || solver.options.structdouble != 0 || enabled_without_tensor_or_double(solver)
}

/// Whether the stage would be on with the tensor rank pass
/// (src/structtensor.rs) and the double-counting pass (src/structdouble.rs)
/// off.  Where it would not, a run in which those passes step aside has to
/// be the run with the stage off: see the end of the branch without the
/// stage's proof file in `run`, where the buffer then becomes the control
/// split's copy of the input.
fn enabled_without_tensor_or_double(solver: &Solver) -> bool {
    let o = &solver.options;
    o.card != 0 || o.cuts != 0 || o.structplanes != 0 || o.structparts != 0 || o.structenum != 0 || o.structsym != 0 || o.structpoints != 0 || o.structsymext != 0 || o.structparity != 0 || o.structcount != 0 || o.structcsp != 0 || o.gauss != 0 || o.structarith != 0 || o.structsort != 0 || o.structdiv != 0 || o.structdd != 0 || o.structnum != 0 || o.structpair != 0 || o.structmatch != 0 || o.structexcl != 0 || o.structcancel != 0 || o.structrelax != 0 || o.structweigh != 0 || o.freeread != 0 || o.freewalk != 0 || crate::roles::wants_reading(solver)
}

/// The free-choice reading runs (for its report, for the walk, or for the
/// roles of src/roles.rs with `roleread`).
fn reading_on(solver: &Solver) -> bool {
    solver.options.freeread != 0 || solver.options.freewalk != 0 || crate::roles::wants_reading(solver)
}

/// Called once before the parse: turn buffering on when a pass is enabled.
pub fn prepare(solver: &mut Solver) {
    // Not in kissat: with the stage off and the control split on, the parse
    // still adds every literal to the solver and also keeps a copy for the
    // split's sub-solvers (src/control.rs)
    solver.control.keeping = !enabled(solver) && solver.options.ctlsplit != 0;
    if enabled(solver) {
        solver.structure.buffering = true;
        solver.structure.work_limit = (solver.options.structticks as u64).saturating_mul(1000);
        let mut limit = solver.options.structclauses as u64;
        if reading_on(solver) {
            limit = limit.max(solver.options.freereadclauses as u64);
        }
        if solver.options.structweigh != 0 {
            // the weighing-puzzle pass has a clause limit of its own
            limit = limit.max(solver.options.structweighclauses as u64);
        }
        if solver.options.structtensor != 0 {
            // and so has the tensor rank pass (src/structtensor.rs)
            limit = limit.max(solver.options.structtensorclauses as u64);
        }
        if solver.options.structdouble != 0 {
            // and the double-counting pass (src/structdouble.rs)
            limit = limit.max(solver.options.structdoubleclauses as u64);
        }
        solver.structure.buffer_limit = limit;
    }
}

/// The parser's literal sink: buffer, or add to the solver.
#[inline]
pub fn sink(solver: &mut Solver, elit: i32) {
    // Not in kissat: the largest variable the formula uses, for the count by
    // role (src/roles.rs; off by default)
    if solver.roles.tracking {
        crate::roles::used(solver, elit);
    }
    if !solver.structure.buffering {
        crate::internal::add(solver, elit);
        if solver.control.keeping {
            solver.control.formula.push(elit); // not in kissat: src/control.rs
            if elit == 0 {
                // not in kissat: past ctlsplitclauses the copy goes
                solver.control.clauses += 1;
                if crate::control::over_limit(solver, solver.control.clauses) {
                    crate::control::drop_formula(solver);
                }
            }
        }
        return;
    }
    // Not in kissat (src/room.rs): the buffer doubles like any table.  When
    // there is no room for that, the stage is off as it is for a formula
    // with too many clauses: the buffer goes to the solver, piece by piece,
    // and the rest of the file after it.
    if solver.structure.lits.len() == solver.structure.lits.capacity() && !room_for_the_buffer(solver) {
        solver.structure.no_room = true;
        solver.structure.overflow = true;
        flush(solver);
        crate::internal::add(solver, elit);
        return;
    }
    solver.structure.lits.push(elit);
    if elit == 0 {
        solver.structure.clauses += 1;
        if solver.structure.clauses > solver.structure.buffer_limit {
            flush(solver);
            solver.structure.overflow = true;
        }
    } else {
        let v = elit.abs();
        if v > solver.structure.max_var {
            solver.structure.max_var = v;
        }
    }
}

/// Not in kissat (src/room.rs): whether the buffer may double.  A small one
/// always; a large one when the doubling leaves the reserve free.
fn room_for_the_buffer(solver: &Solver) -> bool {
    let held = 4 * solver.structure.lits.capacity() as u64;
    if 2 * held < crate::room::small() {
        return true;
    }
    crate::room::ask(crate::room::growth(held, 2 * held)).is_ok()
}

/// Not in kissat (src/room.rs): the buffer handed to the solver in file
/// order and given back as it goes, a sixteenth at a time, so that the
/// buffer and the solver's own copy of the formula are never both whole in
/// memory.  For the paths where nothing reads the buffer afterwards.  (It is
/// turned around once and then taken from its end, which is the file's
/// beginning: a table can only be cut at its end.)
fn hand_over(solver: &mut Solver, mut lits: Vec<i32>) {
    lits.reverse();
    let piece = (lits.len() / 16).max(1 << 16);
    while !lits.is_empty() {
        let keep = lits.len().saturating_sub(piece);
        for i in (keep..lits.len()).rev() {
            crate::internal::add(solver, lits[i]);
        }
        lits.truncate(keep);
        lits.shrink_to(keep);
    }
}

/// Not in kissat (src/room.rs): the buffer goes to the solver when no pass
/// of the stage reads it any more, on the paths where it was kept for the
/// weighing-puzzle pass (src/structweigh.rs) or the tensor rank pass
/// (src/structtensor.rs) alone.  Piece by piece (`hand_over`), so that it is
/// not held whole while the solver is loaded.
///
/// One reader can be left, the control split (src/control.rs; `split`: it
/// may run), which wants the whole formula after the load, as it has it
/// without the pass.  The buffer then stays and becomes the split's copy,
/// with no second copy made: when the formula is within the split's clause
/// limit, and a solver for it has room beside the buffer (`room::helper`,
/// the estimate for a solver of a formula this size).  Without that room
/// there is no split, as on the other paths.
fn release(solver: &mut Solver, lits: Vec<i32>, split: bool) {
    release_behind(solver, lits, &[], split)
}

/// `release` behind the clauses the double-counting pass
/// (src/structdouble.rs) derived past `structclauses`: they go to the
/// solver first, and the control split's copy, where there is one, has
/// them first too, as `control::keep` makes it at the stage's end. The
/// copy is the buffer itself, grown by those clauses in place, with room
/// asked for a second copy of it (what growing it can take for a moment).
fn release_behind(solver: &mut Solver, mut lits: Vec<i32>, derived: &[Vec<i32>], split: bool) {
    for c in derived {
        for &l in c {
            crate::internal::add(solver, l);
        }
        crate::internal::add(solver, 0);
    }
    if split && solver.options.ctlsplit != 0 {
        let extra: usize = derived.iter().map(|c| c.len() + 1).sum();
        let vars = derived_max_var(derived, solver.structure.max_var).max(0) as u64;
        if crate::control::over_limit(solver, solver.structure.clauses) {
            crate::control::drop_formula(solver);
        } else if crate::room::helper(vars, (lits.len() + extra) as u64) {
            for &l in &lits {
                crate::internal::add(solver, l);
            }
            if extra > 0 {
                let n = lits.len();
                if crate::room::ask(4 * (n + extra) as u64).is_err() || lits.try_reserve_exact(extra).is_err() {
                    // no copy: the formula is in the solver, and there is
                    // no split, as on the other paths without room
                    crate::control::drop_formula(solver);
                    solver.control.no_room = true;
                    return;
                }
                lits.resize(n + extra, 0);
                lits.copy_within(0..n, extra);
                let mut i = 0;
                for c in derived {
                    lits[i..i + c.len()].copy_from_slice(c);
                    i += c.len();
                    lits[i] = 0;
                    i += 1;
                }
            }
            solver.control.formula = lits;
            return;
        } else {
            crate::control::drop_formula(solver);
            solver.control.no_room = true;
        }
    }
    hand_over(solver, lits);
}

/// Hand the buffer to the solver in file order and turn buffering off.
fn flush(solver: &mut Solver) {
    solver.structure.buffering = false;
    let lits = std::mem::take(&mut solver.structure.lits);
    if solver.structure.no_room {
        // not in kissat (src/room.rs): no room, so no copy for the control
        // split either
        hand_over(solver, lits);
        if solver.options.ctlsplit != 0 {
            crate::control::drop_formula(solver);
            solver.control.no_room = true;
        }
        return;
    }
    for &l in &lits {
        crate::internal::add(solver, l);
    }
    // Not in kissat: the control split still needs the whole formula, so the
    // flushed part is kept and the parse goes on copying (src/control.rs),
    // up to ctlsplitclauses input clauses
    if solver.options.ctlsplit != 0 {
        solver.control.clauses = solver.structure.clauses;
        if crate::control::over_limit(solver, solver.control.clauses) {
            crate::control::drop_formula(solver);
        } else {
            solver.control.formula = lits;
            solver.control.keeping = true;
        }
    }
}

pub(crate) fn build_formula(lits: &[i32], max_var: i32) -> Formula {
    let mut f = Formula { lits: Vec::with_capacity(lits.len()), start: vec![0], taut: Vec::new(), dup: Vec::new(), vars: max_var };
    let mut seen: Vec<u8> = vec![0; max_var as usize + 1]; // 1 = positive seen, 2 = negative, 3 = both
    let mut cur: Vec<i32> = Vec::new();
    for &l in lits {
        if l != 0 {
            cur.push(l);
            continue;
        }
        let mut taut = false;
        let mut out: Vec<i32> = Vec::with_capacity(cur.len());
        for &x in &cur {
            let v = x.unsigned_abs() as usize;
            let bit = if x > 0 { 1 } else { 2 };
            if seen[v] & (3 - bit) != 0 {
                taut = true;
            }
            if seen[v] & bit == 0 {
                seen[v] |= bit;
                out.push(x);
            }
        }
        for &x in &cur {
            seen[x.unsigned_abs() as usize] = 0;
        }
        if !taut {
            f.lits.extend_from_slice(&out);
        }
        f.taut.push(taut);
        f.dup.push(out.len() < cur.len());
        f.start.push(f.lits.len() as u32);
        cur.clear();
    }
    f
}

/// Files the generated artifacts may not alias: the input, the proof, an
/// output file, the policy log and the wrapper's reserved files.
fn artifact_clash(path: &str, taken: &[(&str, &str)]) -> Option<String> {
    for (what, other) in taken {
        if crate::policy_log::same_path(path, other) {
            return Some(format!("'{}' is the {} file", path, what));
        }
    }
    if let Some(stream) = crate::policy_log::standard_stream_behind(path) {
        return Some(format!("'{}' is the file behind this process's {}", path, stream));
    }
    None
}

/// The files this run owns or reads, which the artifacts may not alias.
fn owned_files<'a>(taken: &[(&'a str, &'a str)], log_path: &'a str, reserved: &'a str) -> Vec<(&'a str, &'a str)> {
    let mut all: Vec<(&str, &str)> = taken.to_vec();
    if !log_path.is_empty() {
        all.push(("policy log", log_path));
    }
    for line in reserved.lines() {
        if !line.trim().is_empty() {
            all.push(("wrapper-reserved", line.trim()));
        }
    }
    all
}

/// Remove the sidecars of an earlier run at this proof path, unless one of
/// them is a file this run owns; returns the reason they are still there
/// (a clash, or a file that exists and cannot be removed).
fn retire_sidecars(pbp: &str, der: &str, all: &[(&str, &str)]) -> Option<String> {
    if let Some(why) = artifact_clash(pbp, all).or_else(|| artifact_clash(der, all)) {
        return Some(why);
    }
    for path in [pbp, der] {
        match std::fs::remove_file(path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Some(format!("cannot remove the earlier '{}': {}", path, e)),
        }
    }
    None
}

/// Run the enabled passes on the buffered formula, then feed the solver.
/// `proof_path` is the DRAT proof path the application opened, if any;
/// `taken` names the files this run owns or reads, which the artifacts
/// may not alias. When the artifacts cannot be written the passes do not
/// run and the formula goes to the solver as parsed.
/// Err(text) when a pass is enabled and the proof path's sidecars cannot
/// be used (one aliases a file of this run, or an earlier run's sidecar
/// cannot be removed): the gate could not check the answer, so the run
/// does not start.
/// The policy log's path, the wrapper's reserved paths (one a line) and the
/// policy's weights file: files a sidecar may not alias.
fn reserved_paths(solver: &Solver) -> (String, String, String) {
    let log_path: String = solver.policy.log.as_ref().map(|l| l.path.clone()).unwrap_or_default();
    let reserved = std::env::var("SAT_POLICY_LOG_RESERVED").unwrap_or_default();
    // the weights file of a learned policy (SAT_POLICY=<path>) is read, not
    // written, but it is a file this run must not delete
    let weights: String = match std::env::var("SAT_POLICY") {
        Ok(v) if !matches!(v.trim(), "" | "stock" | "random" | "jitter") => v.trim().to_string(),
        _ => String::new(),
    };
    (log_path, reserved, weights)
}

/// Not in kissat (bead SAT-playground-m6x): why `path`, a part of a VeriPB
/// proof that the run removes and then writes (`--veripb=1`), may not be
/// used. The rule of the stage's own sidecars: none of `taken`, the policy
/// log, a path the wrapper reserved, the policy's weights file, or the file
/// behind a standard stream.
pub fn part_clash(solver: &Solver, path: &str, taken: &[(&str, &str)]) -> Option<String> {
    let (log_path, reserved, weights) = reserved_paths(solver);
    let mut all: Vec<(&str, &str)> = owned_files(taken, &log_path, &reserved);
    if !weights.is_empty() {
        all.push(("weights", weights.as_str()));
    }
    artifact_clash(path, &all)
}

pub fn run(solver: &mut Solver, proof_path: Option<&str>, taken: &[(&str, &str)]) -> Result<(), String> {
    // the sidecar paths and the files they may not alias (the proof on
    // stdout has no sidecar path at all)
    let (log_path, reserved, weights) = reserved_paths(solver);
    let mut all: Vec<(&str, &str)> = owned_files(taken, &log_path, &reserved);
    if !weights.is_empty() {
        all.push(("weights", weights.as_str()));
    }
    let sidecars: Option<(String, String)> = match proof_path {
        Some(p) if p != "-" => Some((format!("{}.pbp", p), format!("{}.derived.cnf", p))),
        _ => None,
    };
    if !solver.structure.buffering {
        // off, or overflowed and flushed during the parse: an earlier run's
        // sidecars at this proof path would mislead the gate, so they go
        // (never a file this run owns); a sidecar that stays is reported,
        // since the gate would then check the wrong proof
        if let Some((pbp, der)) = &sidecars {
            if let Some(why) = retire_sidecars(pbp, der, &all) {
                if enabled(solver) {
                    return Err(format!("structure pass: {}", why));
                }
                crate::print::message(solver, format!("structure sidecars of an earlier run remain: {}", why));
                println!("c structure sidecars stale: {}", why);
            }
        }
        if solver.structure.no_room {
            // not in kissat (src/room.rs): the buffer itself found no room
            crate::print::message(solver, "structure pass off: no room for the formula's buffer under the memory limit".to_string());
            println!("c structure status=no-room");
            if solver.options.structweigh != 0 {
                println!("c structweigh status=no-room");
            }
            if solver.options.structtensor != 0 {
                println!("c structtensor status=no-room where=buffer");
            }
            if solver.options.structpair != 0 {
                println!("c structpair status=no-room where=buffer");
            }
            if solver.options.structmatch != 0 {
                println!("c structmatch status=no-room where=buffer");
            }
            if solver.options.structexcl != 0 {
                println!("c structexcl status=no-room where=buffer");
            }
            if solver.options.structcancel != 0 {
                println!("c structcancel status=no-room where=buffer");
            }
            if solver.options.structrelax != 0 {
                println!("c structrelax status=no-room where=buffer");
            }
            if solver.options.structparts != 0 {
                println!("c structparts status=no-room where=buffer");
            }
            if solver.options.structdouble != 0 {
                println!("c structdouble status=no-room where=buffer");
            }
            if solver.options.freeread != 0 {
                println!("c freeread status=no-room");
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, "no-room");
            }
        } else if solver.structure.overflow {
            crate::print::message(solver, format!("structure pass off: more than {} clauses", solver.options.structclauses));
            if solver.options.structpair != 0 {
                println!("c structpair status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structmatch != 0 {
                println!("c structmatch status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structexcl != 0 {
                println!("c structexcl status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structcancel != 0 {
                println!("c structcancel status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structrelax != 0 {
                println!("c structrelax status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structparts != 0 {
                println!("c structparts status=overflow structclauses={}", solver.options.structclauses);
            }
            if solver.options.structweigh != 0 {
                println!("c structweigh status=overflow structweighclauses={}", solver.options.structweighclauses);
            }
            if solver.options.structtensor != 0 {
                println!("c structtensor status=overflow structtensorclauses={}", solver.options.structtensorclauses);
            }
            if solver.options.structdouble != 0 {
                println!("c structdouble status=overflow structdoubleclauses={}", solver.options.structdoubleclauses);
            }
            if solver.options.freeread != 0 {
                println!("c freeread status=overflow structclauses={} freereadclauses={}", solver.options.structclauses, solver.options.freereadclauses);
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, "overflow");
            }
        }
        return Ok(());
    }
    if solver.structure.clauses > solver.options.structclauses as u64 {
        // more clauses than the passes take, buffered only for the free-choice
        // reading (freereadclauses): the passes stay off, as on an overflow,
        // the reading and the walk run, and the formula goes to the solver in
        // file order as it would have during the parse
        solver.structure.buffering = false;
        let lits = std::mem::take(&mut solver.structure.lits);
        if let Some((pbp, der)) = &sidecars {
            if let Some(why) = retire_sidecars(pbp, der, &all) {
                return Err(format!("structure pass: {}", why));
            }
        }
        crate::print::message(solver, format!("structure pass off: more than {} clauses", solver.options.structclauses));
        if solver.options.structpair != 0 {
            // the pairing pass (src/structpair.rs) is a pass of the stage:
            // not past the stage's clause limit
            println!("c structpair status=overflow structclauses={}", solver.options.structclauses);
        }
        if solver.options.structmatch != 0 {
            // the matching pass (src/structmatch.rs), a pass of the stage too
            println!("c structmatch status=overflow structclauses={}", solver.options.structclauses);
        }
        if solver.options.structexcl != 0 {
            // and its step with the implied pairs (src/structexcl.rs)
            println!("c structexcl status=overflow structclauses={}", solver.options.structclauses);
        }
        if solver.options.structcancel != 0 {
            println!("c structcancel status=overflow structclauses={}", solver.options.structclauses);
        }
        if solver.options.structrelax != 0 {
            // the pass for rows of relaxed constraints (src/structrelax.rs), a pass of the stage too
            println!("c structrelax status=overflow structclauses={}", solver.options.structclauses);
        }
        if solver.options.structparts != 0 {
            // the parts pass (src/structparts.rs), a pass of the stage too
            println!("c structparts status=overflow structclauses={}", solver.options.structclauses);
        }
        let start = solver.statistics.ticks;
        // the weighing-puzzle pass (src/structweigh.rs) first: it needs no
        // proof file and no copy of the formula
        let weighed = solver.options.structweigh != 0 && {
            let pass = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
            let built = weigh(solver, &lits);
            drop(pass);
            built
        };
        // the tensor rank pass (src/structtensor.rs) next: it reads the
        // input as parsed too, and its refutation goes into the solver's own
        // DRAT proof, so it needs no file of the stage either
        if let Some(refutation) = tensor(solver, &lits, weighed) {
            // refuted: no reading, no walk and no split
            skip_refuted(solver);
            solver.structure.work = solver.statistics.ticks.saturating_sub(start);
            refute(solver, refutation, &lits);
            release(solver, lits, false);
            return Ok(());
        }
        // the buffer may be here for those passes alone: the free-choice
        // reading keeps its own conditions, and so does the double-counting
        // pass (src/structdouble.rs), which runs here alone on the buffer
        let reading = reading_on(solver) && solver.structure.clauses <= solver.options.freereadclauses as u64;
        let double = !weighed && solver.options.structdouble != 0 && solver.structure.clauses <= solver.options.structdoubleclauses as u64;
        if !weighed && solver.options.structdouble != 0 && !double {
            // (the buffer may be here for the free-choice reading)
            println!("c structdouble status=overflow structdoubleclauses={}", solver.options.structdoubleclauses);
        }
        if weighed || (!reading && !double) {
            if weighed {
                skip_reading(solver);
                if solver.options.structdouble != 0 {
                    println!("c structdouble status=skipped where=model-built");
                }
            } else {
                if reading_on(solver) {
                    if solver.options.freeread != 0 {
                        println!("c freeread status=overflow structclauses={} freereadclauses={}", solver.options.structclauses, solver.options.freereadclauses);
                    }
                    if solver.options.freewalk != 0 {
                        crate::freewalk::unread(solver, "overflow");
                    }
                }
            }
            // Not in kissat (src/room.rs): nothing of the stage reads the
            // buffer after this (it was here for the weighing pass alone, or
            // that pass has built its model), so it goes to the solver
            // without being held whole beside the solver's own copy. With a
            // model built there is no split either.
            solver.structure.work = solver.statistics.ticks.saturating_sub(start);
            release(solver, lits, !weighed);
            return Ok(());
        }
        if !reading && reading_on(solver) {
            // (the buffer is here for the double-counting pass)
            if solver.options.freeread != 0 {
                println!("c freeread status=overflow structclauses={} freereadclauses={}", solver.options.structclauses, solver.options.freereadclauses);
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, "overflow");
            }
        }
        if !reading {
            // no reading on this path
        } else if proof_path == Some("-") {
            if solver.options.freeread != 0 {
                println!("c freeread status=off (the structure pass cannot write its proof)");
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, "off");
            }
        } else if !room_for_the_reading(solver, lits.len()) {
            // not in kissat (src/room.rs): no reading, and the buffer goes
            // to the solver piece by piece, with no copy for the split
            crate::print::message(solver, "free-choice reading off: no room for its tables under the memory limit".to_string());
            if solver.options.freeread != 0 {
                println!("c freeread status=no-room");
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, "no-room");
            }
            if double {
                // (memory is short: the double-counting pass does not start either)
                println!("c structdouble status=no-room where=stage");
            }
            hand_over(solver, lits);
            if solver.options.ctlsplit != 0 {
                crate::control::drop_formula(solver);
                solver.control.no_room = true;
            }
            return Ok(());
        } else {
            // not in kissat (src/room.rs): when memory gets short the
            // reading is told to stop through its stop flag
            let pass = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
            let formula = build_formula(&lits, solver.structure.max_var);
            let stop: *const std::sync::atomic::AtomicBool = &solver.termination.flagged;
            // SAFETY: the flag outlives the pass and is only read through it
            let stop_ref: &std::sync::atomic::AtomicBool = unsafe { &*stop };
            free_choices(solver, &formula, &lits, false, stop_ref);
            if pass.short() {
                println!("c structure status=short-of-room");
            }
            drop(formula);
            drop(pass);
        }
        // Not in kissat: the double-counting pass, last, alone on the buffer
        // (bead SAT-playground-d96.123.1), with the stage's proof files
        let derived: Vec<Vec<i32>> = if double { large_double(solver, &lits, proof_path, &sidecars) } else { Vec::new() };
        solver.structure.work = solver.statistics.ticks.saturating_sub(start);
        if !reading {
            // Not in kissat (src/room.rs): the buffer was here for the
            // double-counting pass alone, and nothing of the stage reads it
            // after the pass, so it goes to the solver piece by piece behind
            // the pass's clauses, held whole only where it becomes the
            // control split's copy: whether the pass handed clauses, found
            // nothing or stepped aside for lack of memory, the buffer and the
            // solver's copy of the formula are never both whole in memory
            // (review round 1)
            release_behind(solver, lits, &derived, true);
            return Ok(());
        }
        for c in &derived {
            for &l in c {
                crate::internal::add(solver, l);
            }
            crate::internal::add(solver, 0);
        }
        for &l in &lits {
            crate::internal::add(solver, l);
        }
        crate::control::keep(solver, &derived, &lits); // not in kissat; nothing with ctlsplit off
        keep_input(solver, lits);
        return Ok(());
    }
    solver.structure.buffering = false;
    let lits = std::mem::take(&mut solver.structure.lits);
    let mut proof: Option<Writer> = None;
    let mut proof_ok = true;
    // what the reading's status line says when the stage is off
    let mut why_off = "off (the structure pass cannot write its proof)";
    let mut why_unread: &'static str = "off";
    if !room_for_the_passes(solver, lits.len()) {
        // not in kissat (src/room.rs): an earlier run's sidecars at this
        // proof path would mislead the gate, as on the other paths
        if let Some((pbp, der)) = &sidecars {
            if let Some(why) = retire_sidecars(pbp, der, &all) {
                return Err(format!("structure pass: {}", why));
            }
        }
        crate::print::message(solver, "structure pass off: no room for its tables under the memory limit".to_string());
        println!("c structure status=no-room");
        why_off = "no-room";
        why_unread = "no-room";
        proof_ok = false;
    } else if proof_path == Some("-") {
        crate::print::message(solver, "structure pass off: the proof goes to stdout, which has no sidecar files".to_string());
        proof_ok = false;
    } else if let Some((pbp, der)) = &sidecars {
        match retire_sidecars(pbp, der, &all) {
            Some(why) => {
                // the formula is still buffered: nothing was fed to the solver
                return Err(format!("structure pass: {}", why));
            }
            None => match Writer::create(pbp, solver.structure.clauses) {
                Ok(w) => proof = Some(w),
                Err(e) => {
                    crate::print::message(solver, format!("structure pass off: cannot write {}: {}", pbp, e));
                    proof_ok = false;
                }
            },
        }
    }
    if !proof_ok {
        // The weighing-puzzle pass (src/structweigh.rs) runs without the
        // stage's proof file too: it writes no proof, it builds a model and
        // checks it. Not without room for the stage's tables.
        let mut weighed = false;
        let start = solver.statistics.ticks;
        if solver.options.structweigh != 0 {
            if why_unread == "no-room" {
                println!("c structweigh status=no-room");
            } else {
                let pass = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                weighed = weigh(solver, &lits);
                drop(pass);
                solver.structure.work = solver.statistics.ticks.saturating_sub(start);
            }
        }
        // The tensor rank pass (src/structtensor.rs) runs without the
        // stage's proof file too: its refutation goes into the solver's own
        // DRAT proof, wherever that is written. Not without room for the
        // stage's tables.
        let mut tensored: Option<crate::structtensor::Refutation> = None;
        if solver.options.structtensor != 0 {
            if why_unread == "no-room" {
                println!("c structtensor status=no-room where=stage");
            } else {
                tensored = tensor(solver, &lits, weighed);
                solver.structure.work = solver.statistics.ticks.saturating_sub(start);
            }
        }
        if solver.options.structpair != 0 {
            // the pairing pass (src/structpair.rs) refutes with a proof in
            // the stage's file: without that file it does not run
            println!("c structpair status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structmatch != 0 {
            // the matching pass (src/structmatch.rs) too
            println!("c structmatch status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structexcl != 0 {
            // and its step with the implied pairs (src/structexcl.rs)
            println!("c structexcl status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structcancel != 0 {
            println!("c structcancel status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structrelax != 0 {
            // the pass for rows of relaxed constraints (src/structrelax.rs) too
            println!("c structrelax status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structparts != 0 {
            // the parts pass (src/structparts.rs) too
            println!("c structparts status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if solver.options.structdouble != 0 {
            // and the double-counting pass (src/structdouble.rs)
            println!("c structdouble status={}", if why_unread == "no-room" { "no-room where=stage" } else { "off where=no-proof-file" });
        }
        if weighed {
            skip_reading(solver);
        } else {
            if solver.options.freeread != 0 {
                println!("c freeread status={}", why_off);
            }
            if solver.options.freewalk != 0 {
                crate::freewalk::unread(solver, why_unread);
            }
        }
        let refuted = tensored.is_some();
        if let Some(refutation) = tensored {
            // the tensor rank pass's lines and the empty clause, before the
            // formula (whose clauses the solver then skips)
            refute(solver, refutation, &lits);
        }
        // The formula goes to the solver as parsed, and nothing of the stage
        // reads the buffer after this. One reader can be left, the control
        // split (src/control.rs). Where the stage is on for the tensor rank
        // pass or the double-counting pass alone (the latter does not run
        // without the stage's proof file), the run without them has the
        // stage off, and its parse keeps the input for the split
        // (`prepare`): so here, where they have stepped aside, the buffer
        // becomes that copy (`release`). With another pass on, the run
        // without them ends here too, with no copy, and the buffer is given
        // back as it goes; after a refutation there is nothing to split.
        if !refuted && !enabled_without_tensor_or_double(solver) {
            release(solver, lits, true);
        } else {
            hand_over(solver, lits);
        }
        return Ok(());
    }
    let mut derived = Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: solver.structure.max_var };
    // the split bound's lines for the DRAT proof (src/structparts.rs,
    // `Lifted`): written at the end, once this stage's files are complete
    let mut lifted: Vec<crate::structparts::Lifted> = Vec::new();
    // the passes count their work straight into statistics.ticks, so a
    // signal during the pass reports it, and they stop on the termination
    // flag (a time limit or a signal)
    let start = solver.statistics.ticks;
    // The weighing-puzzle pass (src/structweigh.rs) first, with a limit of
    // its own: it reads the input as parsed, derives nothing, and a model it
    // builds makes every other pass needless. Where it declines at its first
    // test it has done no work. Where it read further its work has moved
    // the clock, and the stage's base limits are tick counts to stop at: so
    // they are taken again from where it stopped, as after the point step,
    // and every later pass has the allowance it would have had.
    let weighed = solver.options.structweigh != 0 && {
        let pass = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
        let built = weigh(solver, &lits);
        drop(pass);
        built
    };
    if weighed {
        skip_reading(solver);
        if solver.options.structpair != 0 {
            println!("c structpair status=skipped where=model-built");
        }
        if solver.options.structmatch != 0 {
            println!("c structmatch status=skipped where=model-built");
        }
        if solver.options.structexcl != 0 {
            println!("c structexcl status=skipped where=model-built");
        }
        if solver.options.structcancel != 0 {
            println!("c structcancel status=skipped where=model-built");
        }
        if solver.options.structrelax != 0 {
            println!("c structrelax status=skipped where=model-built");
        }
        if solver.options.structparts != 0 {
            println!("c structparts status=skipped where=model-built");
        }
        if solver.options.structdouble != 0 {
            println!("c structdouble status=skipped where=model-built");
        }
    }
    // The tensor rank pass (src/structtensor.rs) next, with a limit of its
    // own: it reads the input as parsed and derives nothing unless it
    // refutes. Where it declines at its first test it has done no work;
    // where it read further its work has moved the clock, and the limits
    // below are taken after it for that reason. Its refutation is not a
    // clause of the stage's files: the helper's lines go into the solver's
    // DRAT proof below, once those files are complete, and the solver gets
    // the empty clause. Every pass behind it sees a refuted formula and
    // says so in its line.
    let tensored = tensor(solver, &lits, weighed);
    if tensored.is_some() {
        derived.refuted = true;
    }
    // the passes' work counts in the work clock and against the tick limit:
    // the budgets are the tick counts the passes may reach, the base one
    // for looking, the larger one (structmore) once a symmetry matrix has
    // been found and verified, so a cell with structure gets more
    let budget = cap(solver.structure.work_limit, solver);
    let more = cap((solver.options.structmore as u64).saturating_mul(1000), solver).max(budget);
    if proof_ok && !weighed {
        // not in kissat (src/room.rs): the passes take memory in tables
        // nobody asks about one by one.  When the process comes into its
        // reserve while they run, their stop flag is raised: they wind down
        // as for a time limit, what they derived so far stays, and the flag
        // is lowered again when `pass` goes, at the end of this block.
        let pass = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
        let formula = build_formula(&lits, solver.structure.max_var);
        let stop: *const std::sync::atomic::AtomicBool = &solver.termination.flagged;
        // SAFETY: the flag outlives the pass and is only read through it
        let stop_ref: &std::sync::atomic::AtomicBool = unsafe { &*stop };
        let (mut budget, mut more) = (budget, more);
        let mut pointed = false;
        if solver.options.structpoints != 0 && !derived.refuted {
            // the point step (src/structpoints.rs) first, within a limit of
            // its own: the parity and symmetry passes log redundance steps
            // with symmetries as witnesses, which would have to map its
            // chains, so once it has added chains they stay out; otherwise
            // they run with their limits counted from where it stopped
            let own = cap((solver.options.structpointsticks as u64).saturating_mul(1000), solver);
            let before = solver.statistics.ticks;
            let notes = derived.notes.len();
            crate::structpoints::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref);
            if derived.notes.len() == notes {
                derived.notes.push(format!("points: no point symmetry, work {}K", solver.statistics.ticks.saturating_sub(before) / 1000));
            }
            pointed = !derived.clauses.is_empty();
            budget = cap(solver.structure.work_limit, solver);
            more = cap((solver.options.structmore as u64).saturating_mul(1000), solver).max(budget);
            if pointed {
                for (on, what) in [(solver.options.structparity, "parity"), (solver.options.structsym, "symmetry")] {
                    if on != 0 {
                        derived.notes.push(format!("{}: skipped after the point step's chains", what));
                    }
                }
            }
        }
        if solver.options.structparity != 0 && !derived.refuted && !pointed {
            crate::structparity::run(&formula, &mut derived, budget, &mut solver.statistics.ticks, stop_ref);
        }
        // the symmetry pass's lex-leader mode (bead SAT-playground-d96.31.10,
        // `structsymlex`, off by default): its line says what it did whenever
        // the option is on and the stage ran its passes
        let mut lex = crate::structsym::Lex::new(solver.options.structsymlex != 0, solver.options.structsymlexvars.max(2) as usize);
        lex.hard = cap(u64::MAX, solver);
        let refuted_before = derived.refuted;
        if solver.options.structsym != 0 && !derived.refuted && !pointed {
            // SAFETY: the flag outlives the pass and is only read through it
            let stopped_ref: &std::sync::atomic::AtomicBool = unsafe { &*(&solver.termination.stopped as *const std::sync::atomic::AtomicBool) };
            crate::structsym::run(&formula, &mut derived, budget, more, &mut solver.statistics.ticks, stop_ref, &mut lex, stopped_ref);
        }
        if lex.on && lex.status != "added" && lex.work > 0 {
            // the mode worked and wrote nothing: the stage's base limits (tick
            // counts to stop at) move on by its work, as the symmetry pass's
            // own did, so the XOR reading below has the allowance it would
            // have had without the mode (Codex review round 4)
            // (`more`, the symmetry pass's larger limit, is read by no pass
            // behind it)
            budget = budget.saturating_add(lex.work).min(lex.hard.max(budget));
        }
        if lex.on {
            if solver.options.structsym == 0 {
                println!("c structsymlex status=skipped where=structsym-off");
            } else if pointed {
                println!("c structsymlex status=skipped where=points");
            } else if refuted_before {
                println!("c structsymlex status=skipped where=refuted-before");
            } else {
                println!(
                    "c structsymlex status={}{} fixings={} matrices={} rows={} vars={} chains={} clauses={} helpers={} work={}",
                    lex.status,
                    if lex.why.is_empty() { String::new() } else { format!(" where={}", lex.why) },
                    lex.fixings,
                    lex.matrices,
                    lex.rows,
                    lex.vars,
                    lex.chains,
                    lex.clauses,
                    lex.helpers,
                    lex.work
                );
            }
        }
        if solver.options.structarith != 0 && !derived.refuted {
            // the linear arithmetic pass (src/structarith.rs), with a limit
            // of its own from where the earlier passes stopped: it reads the
            // input clauses alone
            let own = cap((solver.options.structarithticks as u64).saturating_mul(1000), solver);
            let hard = cap(u64::MAX, solver); // the tick limit itself: nothing runs past it
            let before = solver.statistics.ticks;
            let notes = derived.notes.len();
            // (the un-fuse step, bead skz.28: with `structarithunfuse` a
            // run that declines over half-adder carries no cell makes names
            // the full adders to take apart, and the pass runs once more
            // without them, both ways, within the same limit)
            let unfuse_on = solver.options.structarithunfuse != 0;
            let mut ban: Vec<i32> = Vec::new();
            crate::structarith::run(&formula, &mut derived, own, hard, &mut solver.statistics.ticks, stop_ref, false, &[], if unfuse_on { Some(&mut ban) } else { None });
            if derived.notes.len() == notes && !derived.refuted && solver.statistics.ticks < own && !stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                // once more with the product rows taking their operands
                // from the cells (a mapped AND tree against another, bead
                // skz.15), within what is left of the pass's own limit
                crate::structarith::run(&formula, &mut derived, own, hard, &mut solver.statistics.ticks, stop_ref, true, &[], if unfuse_on { Some(&mut ban) } else { None });
            }
            if unfuse_on && !ban.is_empty() {
                ban.sort_unstable();
                ban.dedup();
                for rows in [false, true] {
                    if derived.notes.len() == notes && !derived.refuted && solver.statistics.ticks < own && !stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                        crate::structarith::run(&formula, &mut derived, own, hard, &mut solver.statistics.ticks, stop_ref, rows, &ban, None);
                    }
                }
            }
            if derived.notes.len() == notes && solver.options.structkara != 0 && !derived.refuted {
                // the Karatsuba step (src/structkara.rs, bead skz.28): one
                // side read as the lec_mult generator's Karatsuba
                // multiplier, when the pass itself has declined, within
                // what is left of the pass's own limit
                crate::structkara::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref);
            }
            if derived.notes.len() == notes {
                // what the pass cost where it found nothing, for the reports
                derived.notes.push(format!("arithmetic: no adder miter, work {}K", solver.statistics.ticks.saturating_sub(before) / 1000));
            }
        }
        if solver.options.structsort != 0 && !derived.refuted {
            // the sorter pass (src/structsort.rs), with a limit of its own
            // from where the earlier passes stopped: it refutes from the
            // input clauses alone
            let own = cap((solver.options.structsortticks as u64).saturating_mul(1000), solver);
            let hard = cap(u64::MAX, solver);
            let before = solver.statistics.ticks;
            let notes = derived.notes.len();
            crate::structsort::run(&formula, &mut derived, own, hard, &mut solver.statistics.ticks, stop_ref);
            if derived.notes.len() == notes {
                derived.notes.push(format!("sorter: no sorter miter, work {}K", solver.statistics.ticks.saturating_sub(before) / 1000));
            }
        }
        if solver.options.structdiv != 0 && !derived.refuted {
            // the divider and square-root pass (src/structdiv.rs), with a
            // limit of its own from where the earlier passes stopped: it
            // reads the input clauses alone
            let own = cap((solver.options.structdivticks as u64).saturating_mul(1000), solver);
            let hard = cap(u64::MAX, solver);
            let before = solver.statistics.ticks;
            let notes = derived.notes.len();
            crate::structdiv::run(&formula, &mut derived, own, hard, &mut solver.statistics.ticks, stop_ref, solver.options.structdivassume != 0);
            if derived.notes.len() == notes {
                derived.notes.push(format!("div/sqrt: no divider or square-root miter, work {}K", solver.statistics.ticks.saturating_sub(before) / 1000));
            }
        }
        if solver.options.structdd != 0 && !derived.refuted {
            // the counting pass, step two (src/structdd.rs): a count written
            // as a decision diagram, within a limit of its own from where
            // the earlier passes stopped; it refutes from the input clauses
            // alone
            let own = cap((solver.options.structddticks as u64).saturating_mul(1000), solver);
            let before = solver.statistics.ticks;
            let notes = derived.notes.len();
            crate::structdd::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref);
            if derived.notes.len() == notes {
                derived.notes.push(format!("decision-diagram count: nothing refuted, work {}K", solver.statistics.ticks.saturating_sub(before) / 1000));
            }
        }
        if solver.options.structcount != 0 && !derived.refuted {
            // last, with a limit of its own (structcountticks from where
            // the other passes stopped): it refutes from the input clauses
            // alone, whatever the earlier passes derived, and on a formula
            // without the structure it would spend whatever it is given
            let own = cap((solver.options.structcountticks as u64).saturating_mul(1000), solver);
            crate::structcount::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref);
        }
        if solver.options.gauss != 0 && !derived.refuted {
            // the parity engine's XOR constraints (src/gauss.rs), read
            // from the input within the base budget
            let (xors, mixed, subsumed) = crate::structparity::xors(&formula, budget, &mut solver.statistics.ticks, stop_ref, solver.options.gausssubsumed != 0);
            if let Some(sub) = subsumed {
                // (option gausssubsumed, bead SAT-playground-d96.31.9: also
                // the parity constraints that lack a clause which a shorter
                // clause of the formula subsumes)
                println!(
                    "c gausssubsumed status={} candidates={} constraints={} clauses={} work={}",
                    if !sub.cut.is_empty() {
                        sub.cut
                    } else if sub.read > 0 {
                        "read"
                    } else {
                        "none"
                    },
                    sub.candidates,
                    sub.read,
                    sub.clauses,
                    sub.work
                );
            }
            solver.gauss.xors = xors;
            solver.gauss.mixed = mixed;
        }
        if solver.options.structpair != 0 {
            // the pairing pass (src/structpair.rs): groups "exactly one of
            // these" by unit propagation over the input alone, refuted when
            // some of them add up to an odd number of ones over an even
            // count of every variable. It derives nothing unless it refutes,
            // and then every line of its proof is in the stage's stream.
            // Behind everything that stops at the stage's base limit (the
            // XOR reading just above), as the number pass is and for the
            // same reason; its own limit is taken here, when it starts, and
            // so is the limit of every pass behind it. It runs in a guard
            // of its own (src/room.rs): a "no" to one of its questions about
            // memory ends this pass and not the ones behind it.
            if derived.refuted {
                println!("c structpair status=skipped where=refuted-before");
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                // a time limit or a signal; or memory ran short in a pass
                // before this one (`pass`, the stage's own guard)
                println!("c structpair status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                let own = cap((solver.options.structpairticks as u64).saturating_mul(1000), solver);
                let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                crate::structpair::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                drop(guard);
            }
        }
        if solver.options.structmatch != 0 {
            // the matching pass (src/structmatch.rs): the clauses whose
            // literals all have a "not both" partner as rows, groups of
            // literals that exclude each other as columns, one matching.
            // Like the pairing pass it derives nothing unless it refutes,
            // every line of its proof is then in the stage's stream, it has
            // a limit of its own taken here, and a guard of its own. With
            // structmatchtight 1 or 2 (bead SAT-playground-d96.52; 1 is the
            // default since 2026-12-27, 2 is off) it also hands the search the clauses of tight sets
            // when its matching leaves no row out, each with its lines in
            // the stream; their limit is their own, counted from where the
            // matching ends, and the run's own limit holds for them too.
            if derived.refuted {
                println!("c structmatch status=skipped where=refuted-before");
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                println!("c structmatch status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                let own = cap((solver.options.structmatchticks as u64).saturating_mul(1000), solver);
                let tight = crate::structmatch::Tight {
                    mode: solver.options.structmatchtight,
                    rounds: solver.options.structmatchtightrounds.max(1) as u32,
                    ticks: (solver.options.structmatchtightticks as u64).saturating_mul(1000),
                    cap: cap(u64::MAX, solver),
                    // their column clauses and units (bead d96.134, off by
                    // default), with the limit of the shortened reads
                    lift: solver.options.structmatchlift,
                    lift_ticks: (solver.options.structmatchliftticks as u64).saturating_mul(1000),
                };
                let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                crate::structmatch::run(&formula, &mut derived, own, tight, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                drop(guard);
            }
        }
        if solver.options.structexcl != 0 {
            // the matching with "not both" clauses implied by unit
            // propagation (bead SAT-playground-d96.47; src/structexcl.rs and
            // src/structmatch.rs `excl_work`): the matching pass's rows, each
            // of their literals probed, columns from the file's pairs and the
            // implied ones. Like the matching pass it derives nothing unless
            // it refutes, every line of its proof is then in the stage's
            // stream, its limit is taken here and it has a guard of its own.
            // Behind the matching pass, so that where that pass refutes the
            // run is the run without this step
            if derived.refuted {
                println!("c structexcl status=skipped where=refuted-before");
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                println!("c structexcl status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                let own = cap((solver.options.structexclticks as u64).saturating_mul(1000), solver);
                // its third cover (bead SAT-playground-d96.134.4, off by
                // default): a room of its own on top of the step's, within
                // the run's own limit
                let third = (solver.options.structexclclique != 0).then(|| crate::structmatch::Third {
                    units: (solver.options.structexclcliqueticks as u64).saturating_mul(1000).saturating_mul(crate::structpair::UNITS_PER_TICK),
                    cap: cap(u64::MAX, solver),
                });
                let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                crate::structmatch::excl_run(&formula, &mut derived, own, third, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                drop(guard);
            }
        }
        if solver.options.structcancel != 0 {
            // Cancel bounds from cliques of the input, with a separate
            // work limit and memory guard after the implied exclusions.
            if derived.refuted {
                println!("c structcancel status=skipped where=refuted-before");
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                println!("c structcancel status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                let own = cap((solver.options.structcancelticks as u64).saturating_mul(1000), solver);
                let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                crate::structcancel::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                drop(guard);
            }
        }
        if solver.options.structrelax != 0 {
            // rows of relaxed constraints under a budget (beads
            // SAT-playground-d96.76 and d96.77; src/structrelax.rs): where a
            // budget "at most k of these relaxation literals" stands over
            // rows of which fewer than the rows less k can go without a
            // relaxation, the formula is refuted. Like the pairing and
            // matching passes it derives nothing unless it refutes, every
            // line of its proof is then in the stage's stream, its limit is
            // taken here and it has a guard of its own. Behind those passes,
            // so that where one of them refutes the run is the run without
            // this pass. One more thing it may do, with `structrelaxtight`
            // 1 or 2: where a budget equals its bound it hands the search
            // the clauses that then hold (with 2 some of them over variables
            // of its own, numbered after `derived.last_var` like the point
            // step's), each one a kept line of the stream
            if derived.refuted {
                println!("c structrelax status=skipped where=refuted-before");
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                println!("c structrelax status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                let own = cap((solver.options.structrelaxticks as u64).saturating_mul(1000), solver);
                let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                crate::structrelax::run(&formula, &mut derived, solver.options.structrelaxtight, own, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                drop(guard);
            }
        }
        if solver.options.structnum != 0 && !derived.refuted {
            // the number pass (src/structnum.rs), after every pass that
            // derives clauses: its clauses follow from the input alone and
            // each is a rup step, so whatever the earlier passes added only
            // helps the checker; and a symmetry pass after it would have to
            // map its clauses. With a limit of its own from where the
            // earlier passes stopped. It comes after everything that stops
            // at the stage's base limit (the XOR reading just above): that
            // limit is a tick count to stop at, and a pass that went first
            // would use it up. (It did, in its first place: with the pass
            // on, bp5_CSO and 6s299b685_Iter30 read no XOR constraint at
            // all, against 120,285 and 630,638.)
            let own = cap((solver.options.structnumticks as u64).saturating_mul(1000), solver);
            crate::structnum::run(&formula, &mut derived, own, &mut solver.statistics.ticks, stop_ref);
        }
        let mut planes_model = false;
        // which pass's helper found the model, for the lines of the steps skipped
        let mut model_by = "the cutting-planes pass";
        if (solver.options.card != 0 || solver.options.cuts != 0 || solver.options.structplanes != 0 || solver.options.structparts != 0) && !derived.refuted {
            // the count and alldifferent engine's constraints (src/card.rs), last,
            // within a limit of their own from where the passes stopped: the limits
            // above are tick counts to stop at, so reading first would use them up
            let t0 = solver.statistics.ticks;
            let own = cap((solver.options.cardreadticks as u64).saturating_mul(1000), solver);
            let mut reading = crate::cardread::read(&formula, own, &mut solver.statistics.ticks, stop_ref);
            let t1 = solver.statistics.ticks;
            // (the parts pass alone, bead SAT-playground-dhs.1, uses the
            // counts and not the grids: with no other user the grid reader
            // does not run)
            let parts_alone = solver.options.card == 0 && solver.options.cuts == 0 && solver.options.structplanes == 0;
            let grids = if parts_alone {
                Vec::new()
            } else {
                let own = cap((solver.options.cardreadticks as u64).saturating_mul(1000), solver);
                crate::gridread::read(&formula, own, &mut solver.statistics.ticks, stop_ref)
            };
            let t2 = solver.statistics.ticks;
            read_check(&formula, &reading, &grids, solver.structure.clauses, &all, &sidecars);
            solver.card.s.counts_found = reading.found.len() as u64;
            for c in &reading.found {
                solver.card.s.forms_found[c.form as usize] += 1;
            }
            solver.card.s.grids_found = grids.len() as u64;
            // the cutting-planes pass (src/structplanes.rs): a short search
            // of a helper solver over the same constraints, with a limit of
            // its own taken here; it derives nothing unless it refutes
            if solver.options.structplanes != 0 {
                if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                    println!("c structplanes status={} where=start", if pass.short() { "no-room" } else { "stopped" });
                } else {
                    let own = cap((solver.options.structplanesticks as u64).saturating_mul(1000), solver);
                    let conflicts = solver.options.structplanesconflicts as u64;
                    let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                    let model = crate::structplanes::run(&formula, &mut reading, &grids, &mut derived, conflicts, own, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
                    drop(guard);
                    if let Some(model) = model {
                        // the helper found a model, checked against every
                        // clause of the input: it is answered the way the
                        // free-choice walk's model is (src/freewalk.rs)
                        solver.freewalk.model = Some(model);
                        planes_model = true;
                    }
                }
            }
            // the parts pass (src/structparts.rs, bead SAT-playground-dhs.1):
            // a recovered cardinality constraint over literals whose other
            // clauses fall into separate parts, each part asked alone. Behind
            // the cutting-planes pass, with a limit of its own taken here and
            // a guard of its own; it derives nothing unless it refutes, and a
            // model it builds is answered the way that pass's model is
            if solver.options.structparts != 0 {
                if derived.refuted {
                    println!("c structparts status=skipped where=refuted-before");
                } else if planes_model {
                    println!("c structparts status=skipped where=model-built");
                } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                    println!("c structparts status={} where=start", if pass.short() { "no-room" } else { "stopped" });
                } else {
                    let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
                    // where the count reader's own limit cut its reading
                    // short, the pass reads once more with a limit of its
                    // own; the first reading stays the engines', untouched
                    let mut again: Option<crate::cardread::Reading> = None;
                    let before = solver.statistics.ticks;
                    if !reading.finished && solver.options.structpartsreadticks != 0 {
                        let own = cap((solver.options.structpartsreadticks as u64).saturating_mul(1000), solver);
                        again = Some(crate::cardread::read(&formula, own, &mut solver.statistics.ticks, stop_ref));
                    }
                    let read_again = solver.statistics.ticks - before;
                    // the count reader's own work is the pass's when the pass
                    // is its only user (its line says so, for the same-search
                    // check: `readers`)
                    let readers = if parts_alone { t1 - t0 } else { 0 };
                    let own = cap((solver.options.structpartsticks as u64).saturating_mul(1000), solver);
                    // the split bound (bead SAT-playground-d96.48): its own
                    // allowance, and the solver's own limit as its ceiling
                    let cut = (solver.options.structpartscut != 0).then(|| crate::structparts::CutLimit {
                        allowance: (solver.options.structpartscutticks as u64).saturating_mul(1000),
                        ceiling: cap(u64::MAX, solver),
                    });
                    // an input literal counted in place of an equal literal
                    // of the encoding (bead SAT-playground-d96.94; off by
                    // default): the look's own allowance, and the same ceiling
                    let equiv = (solver.options.structpartsequiv != 0).then(|| crate::structparts::EquivLimit {
                        allowance: (solver.options.structpartsequivticks as u64).saturating_mul(1000),
                        ceiling: cap(u64::MAX, solver),
                    });
                    let model = crate::structparts::run(&formula, again.as_mut().unwrap_or(&mut reading), &mut derived, (readers, read_again), own, &mut solver.statistics.ticks, stop_ref, &|| guard.short(), cut, equiv, &mut lifted);
                    drop(guard);
                    if let Some(model) = model {
                        solver.freewalk.model = Some(model);
                        planes_model = true;
                        model_by = "the parts pass";
                    }
                }
            }
            // the cutting-planes engine holds the same constraints (src/cuts.rs)
            if solver.options.cuts != 0 && !derived.refuted && !planes_model {
                crate::cuts::take(solver, &reading, &grids);
            }
            solver.card.reading = reading;
            solver.card.grids = grids;
            let own = cap((solver.options.cardreadticks as u64).saturating_mul(1000), solver);
            if solver.options.card != 0 && !derived.refuted && !planes_model {
                crate::card::build(solver, &formula, own, stop_ref);
            } else {
                solver.card.reading = Default::default();
                solver.card.grids = Vec::new();
            }
            solver.card.s.count_read_ticks = t1 - t0;
            solver.card.s.grid_read_ticks = t2 - t1;
            solver.card.s.build_ticks = solver.statistics.ticks - t2;
        } else if solver.options.structparts != 0 {
            // the parts pass's line, whenever the option is on: here an
            // earlier pass refuted the formula and the readers did not run
            println!("c structparts status=skipped where=refuted-before");
        }
        if reading_on(solver) {
            if planes_model {
                // (as after the weighing-puzzle pass: a model is there)
                if solver.options.freeread != 0 {
                    println!("c freeread status=skipped ({} found a model)", model_by);
                }
                if solver.options.freewalk != 0 {
                    crate::freewalk::unread(solver, "skipped");
                }
            } else {
                free_choices(solver, &formula, &lits, derived.refuted, stop_ref);
            }
        }
        if solver.options.structenum != 0 && !derived.refuted && !planes_model && solver.freewalk.model.is_none() && !stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
            // the input enumeration (src/structenum.rs): only the reading
            // here, last; the enumeration itself takes its turn in the search
            let mut own = cap((solver.options.structenumreadticks as u64).saturating_mul(1000), solver);
            let mut wide = crate::structenum::WideRead::default();
            if solver.options.structenumwide != 0 {
                // gates over more than six variables (bead
                // SAT-playground-d96.31.8): a look for groups of
                // full-length clauses over one set of 7 to 16 variables,
                // within the reading's limit. When it reads nothing the
                // limit is taken again, so that the reading is the one
                // without the option, with the look's work on the clock;
                // when it reads a group, the look and the reading share
                // the one limit
                wide = crate::structenum::look_wide(solver, &formula, own);
                if wide.is_empty() {
                    own = cap((solver.options.structenumreadticks as u64).saturating_mul(1000), solver);
                }
            }
            crate::structenum::prepare(solver, &formula, &lits, own, wide);
        }
        if solver.options.structdouble != 0 {
            // the double-counting pass (src/structdouble.rs), last: one set
            // of literals split two ways into at-most-one constraints, read
            // from the input as parsed, and the identity "as many parts of
            // one split have a true literal as of the other" handed to the
            // search, or the empty clause where the parts fixed at the root
            // break it. Where it finds nothing it derives nothing.
            if derived.refuted {
                println!("c structdouble status=skipped where=refuted-before");
            } else if planes_model || solver.freewalk.model.is_some() {
                println!("c structdouble status=skipped where=model-built");
            } else if solver.structure.clauses > solver.options.structdoubleclauses as u64 {
                // the pass's own clause limit, here as past structclauses
                println!("c structdouble status=overflow structdoubleclauses={}", solver.options.structdoubleclauses);
            } else if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
                println!("c structdouble status={} where=start", if pass.short() { "no-room" } else { "stopped" });
            } else {
                double(solver, &lits, &mut derived, stop_ref);
            }
        }
        if pass.short() {
            // not in kissat (src/room.rs)
            derived.notes.push("memory ran short: the passes were told to stop".to_string());
            println!("c structure status=short-of-room");
        }
    }
    let work = solver.statistics.ticks.saturating_sub(start);
    solver.structure.work = work;
    // with the parity engine about to run, its proof continues the pass's
    // stream through the search (src/gaussproof.rs): the writer and the
    // derived clauses go to it, and the files are finished at exit
    let mut k = derived.clauses.len();
    let engine = !derived.refuted && ((solver.options.gauss != 0 && solver.gauss.xors.len() >= 2) || solver.card.has_networks());
    if engine && derived.proof.is_some() {
        if let Some((pbp, der)) = &sidecars {
            let w = derived.proof.take().unwrap();
            if w.failed {
                crate::print::message(solver, "structure pass dropped: a proof step could not be written; the parity and card engines stay off".to_string());
                derived.clauses.clear();
                k = 0;
                solver.gauss.xors = Vec::new();
                solver.card.clear_for_lost_proof();
                let _ = std::fs::remove_file(pbp);
                let _ = std::fs::remove_file(der);
            } else {
                match solver.gaussproof.take_over(w, pbp, der, &derived.clauses, derived_max_var(&derived.clauses, solver.structure.max_var), derived.last_var, &solver.gauss.xors) {
                    Ok(()) => println!("c structure proof {} derived {} (continued by the parity engine)", pbp, der),
                    Err(e) => {
                        crate::print::message(solver, format!("structure pass dropped: cannot write {}: {}", der, e));
                        derived.clauses.clear();
                        k = 0;
                        solver.gauss.xors = Vec::new();
                        solver.card.clear_for_lost_proof();
                        let _ = std::fs::remove_file(pbp);
                        let _ = std::fs::remove_file(der);
                    }
                }
            }
        }
    }
    // the proof must be complete before its clauses are used; a failed
    // proof drops the derived clauses and the solver sees the input alone
    if let Some((pbp, der)) = &sidecars {
        let (pbp, der) = (pbp.clone(), der.clone());
        match derived.proof.take() {
            Some(w) if k > 0 => {
                let finished = if w.failed { Err("a proof step could not be written".to_string()) } else { w.finish().map_err(|e| e.to_string()) };
                let written = finished.and_then(|_| write_derived(&der, &derived.clauses, derived_max_var(&derived.clauses, solver.structure.max_var)).map_err(|e| e.to_string()));
                match written {
                    Ok(()) => println!("c structure proof {} derived {}", pbp, der),
                    Err(e) => {
                        crate::print::message(solver, format!("structure pass dropped: {}", e));
                        derived.clauses.clear();
                        derived.refuted = false;
                        // (and the split bound's DRAT lines: they name
                        // variables of the F' that is dropped)
                        lifted.clear();
                        k = 0;
                        // (and what the engines were given, as above: a pass that
                        // refuted after the XOR reading left its constraints here,
                        // and the parity engine has no stream now)
                        solver.gauss.xors = Vec::new();
                        solver.card.clear_for_lost_proof();
                        let _ = std::fs::remove_file(&pbp);
                        let _ = std::fs::remove_file(&der);
                    }
                }
            }
            Some(w) => {
                drop(w);
                let _ = std::fs::remove_file(&pbp);
                let _ = std::fs::remove_file(&der);
            }
            None => {}
        }
    }
    // not in kissat: the split bound's lines (src/structparts.rs,
    // `write_lifted`; bead SAT-playground-d96.48). The DRAT proof gets them
    // as soon as this stage's files are complete (and the helpers' proofs
    // they come from are freed before the formula goes to the solver); the
    // solver gets their units after the formula: each follows from F' and
    // the lines before it, and with the clause of the sum in F' they leave
    // the empty clause to the first propagation. Nothing with structpartscut
    // off.
    let mut units: Vec<i32> = Vec::new();
    if !lifted.is_empty() {
        if solver.proof.is_some() && k > 0 {
            units = crate::structparts::write_lifted(solver, std::mem::take(&mut lifted));
        } else {
            lifted.clear();
        }
    }
    // not in kissat: the tensor rank pass's refutation (src/structtensor.rs).
    // No pass ran behind it, so the stage has derived nothing and its files
    // are gone: the helper's lines are lines of the solver's own DRAT proof,
    // checked against the formula alone, and the empty clause goes to the
    // solver before the formula, whose clauses it then skips.
    if let Some(refutation) = tensored {
        debug_assert!(k == 0 && units.is_empty());
        refute(solver, refutation, &lits);
    }
    // the derived clauses first, then the formula in file order
    for c in &derived.clauses {
        for &l in c {
            crate::internal::add(solver, l);
        }
        crate::internal::add(solver, 0);
    }
    for &l in &lits {
        crate::internal::add(solver, l);
    }
    for u in units {
        crate::internal::add(solver, u);
        crate::internal::add(solver, 0);
    }
    crate::control::keep(solver, &derived.clauses, &lits); // not in kissat; nothing with ctlsplit off
    keep_input(solver, lits);
    for note in &derived.notes {
        crate::print::message(solver, format!("structure pass: {}", note));
    }
    // the parity engine, once its variables are in the solver and before
    // preprocessing can touch them
    crate::gauss::init(solver);
    if k > 0 {
        let units = derived.clauses.iter().filter(|c| c.len() == 1).count();
        crate::print::message(
            solver,
            format!(
                "structure pass: {} derived clause{} ({} unit{}), {}, work {}K",
                k,
                if k == 1 { "" } else { "s" },
                units,
                if units == 1 { "" } else { "s" },
                if derived.refuted { "refuted" } else { "equisatisfiable extension" },
                work / 1000
            ),
        );
    }
    Ok(())
}
/// Not in kissat (src/room.rs): whether the passes of this stage have room
/// for their tables.  They hold copies of the formula in forms of their
/// own, beside the buffer it was read into: flat copies (4 bytes a literal
/// and clause end, up to four at once in the free-choice reading), lists of
/// the clauses of each literal, tables with an entry for every variable
/// (the symmetry pass 130 bytes, the parity pass 90, the reading 80), and
/// hash tables with an entry for every clause or every short clause (the
/// parity pass up to 180 bytes, the symmetry pass 110).  Asked once, for
/// the largest of them: 16 bytes a literal and clause end, 160 a variable,
/// 192 a clause.  A formula of 10 million clauses, 30 million literals and
/// 3 million variables comes to 2.9 GiB.
///
/// Some tables grow with what a pass finds, within its work budget and not
/// with the formula (the grid reader's cache of pairs, up to 400 MB; the
/// count reader's index, up to 300 MB).  For those the stage wants a
/// quarter of the limit free on top, 1 GiB at the most: room in which the
/// allocator's own look can tell a pass to stop before the reserve is gone
/// (`room::pass`).
///
/// Without all that room the stage is off for the run and the formula goes
/// to the solver as it was read.
fn room_for_the_passes(solver: &Solver, literals: usize) -> bool {
    let mut bytes = 16 * literals as u64
        + 160 * solver.structure.max_var.max(0) as u64
        + 192 * solver.structure.clauses;
    if let Some(limit) = crate::room::limit() {
        bytes += (limit / 4).min(1 << 30);
    }
    crate::room::ask(bytes).is_ok()
}

/// Not in kissat (src/room.rs): the same question for a formula of more
/// clauses than the passes take, where only the free-choice reading runs
/// (and the walk built from it).  The reading holds up to four flat copies
/// of the formula at once (4 bytes a literal and clause end each), 80 bytes
/// a variable in tables and lists, and 24 a clause; and the same quarter of
/// the limit on top for what grows with its findings.
fn room_for_the_reading(solver: &Solver, literals: usize) -> bool {
    let mut bytes = 16 * literals as u64
        + 80 * solver.structure.max_var.max(0) as u64
        + 24 * solver.structure.clauses;
    if let Some(limit) = crate::room::limit() {
        bytes += (limit / 4).min(1 << 30);
    }
    crate::room::ask(bytes).is_ok()
}

/// The weighing-puzzle pass (src/structweigh.rs) on the input as parsed,
/// within a work limit of its own from where the stage stands. True when it
/// built a model, checked against every clause of `lits`.
fn weigh(solver: &mut Solver, lits: &[i32]) -> bool {
    if solver.options.structweigh == 0 {
        return false;
    }
    if solver.structure.clauses > solver.options.structweighclauses as u64 {
        println!("c structweigh status=overflow structweighclauses={}", solver.options.structweighclauses);
        return false;
    }
    let budget = cap((solver.options.structweighticks as u64).saturating_mul(1000), solver);
    let stop: *const std::sync::atomic::AtomicBool = &solver.termination.flagged;
    // SAFETY: the flag outlives the pass and is only read through it
    let stop_ref: &std::sync::atomic::AtomicBool = unsafe { &*stop };
    crate::structweigh::run(solver, lits, budget, stop_ref)
}

/// The tensor rank pass (src/structtensor.rs) on the input as parsed, within
/// a work limit of its own from where the stage stands and in a guard of
/// its own (src/room.rs): a "no" to one of its questions about memory ends
/// this pass and nothing else. `Some` when it refuted the formula: the
/// caller then writes the proof's lines and hands the solver the empty
/// clause (`refute`). `weighed`: the weighing-puzzle pass built a model, so
/// there is nothing to refute.
fn tensor(solver: &mut Solver, lits: &[i32], weighed: bool) -> Option<crate::structtensor::Refutation> {
    if solver.options.structtensor == 0 {
        return None;
    }
    if weighed {
        println!("c structtensor status=skipped where=model-built");
        return None;
    }
    if solver.structure.clauses > solver.options.structtensorclauses as u64 {
        println!("c structtensor status=overflow structtensorclauses={}", solver.options.structtensorclauses);
        return None;
    }
    let budget = cap((solver.options.structtensorticks as u64).saturating_mul(1000), solver);
    let stop: *const std::sync::atomic::AtomicBool = &solver.termination.flagged;
    // SAFETY: the flag outlives the pass and is only read through it
    let stop_ref: &std::sync::atomic::AtomicBool = unsafe { &*stop };
    let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
    let refutation = crate::structtensor::run(solver, lits, budget, stop_ref, &|| guard.short());
    drop(guard);
    refutation
}

/// The tensor rank pass has refuted the formula: its lines go into the
/// solver's DRAT proof and the solver gets the empty clause. Not when the
/// run was told to stop before the first line: then nothing is written,
/// the formula goes to the solver as it is, and the run ends with no answer
/// at the search's first look at the flag.
fn refute(solver: &mut Solver, refutation: crate::structtensor::Refutation, lits: &[i32]) {
    if crate::structtensor::write(solver, refutation, lits) {
        crate::internal::add(solver, 0);
    } else {
        println!("c structtensor status=stopped at=proof");
    }
}

/// The free-choice reading and walk are not run: a pass refuted the formula
/// (the lines `free_choices` prints for that).
fn skip_refuted(solver: &mut Solver) {
    if solver.options.freeread != 0 {
        println!("c freeread status=skipped (a pass refuted the formula)");
    }
    if solver.options.freewalk != 0 {
        crate::freewalk::unread(solver, "skipped");
    }
}

/// The free-choice reading and walk are not run: the weighing-puzzle pass
/// built a model.
fn skip_reading(solver: &mut Solver) {
    if solver.options.freeread != 0 {
        println!("c freeread status=skipped (the weighing-puzzle pass built a model)");
    }
    if solver.options.freewalk != 0 {
        crate::freewalk::unread(solver, "skipped");
    }
}

/// Not in kissat: the double-counting pass (src/structdouble.rs; bead
/// SAT-playground-d96.123.1), with a limit of its own taken here and a guard
/// of its own (src/room.rs): a "no" to one of its questions about memory
/// ends this pass alone. It reads the input as parsed (`lits`); what it
/// derives is in `derived`, every line of its proof in the stage's stream.
fn double(solver: &mut Solver, lits: &[i32], derived: &mut Derived, stop_ref: &std::sync::atomic::AtomicBool) {
    let own = cap((solver.options.structdoubleticks as u64).saturating_mul(1000), solver);
    let guard = crate::room::pass(crate::room::Step::Structure, &solver.termination.flagged, &solver.termination.stopped);
    let vars = solver.structure.max_var;
    let miss = solver.options.structdoublemiss as u64;
    let res = crate::structdouble::run(lits, vars, derived, own, miss, &mut solver.statistics.ticks, stop_ref, &|| guard.short());
    drop(guard);
    println!("{}", res.line());
}

/// The double-counting pass on a formula past `structclauses`, where it is
/// the only pass of the stage: with the stage's proof files of its own (the
/// sidecars were retired at the start of this path), finished here. Returns
/// the clauses for the solver, to go in before the formula; none when the
/// pass derived nothing or its proof could not be completed.
fn large_double(solver: &mut Solver, lits: &[i32], proof_path: Option<&str>, sidecars: &Option<(String, String)>) -> Vec<Vec<i32>> {
    if proof_path == Some("-") {
        println!("c structdouble status=off where=no-proof-file");
        return Vec::new();
    }
    if solver.freewalk.model.is_some() {
        println!("c structdouble status=skipped where=model-built");
        return Vec::new();
    }
    let mut proof: Option<Writer> = None;
    if let Some((pbp, _)) = sidecars {
        match Writer::create(pbp, solver.structure.clauses) {
            Ok(w) => proof = Some(w),
            Err(e) => {
                crate::print::message(solver, format!("double-counting pass off: cannot write {}: {}", pbp, e));
                println!("c structdouble status=off where=no-proof-file");
                return Vec::new();
            }
        }
    }
    let mut derived = Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: solver.structure.max_var };
    let stop: *const std::sync::atomic::AtomicBool = &solver.termination.flagged;
    // SAFETY: the flag outlives the pass and is only read through it
    let stop_ref: &std::sync::atomic::AtomicBool = unsafe { &*stop };
    if stop_ref.load(std::sync::atomic::Ordering::Relaxed) {
        println!("c structdouble status=stopped where=start");
    } else {
        double(solver, lits, &mut derived, stop_ref);
    }
    // the proof must be complete before its clauses are used; a failed
    // proof drops the derived clauses and the solver sees the input alone
    if let Some((pbp, der)) = sidecars {
        match derived.proof.take() {
            Some(w) if !derived.clauses.is_empty() => {
                let finished = if w.failed { Err("a proof step could not be written".to_string()) } else { w.finish().map_err(|e| e.to_string()) };
                let written = finished.and_then(|_| write_derived(der, &derived.clauses, derived_max_var(&derived.clauses, solver.structure.max_var)).map_err(|e| e.to_string()));
                match written {
                    Ok(()) => println!("c structure proof {} derived {}", pbp, der),
                    Err(e) => {
                        crate::print::message(solver, format!("double-counting pass dropped: {}", e));
                        derived.clauses.clear();
                        let _ = std::fs::remove_file(pbp);
                        let _ = std::fs::remove_file(der);
                    }
                }
            }
            Some(w) => {
                drop(w);
                let _ = std::fs::remove_file(pbp);
                let _ = std::fs::remove_file(der);
            }
            None => {}
        }
    }
    derived.clauses
}

/// A pass's budget: the tick count it may reach, `allowance` past the work
/// done so far, within the tick limit.
fn cap(allowance: u64, solver: &Solver) -> u64 {
    let mut a = allowance;
    if solver.limited.ticks {
        let w = solver.statistics.work_clock();
        a = a.min(solver.limits.ticks.saturating_sub(w));
    }
    solver.statistics.ticks.saturating_add(a)
}

/// The free-choice reading (src/freeread.rs) and walk (src/freewalk.rs),
/// last, within a limit of their own from where the passes stopped; they
/// derive nothing. With the walk's first placement it walks here, before the
/// formula goes to the solver; `lits` is the input as parsed, which every
/// model must satisfy.
fn free_choices(solver: &mut Solver, formula: &Formula, lits: &[i32], refuted: bool, stop_ref: &std::sync::atomic::AtomicBool) {
    if refuted {
        if solver.options.freeread != 0 {
            println!("c freeread status=skipped (a pass refuted the formula)");
        }
        if solver.options.freewalk != 0 {
            crate::freewalk::unread(solver, "skipped");
        }
        return;
    }
    // not in kissat (src/freewalkrel.rs, bead SAT-playground-d96.102): the
    // walk over equivalence relations, where the free-choice walk runs
    // first. With a model built and checked the reading and the walk are
    // not run; in every other case they run as without the option
    if solver.options.freewalkrel != 0 && solver.options.freewalk == 1 && crate::freewalkrel::run(solver, formula, lits, stop_ref) {
        if solver.options.freeread != 0 {
            println!("c freeread status=skipped (the walk over relations built a model)");
        }
        crate::freewalk::unread(solver, "skipped");
        return;
    }
    let own = cap((solver.options.freereadticks as u64).saturating_mul(1000), solver);
    let before = solver.statistics.ticks;
    let started = std::time::Instant::now();
    let outcome = crate::freeread::read(formula, own, &mut solver.statistics.ticks, stop_ref);
    let work = solver.statistics.ticks - before;
    let ms = started.elapsed().as_millis();
    if solver.options.freeread != 0 {
        match &outcome {
            Ok(r) => {
                let mut line = format!("c freeread status=read work={} ms={} {}", work, ms, r.summary().line());
                if solver.options.freeread >= 2 {
                    let t = std::time::Instant::now();
                    let (bad, false_mean) = r.simulate(1);
                    line.push_str(&format!(" sim_bad={} sim_false={:.2} sim_ms={}", bad, false_mean, t.elapsed().as_millis()));
                }
                println!("{}", line);
            }
            Err(crate::freeread::NotRead::Refuted) => println!("c freeread status=refuted work={} ms={}", work, ms),
            Err(crate::freeread::NotRead::Budget) => println!("c freeread status=budget work={} ms={}", work, ms),
        }
    }
    // not in kissat: with `roleread` the reading's roles go to src/roles.rs
    let roles = crate::roles::wants_reading(solver);
    let walk = solver.options.freewalk != 0;
    if !walk && !roles {
        return;
    }
    match outcome {
        Ok(mut r) => {
            if walk {
                // built within what is left of the reading's limit
                crate::freewalk::build(solver, &r, own, stop_ref);
            }
            if roles {
                // the reading's own table is handed over: no copy, no work
                crate::roles::take_reading(solver, std::mem::take(&mut r.role));
            }
            drop(r);
            if solver.options.freewalk == 1 && solver.freewalk.walk.is_some() {
                // (a walk that read a table may have a budget of its own,
                // freewalkswapticks; src/freewalk.rs `first_ticks`)
                let budget = cap((crate::freewalk::first_ticks(solver) as u64).saturating_mul(1000), solver);
                crate::freewalk::first(solver, budget, lits);
            }
        }
        Err(crate::freeread::NotRead::Refuted) => {
            if walk {
                crate::freewalk::unread(solver, "refuted");
            }
        }
        Err(crate::freeread::NotRead::Budget) => {
            if walk {
                crate::freewalk::unread(solver, "budget");
            }
        }
    }
}

/// With a walk built, the input as parsed stays for the model check.
fn keep_input(solver: &mut Solver, lits: Vec<i32>) {
    if solver.freewalk.walk.is_some() {
        solver.freewalk.original = lits;
    }
}

/// The readers' test hook: with SAT_CARD_READ_CHECK=<file>, one line per thing
/// read on stdout and every proof written to the file, for VeriPB to check.
fn read_check(f: &Formula, reading: &crate::cardread::Reading, grids: &[crate::gridread::Grid], clauses: u64, all: &[(&str, &str)], sidecars: &Option<(String, String)>) {
    let Some(path) = std::env::var_os("SAT_CARD_READ_CHECK") else { return };
    for c in &reading.found {
        println!("c cardread {:?} n={} need={} lits={:?}", c.form, c.lits.len(), c.need, c.lits);
    }
    for g in grids {
        println!("c gridread rows={} cols={} rowlits={:?} collits={:?}", g.rows.len(), g.cols.len(), g.rows.iter().map(|r| &r.lits).collect::<Vec<_>>(), g.cols.iter().map(|c| &c.lits).collect::<Vec<_>>());
    }
    // never a file this run reads or writes: creating the file would empty it
    let path_text = path.to_string_lossy().to_string();
    let mut owned: Vec<(&str, &str)> = all.to_vec();
    if let Some((pbp, der)) = sidecars {
        owned.push(("structure proof", pbp.as_str()));
        owned.push(("derived clauses", der.as_str()));
    }
    if let Some(why) = artifact_clash(&path_text, &owned) {
        println!("c cardread cannot write the check file: {}", why);
        return;
    }
    let Ok(mut w) = Writer::create(&path_text, clauses) else {
        println!("c cardread cannot write the check file");
        return;
    };
    let mut next_var = f.vars;
    let mut work = 0u64;
    let mut unproved = 0u64;
    // proving remembers each proof's ids, and these belong to this file alone:
    // the hook proves a copy, so the search writes its own proofs into its stream
    let mut copy = reading.clone();
    for i in 0..copy.found.len() {
        if copy.prove(i, &mut w, &mut next_var, u64::MAX, &mut work).is_none() {
            unproved += 1;
        }
    }
    for g in grids {
        for r in &g.rows {
            if r.clause.is_none() && crate::gridread::prove_row(r, &mut w, u64::MAX, &mut work).is_none() {
                unproved += 1;
            }
        }
        for c in &g.cols {
            if crate::gridread::prove_col(c, &mut w, u64::MAX, &mut work).is_none() {
                unproved += 1;
            }
        }
    }
    let _ = w.finish_no_conclusion();
    println!("c cardread unproved={}", unproved);
}

/// The largest variable of the input and the derived clauses: the point
/// step's helper variables are variables of F', so the derived file's
/// header counts them (bead SAT-playground-1v2.3.4).
fn derived_max_var(clauses: &[Vec<i32>], max_var: i32) -> i32 {
    clauses.iter().flatten().map(|l| l.abs()).fold(max_var, i32::max)
}

fn write_derived(path: &str, clauses: &[Vec<i32>], max_var: i32) -> std::io::Result<()> {
    use std::io::Write;
    let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
    writeln!(out, "p cnf {} {}", max_var, clauses.len())?;
    for c in clauses {
        for &l in c {
            write!(out, "{} ", l)?;
        }
        writeln!(out, "0")?;
    }
    out.flush()
}
