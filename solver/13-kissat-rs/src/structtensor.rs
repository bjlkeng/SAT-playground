//! Not in kissat. The tensor rank pass (bead SAT-playground-d96.53; solver
//! README, "The tensor rank pass"; `tools/tensor_read.py` is its mirror and
//! writes the toys of `tests/structtensor.rs`). Option `structtensor`, off
//! by default.
//!
//! The formulas (the `Nb<n>T<t>` files of the SAT Competition tracks) ask
//! whether a constant tensor T over GF(2), a table of bits T(i, j, k), is a
//! sum of t rank-one tensors:
//!
//!   T(i, j, k) = a(i,1) b(j,1) c(k,1) xor ... xor a(i,t) b(j,t) c(k,t)
//!
//! for every triple (i, j, k), with a variable for every a(i,l), b(j,l) and
//! c(k,l): the factor variables, in three classes, for t terms. A product
//! is a variable p with p <-> (x and y and z), written as the clauses
//! (-p x), (-p y), (-p z) and (p -x -y -z). The XOR of a triple's t
//! products is written as a chain of XOR gates over three variables, four
//! clauses each, through t - 3 chain variables; the last gate carries the
//! constant T(i, j, k).
//!
//! The argument. Write the tensor as a matrix M with a row for every pair
//! (i, j) and a column for every k (a flattening; there are three, one for
//! each class as the columns). In a model, M is the sum of t matrices of
//! rank one (term l gives the column vector of the products a(i,l) b(j,l)
//! times the row vector c(.,l)), so the rank of M over GF(2) is at most t,
//! and so is the rank of every part of M: some of its rows and some of its
//! columns. M is made of constants, so its rank is found by Gaussian
//! elimination with no search. When it is above t there are t + 1 linearly
//! independent columns, and the equations of those columns and of the rows
//! that are not zero on them have no model.
//!
//! What the pass does, on the input as parsed and before the solver has it:
//!   1. The first test: the clause count is a multiple of eight (a triple
//!      has 4 t clauses for its products and 4 (t - 2) for its gates) and
//!      each of the first eight clauses has two, three or four literals. A
//!      few comparisons, not charged; nearly every formula ends here.
//!   2. The lengths: one walk over the clauses. Every clause has two, three
//!      or four literals, and the three counts fit the form.
//!   3. The reading, by meaning and never by variable number or by a
//!      clause's place in the file: the products from the four-literal
//!      clauses and their three two-literal clauses; the gates from the
//!      three-literal clauses (four clauses over one set of three
//!      variables, all with an even or all with an odd number of
//!      negations); the equations as gates joined through chain variables
//!      (each in exactly two gates), every product in exactly one gate;
//!      the terms as the groups of factor variables that share no product;
//!      the three classes by colouring the first term; every other term's
//!      variables matched to the first term's; the tensor, one bit for
//!      every triple. Anything that does not fit and the pass declines.
//!   4. The rank test: for each flattening, the lightest linearly
//!      independent columns (those with the fewest ones) by elimination
//!      over GF(2), at most t + 1 of them. No flattening with t + 1: the
//!      bound says nothing and the pass ends.
//!   5. The core: the equations of those columns and of every row that is
//!      not zero on one of them (the flattening that needs the fewest
//!      rows). Its clauses are taken from the buffer by one walk: a clause
//!      whose variables are all variables of the chosen equations. So what
//!      the helper is given is a set of clauses of the formula, whatever
//!      the reading made of them.
//!   6. A helper solver with no inprocessing is asked for the core, under
//!      what is left of the pass's work limit. No refutation within it:
//!      nothing is derived.
//!   7. Refuted: the stage writes the helper's lines into the solver's DRAT
//!      proof (`write`) and hands the solver the empty clause.
//!
//! What a refutation rests on. Not on the reading and not on the rank test:
//! they only choose which clauses the helper sees. The core is a subset of
//! the formula's clauses, so a refutation of the core refutes the formula,
//! and with a proof file every line of the helper is a line the checker
//! tests against the formula.
//!
//! The proof. The helper's learned clauses follow from the core by unit
//! propagation (it has no inprocessing), and the core's clauses are clauses
//! of the formula, so the helper's lines are DRAT lines of the solver's own
//! proof once its variables are given their numbers in the formula. They do
//! not go into the stage's VeriPB file: that checker tests about 1,100 such
//! lines a second, and a refutation here has 600,000. One thing is added
//! for the DRAT checker. A core variable is in thousands of clauses outside
//! the core (a factor variable of the 44 x 44 x 87 formula is in 3,828
//! products, at most 28 of them in the core), so its unit propagation would
//! walk those for every line. The lines therefore begin with a deletion of every
//! clause outside the core that holds a core variable; deleting a clause is
//! always allowed in DRAT. Because those lines delete clauses of the
//! formula, a proof that stopped in the middle of them would be no proof of
//! anything a search finds afterwards: `write` looks at the stop flag once,
//! before its first line, and then writes all of them.
//!
//! What the pass may do to the run: refute, and nothing else. In every
//! other case it derives nothing and writes nothing, and the search is the
//! one without it, with `ticks` and `work` higher by the pass's own work.
//!
//! Work. The reading counts in units on the pairing pass's `Clock` (a
//! clause walked over, a table entry read or written at a place the walk
//! does not give, 64 bytes of a table made; eight units a tick). Each step
//! is paid in one piece before it is done, and a charge the limit does not
//! cover is refused whole. The helper's own work clock is the pass's while
//! it runs, and it is given seven eighths of what is left after the proof's
//! fixed part is set aside. The proof is charged before the pass says
//! "refuted", with a proof file or without one: a unit for every literal
//! and two for every line, and two for every literal of the buffer for the
//! walk that writes the deletions.
//!
//! Memory (src/room.rs). Every table is asked for before it is made, by an
//! allocation that may fail; a "no" ends the pass as `no-room`. The helper
//! is made only with room for it (`room::helper`), and its proof is kept in
//! memory until the stage writes it.

use crate::internal::Solver;
use crate::structpair::{table, table_of, Clock, End, Table, Why, UNITS_PER_TICK};
use std::sync::atomic::{AtomicBool, Ordering};

const NONE: u32 = u32::MAX;
/// In a list of candidates: struck out.
const STRUCK: u32 = u32::MAX - 1;

// a variable's part in the form
const UNSEEN: u8 = 0;
const FACTOR_POS: u8 = 1;
const FACTOR_NEG: u8 = 2;
const PRODUCT: u8 = 3;
const CHAIN: u8 = 4;

/// A gate's four clauses by their negations: bit p is set when the clause
/// with the negations p (bit 0 for the smallest variable) is there. All
/// four have an even number of negations, or all four an odd number.
const EVEN: u8 = 0b0110_1001;
const ODD: u8 = 0b1001_0110;

/// No colour yet.
const BLANK: u8 = 3;

/// The helper: no inprocessing and no variable addition, so that every line
/// of its captured proof is a clause that unit propagation gives; no other
/// pass and no engine (the parts pass's list, src/structparts.rs).
const HELPER: &[(&str, i32)] = &[
    ("quiet", 1),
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
    ("structweigh", 0),
    ("structdouble", 0),
    ("structmatchtight", 0),
    ("structmatchlift", 0),
    ("structcancel", 0),
    ("structexclclique", 0),
    ("structtensor", 0),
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
    ("ctlsplit", 0),
];

#[inline]
fn code(l: i32) -> u32 {
    2 * l.unsigned_abs() + (l < 0) as u32
}

#[inline]
fn var(c: u32) -> usize {
    (c >> 1) as usize
}

/// What ended the reading before its result: the formula is not of the
/// form (where the reading stopped), or the clock ended the pass (why and
/// in which step is in the clock).
#[derive(Debug)]
enum Out {
    Not(&'static str),
    End,
}

impl From<End> for Out {
    fn from(_: End) -> Out {
        Out::End
    }
}

/// The clauses of the buffer, one after the other. Only after the lengths
/// were checked: every clause ends.
struct Clauses<'a> {
    lits: &'a [i32],
    at: usize,
}

impl<'a> Iterator for Clauses<'a> {
    type Item = &'a [i32];
    #[inline]
    fn next(&mut self) -> Option<&'a [i32]> {
        if self.at >= self.lits.len() {
            return None;
        }
        let start = self.at;
        let mut end = start;
        while self.lits[end] != 0 {
            end += 1;
        }
        self.at = end + 1;
        Some(&self.lits[start..end])
    }
}

fn clauses(lits: &[i32]) -> Clauses<'_> {
    Clauses { lits, at: 0 }
}

/// The first test: a few comparisons, not charged. The clause count is a
/// multiple of eight and at least sixteen, and each of the first eight
/// clauses has two, three or four literals.
fn first_test(lits: &[i32], clauses: u64) -> bool {
    if clauses < 16 || clauses % 8 != 0 {
        return false;
    }
    let mut at = 0usize;
    for _ in 0..8 {
        let Some(len) = lits[at.min(lits.len())..].iter().take(5).position(|&l| l == 0) else {
            return false;
        };
        if !(2..=4).contains(&len) {
            return false;
        }
        at += len + 1;
    }
    true
}

/// What the pass read.
struct Reading {
    /// Terms: products in every equation.
    t: usize,
    /// The three classes' numbers of indices.
    dims: [usize; 3],
    /// Equations: one for every triple.
    e: usize,
    /// The products of equation q, by term: `eprod[q * t + l]`.
    eprod: Table<u32>,
    /// A product's output literal and its three input literals, as codes.
    pout: Table<u32>,
    pin: Table<[u32; 3]>,
    /// A gate's three variables, and its equation.
    gvars: Table<[u32; 3]>,
    geq: Table<u32>,
    /// The tensor: bit `(i * d1 + j) * d2 + k`.
    tensor: Table<u64>,
    /// The equation of a triple, by the same number.
    eq_at: Table<u32>,
}

#[inline]
fn find(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[x as usize] != x {
        let up = parent[parent[x as usize] as usize];
        parent[x as usize] = up;
        x = up;
    }
    x
}

/// The reading (steps 2 and 3 of the module's head).
fn read(lits: &[i32], max_var: usize, m: u64, clock: &mut Clock) -> Result<Reading, Out> {
    // --- the lengths: every clause has two, three or four literals
    clock.step("lengths");
    let (mut c2, mut c3, mut c4) = (0usize, 0usize, 0usize);
    let mut at = 0usize;
    let mut walked = 0u64;
    while at < lits.len() {
        if walked % 256 == 0 {
            // a unit a clause, 256 of them ahead: a formula of another kind
            // has cost the pass at most that when it ends here
            clock.pay(256.min(m.saturating_sub(walked)).max(1))?;
        }
        walked += 1;
        let Some(len) = lits[at..].iter().take(5).position(|&l| l == 0) else {
            return Err(Out::Not("lengths"));
        };
        match len {
            2 => c2 += 1,
            3 => c3 += 1,
            4 => c4 += 1,
            _ => return Err(Out::Not("lengths")),
        }
        at += len + 1;
    }
    // P products and G gates: an equation has t products and t - 2 gates
    let (p, g) = (c4, c3 / 4);
    if c4 == 0 || c3 == 0 || c3 % 4 != 0 || c2 != 3 * c4 || p <= g || (p - g) % 2 != 0 {
        return Err(Out::Not("counts"));
    }
    let e = (p - g) / 2;
    if p % e != 0 || p / e < 3 {
        return Err(Out::Not("counts"));
    }
    let t = p / e;
    if max_var >= (u32::MAX / 2 - 1) as usize || p >= (u32::MAX / 4) as usize {
        return Err(clock.end(Why::Size).into());
    }
    let m = c2 + c3 + c4;
    let nl = 2 * (max_var + 1);

    // --- the products
    clock.step("products");
    // by literal: in how many two-literal clauses it is; then, for a
    // literal in exactly three, where its three partners are kept
    let mut slot: Table<u32> = table_of(clock, nl, 0)?;
    clock.pay(m as u64 + 2 * c2 as u64 + nl as u64)?;
    for c in clauses(lits) {
        if c.len() == 2 {
            slot[code(c[0]) as usize] += 1;
            slot[code(c[1]) as usize] += 1;
        }
    }
    let mut threes = 0usize;
    for s in slot.iter_mut() {
        if *s == 3 {
            *s = threes as u32;
            threes += 1;
        } else {
            *s = NONE;
        }
    }
    let mut partner: Table<u32> = table_of(clock, 3 * threes, NONE)?;
    clock.pay(m as u64 + 4 * c2 as u64)?;
    for c in clauses(lits) {
        if c.len() == 2 {
            for (a, b) in [(code(c[0]), code(c[1])), (code(c[1]), code(c[0]))] {
                let s = slot[a as usize];
                if s != NONE {
                    let list = &mut partner[3 * s as usize..3 * s as usize + 3];
                    // (a literal in exactly three such clauses: a place is free)
                    let free = list.iter().position(|&x| x == NONE).unwrap_or(0);
                    list[free] = b;
                }
            }
        }
    }
    let mut role: Table<u8> = table_of(clock, max_var + 1, UNSEEN)?;
    // by variable: a product's number
    let mut pidx: Table<u32> = table_of(clock, max_var + 1, NONE)?;
    let mut pout: Table<u32> = table(clock, p)?;
    let mut pin: Table<[u32; 3]> = table(clock, p)?;
    let mut factors = 0usize;
    clock.pay(m as u64 + 40 * c4 as u64)?;
    for c in clauses(lits) {
        if c.len() != 4 {
            continue;
        }
        let q = [code(c[0]), code(c[1]), code(c[2]), code(c[3])];
        let vs = [var(q[0]), var(q[1]), var(q[2]), var(q[3])];
        if vs[0] == vs[1] || vs[0] == vs[2] || vs[0] == vs[3] || vs[1] == vs[2] || vs[1] == vs[3] || vs[2] == vs[3] {
            return Err(Out::Not("product"));
        }
        // the output: the literal o whose negation is in exactly three
        // two-literal clauses, with the negations of the other three
        let mut found: Option<(u32, [u32; 3])> = None;
        for k in 0..4 {
            let s = slot[(q[k] ^ 1) as usize];
            if s == NONE {
                continue;
            }
            let mut want = [0u32; 3];
            let mut n = 0;
            for (j, &x) in q.iter().enumerate() {
                if j != k {
                    want[n] = x ^ 1;
                    n += 1;
                }
            }
            want.sort_unstable();
            let mut have = [partner[3 * s as usize], partner[3 * s as usize + 1], partner[3 * s as usize + 2]];
            have.sort_unstable();
            if have == want {
                if found.is_some() {
                    return Err(Out::Not("product-two-outputs"));
                }
                found = Some((q[k], want));
            }
        }
        let Some((out, ins)) = found else {
            return Err(Out::Not("product"));
        };
        match role[var(out)] {
            UNSEEN => role[var(out)] = PRODUCT,
            PRODUCT => return Err(Out::Not("product-twice")),
            _ => return Err(Out::Not("product-of-product")),
        }
        for &x in &ins {
            let sign = if x & 1 == 0 { FACTOR_POS } else { FACTOR_NEG };
            match role[var(x)] {
                UNSEEN => {
                    role[var(x)] = sign;
                    factors += 1;
                }
                PRODUCT => return Err(Out::Not("product-of-product")),
                s if s == sign => {}
                _ => return Err(Out::Not("factor-both-signs")),
            }
        }
        pidx[var(out)] = pout.len() as u32;
        pout.push(out);
        pin.push(ins);
    }
    drop(partner);
    drop(slot);
    // (every two-literal clause is a product's: there are three for each of
    // the P products, each with its own output, and 3 P in all)

    // --- the gates
    clock.step("gates");
    let mut gate_of: Table<u32> = table_of(clock, p, NONE)?;
    let mut gvars: Table<[u32; 3]> = table(clock, g)?;
    let mut gmask: Table<u8> = table(clock, g)?;
    clock.pay(m as u64 + 16 * c3 as u64)?;
    for c in clauses(lits) {
        if c.len() != 3 {
            continue;
        }
        let mut ls = [c[0], c[1], c[2]];
        ls.sort_unstable_by_key(|l| l.unsigned_abs());
        let vs = [ls[0].unsigned_abs(), ls[1].unsigned_abs(), ls[2].unsigned_abs()];
        if vs[0] == vs[1] || vs[1] == vs[2] {
            return Err(Out::Not("gate"));
        }
        let pattern = (ls[0] < 0) as u8 | ((ls[1] < 0) as u8) << 1 | ((ls[2] < 0) as u8) << 2;
        // the gate is known by its products: every gate has one, and a
        // product is in one gate
        let mut gate = NONE;
        let (mut any, mut fresh) = (false, false);
        for &v in &vs {
            match role[v as usize] {
                PRODUCT => {
                    any = true;
                    let known = gate_of[pidx[v as usize] as usize];
                    if known == NONE {
                        fresh = true;
                    } else if gate == NONE {
                        gate = known;
                    } else if gate != known {
                        return Err(Out::Not("gate"));
                    }
                }
                UNSEEN => role[v as usize] = CHAIN,
                CHAIN => {}
                _ => return Err(Out::Not("factor-in-gate")),
            }
        }
        if !any {
            return Err(Out::Not("gate-no-product"));
        }
        if gate == NONE {
            if gvars.len() == g {
                return Err(Out::Not("gate"));
            }
            gate = gvars.len() as u32;
            gvars.push(vs);
            gmask.push(1 << pattern);
            for &v in &vs {
                if role[v as usize] == PRODUCT {
                    gate_of[pidx[v as usize] as usize] = gate;
                }
            }
        } else {
            if fresh || gvars[gate as usize] != vs || gmask[gate as usize] & (1 << pattern) != 0 {
                return Err(Out::Not("gate"));
            }
            gmask[gate as usize] |= 1 << pattern;
        }
    }
    if gvars.len() != g || gmask.iter().any(|&k| k != EVEN && k != ODD) {
        return Err(Out::Not("gate-parity"));
    }
    if gate_of.iter().any(|&x| x == NONE) {
        return Err(Out::Not("product-in-no-gate"));
    }
    drop(gate_of);

    // --- the equations: gates joined through their chain variables
    clock.step("equations");
    // by variable: a chain variable's first gate, then DONE once it has its
    // second; later a factor variable's number
    let mut link: Table<u32> = table_of(clock, max_var + 1, NONE)?;
    let mut parent: Table<u32> = table(clock, g)?;
    let mut root_eq: Table<u32> = table_of(clock, g, NONE)?;
    let mut geq: Table<u32> = table(clock, g)?;
    let mut eprod: Table<u32> = table_of(clock, e * t, NONE)?;
    let mut efill: Table<u32> = table_of(clock, e, 0)?;
    let mut econst: Table<u8> = table_of(clock, e, 0)?;
    clock.pay(24 * g as u64)?;
    parent.extend(0..g as u32);
    const DONE: u32 = u32::MAX - 1;
    for gate in 0..g {
        for &v in &gvars[gate] {
            if role[v as usize] != CHAIN {
                continue;
            }
            match link[v as usize] {
                NONE => link[v as usize] = gate as u32,
                DONE => return Err(Out::Not("gate-uses")),
                first => {
                    let (a, b) = (find(&mut parent, gate as u32), find(&mut parent, first));
                    parent[a as usize] = b;
                    link[v as usize] = DONE;
                }
            }
        }
    }
    let mut equations = 0usize;
    for gate in 0..g {
        let r = find(&mut parent, gate as u32) as usize;
        if root_eq[r] == NONE {
            if equations == e {
                return Err(Out::Not("equations"));
            }
            root_eq[r] = equations as u32;
            equations += 1;
        }
        let q = root_eq[r] as usize;
        geq.push(q as u32);
        // the gate says v1 xor v2 xor v3 = 1 when its clauses forbid the
        // values with an even number of ones
        econst[q] ^= (gmask[gate] == EVEN) as u8;
        for &v in &gvars[gate] {
            match role[v as usize] {
                PRODUCT => {
                    let k = efill[q] as usize;
                    if k == t {
                        return Err(Out::Not("terms"));
                    }
                    let x = pidx[v as usize];
                    eprod[q * t + k] = x;
                    efill[q] += 1;
                    // the product is the literal, the gate reads the variable
                    econst[q] ^= (pout[x as usize] & 1) as u8;
                }
                // a chain variable that is in one gate only
                _ if link[v as usize] != DONE => return Err(Out::Not("gate-uses")),
                _ => {}
            }
        }
    }
    if equations != e || efill.iter().any(|&k| k as usize != t) {
        return Err(Out::Not("terms"));
    }
    drop(efill);
    drop(root_eq);
    drop(parent);
    drop(gmask);
    drop(pidx);

    // --- the terms: the groups of factor variables that share no product
    clock.step("terms");
    let mut fpar: Table<u32> = table(clock, factors)?;
    let mut term_of: Table<u32> = table_of(clock, factors, NONE)?;
    let mut seen: Table<u32> = table_of(clock, t, 0)?;
    let mut buf: Table<u32> = table_of(clock, t, 0)?;
    clock.pay(16 * p as u64 + 8 * (e * t) as u64)?;
    fpar.extend(0..factors as u32);
    // (the chain variables' entries of `link` are not read again; a factor
    // variable's is still NONE)
    let mut numbered = 0u32;
    for ins in pin.iter() {
        let mut f = [0u32; 3];
        for (k, &x) in ins.iter().enumerate() {
            if link[var(x)] == NONE {
                link[var(x)] = numbered;
                numbered += 1;
            }
            f[k] = link[var(x)];
        }
        for k in 1..3 {
            let (a, b) = (find(&mut fpar, f[0]), find(&mut fpar, f[k]));
            fpar[a as usize] = b;
        }
    }
    for l in 0..t {
        let x = pin[eprod[l] as usize][0];
        let r = find(&mut fpar, link[var(x)]) as usize;
        if term_of[r] != NONE {
            return Err(Out::Not("term-twice"));
        }
        term_of[r] = l as u32;
    }
    for q in 0..e {
        for k in 0..t {
            let x = eprod[q * t + k];
            let r = find(&mut fpar, link[var(pin[x as usize][0])]) as usize;
            let l = term_of[r];
            if l == NONE {
                return Err(Out::Not("term-count"));
            }
            if seen[l as usize] == q as u32 + 1 {
                return Err(Out::Not("term-twice"));
            }
            seen[l as usize] = q as u32 + 1;
            buf[l as usize] = x;
        }
        eprod[q * t..(q + 1) * t].copy_from_slice(&buf);
    }
    drop(seen);
    drop(buf);

    // --- the classes: three colours in the first term
    clock.step("classes");
    let mut colour: Table<u8> = table_of(clock, factors, BLANK)?;
    let mut start: Table<u32> = table_of(clock, factors + 1, 0)?;
    let mut adj: Table<u32> = table_of(clock, 3 * e, 0)?;
    let mut stack: Table<u32> = table(clock, factors)?;
    let mut index: Table<u32> = table_of(clock, factors, NONE)?;
    clock.pay(40 * e as u64 + 2 * factors as u64)?;
    let facs = |pin: &Table<[u32; 3]>, link: &Table<u32>, x: u32| -> [usize; 3] {
        let ins = pin[x as usize];
        [link[var(ins[0])] as usize, link[var(ins[1])] as usize, link[var(ins[2])] as usize]
    };
    for q in 0..e {
        for f in facs(&pin, &link, eprod[q * t]) {
            start[f + 1] += 1;
        }
    }
    // (a factor's equations are adj[start[f]..start[f + 1]]: counted,
    // summed up, and filled from each list's end downwards)
    for f in 0..factors {
        start[f + 1] += start[f];
    }
    for q in 0..e {
        for f in facs(&pin, &link, eprod[q * t]) {
            start[f + 1] -= 1;
            adj[start[f + 1] as usize] = q as u32;
        }
    }
    // (now start[f + 1] is where f's list begins, and it ends where the
    // list of f + 1 begins: start[f + 2], or the end of `adj` for the last)
    let list = |start: &Table<u32>, f: usize| -> (usize, usize) { (start[f + 1] as usize, if f + 2 <= factors { start[f + 2] as usize } else { 3 * e }) };
    let first = facs(&pin, &link, eprod[0]);
    let mut coloured = 0usize;
    for (k, &f) in first.iter().enumerate() {
        colour[f] = k as u8;
        stack.push(f as u32);
        coloured += 1;
    }
    while let Some(f) = stack.pop() {
        let (a, b) = list(&start, f as usize);
        for i in a..b {
            let fs = facs(&pin, &link, eprod[adj[i] as usize * t]);
            let cs = [colour[fs[0]], colour[fs[1]], colour[fs[2]]];
            let blank = cs.iter().filter(|&&c| c == BLANK).count();
            if blank == 1 {
                let k = cs.iter().position(|&c| c == BLANK).unwrap();
                let (c1, c2) = (cs[(k + 1) % 3], cs[(k + 2) % 3]);
                if c1 == c2 {
                    return Err(Out::Not("classes"));
                }
                colour[fs[k]] = 3 - c1 - c2;
                stack.push(fs[k] as u32);
                coloured += 1;
            } else if blank == 0 && (cs[0] == cs[1] || cs[0] == cs[2] || cs[1] == cs[2]) {
                return Err(Out::Not("classes"));
            }
        }
    }
    drop(stack);
    drop(adj);
    drop(start);
    // every product of the first term has one variable of each class, and
    // its variables are numbered in their classes as they come
    let mut dims = [0usize; 3];
    for q in 0..e {
        let fs = facs(&pin, &link, eprod[q * t]);
        let cs = [colour[fs[0]], colour[fs[1]], colour[fs[2]]];
        if cs.contains(&BLANK) {
            return Err(Out::Not("classes-open"));
        }
        if cs[0] == cs[1] || cs[0] == cs[2] || cs[1] == cs[2] {
            return Err(Out::Not("classes"));
        }
        for k in 0..3 {
            if index[fs[k]] == NONE {
                index[fs[k]] = dims[cs[k] as usize] as u32;
                dims[cs[k] as usize] += 1;
            }
        }
    }
    let per_term = dims[0] + dims[1] + dims[2];
    if coloured != per_term {
        return Err(Out::Not("classes-open"));
    }
    // a class of one index: the matching below could not tell its variable
    // from another class's, and the tensor is a matrix
    if dims.iter().any(|&d| d < 2) {
        return Err(Out::Not("thin"));
    }
    if (dims[0] as u128) * (dims[1] as u128) * (dims[2] as u128) != e as u128 || factors != t * per_term {
        return Err(Out::Not("partial"));
    }

    // --- the tensor: an equation is a triple of the first term's variables
    clock.step("tensor");
    let mut tensor: Table<u64> = table_of(clock, e.div_ceil(64), 0)?;
    let mut eq_at: Table<u32> = table_of(clock, e, NONE)?;
    clock.pay(8 * e as u64)?;
    for q in 0..e {
        let fs = facs(&pin, &link, eprod[q * t]);
        let mut tri = [0usize; 3];
        for k in 0..3 {
            tri[colour[fs[k]] as usize] = index[fs[k]] as usize;
        }
        let n = (tri[0] * dims[1] + tri[1]) * dims[2] + tri[2];
        if eq_at[n] != NONE {
            return Err(Out::Not("triple-twice"));
        }
        eq_at[n] = q as u32;
        if econst[q] == 1 {
            tensor[n / 64] |= 1 << (n % 64);
        }
    }
    drop(econst);

    // --- the other terms: each variable is matched to the one variable of
    // the first term that is in the first term's product of every equation
    // it is in
    clock.step("match");
    let mut cand: Table<[u32; 3]> = table_of(clock, factors, [NONE; 3])?;
    let mut inv: Table<u32> = table_of(clock, t * per_term, NONE)?;
    clock.pay(16 * (e * t) as u64 + 4 * factors as u64)?;
    for q in 0..e {
        let fs = facs(&pin, &link, eprod[q * t]);
        let reference = [fs[0] as u32, fs[1] as u32, fs[2] as u32];
        for l in 1..t {
            for f in facs(&pin, &link, eprod[q * t + l]) {
                let c = &mut cand[f];
                if *c == [NONE; 3] {
                    *c = reference;
                } else {
                    for s in c.iter_mut() {
                        if *s != STRUCK && !reference.contains(s) {
                            *s = STRUCK;
                        }
                    }
                }
            }
        }
    }
    let offset = [0, dims[0], dims[0] + dims[1]];
    for f in 0..factors {
        let r = find(&mut fpar, f as u32) as usize;
        let l = term_of[r] as usize;
        let s = if l == 0 {
            f
        } else {
            let mut left = cand[f].iter().filter(|&&s| s != STRUCK && s != NONE);
            match (left.next(), left.next()) {
                (Some(&s), None) => s as usize,
                _ => return Err(Out::Not("match")),
            }
        };
        if colour[s] == BLANK || index[s] == NONE {
            return Err(Out::Not("match"));
        }
        // in a term no two variables stand for the same variable of the
        // first term: with as many variables in every term, each product
        // is then the first term's product with its variables exchanged
        let place = l * per_term + offset[colour[s] as usize] + index[s] as usize;
        if inv[place] != NONE {
            return Err(Out::Not("match"));
        }
        inv[place] = f as u32;
    }
    Ok(Reading { t, dims, e, eprod, pout, pin, gvars, geq, tensor, eq_at })
}

/// The chosen part of a flattening.
struct Choice {
    axis: usize,
    cols: Vec<u32>,
    rows: usize,
    /// The equations of the chosen rows and columns.
    eqs: Table<u32>,
}

/// The rank test and the choice of the core's equations (steps 4 and 5 of
/// the module's head). `Err(rank)` when no flattening has more than t
/// linearly independent columns: the largest rank found.
fn choose(r: &Reading, clock: &mut Clock) -> Result<Result<Choice, usize>, Out> {
    clock.step("rank");
    let (t, dims, e) = (r.t, r.dims, r.e);
    let mut best: Option<(usize, usize, Vec<u32>, Table<u64>)> = None; // rows, axis, columns, the rows' set
    let mut bound = 0usize;
    for axis in 0..3 {
        let (a, b) = match axis {
            0 => (1, 2),
            1 => (0, 2),
            _ => (0, 1),
        };
        let ncol = dims[axis];
        let nrows = dims[a] * dims[b];
        let wr = nrows.div_ceil(64);
        // the columns as sets of rows
        let mut col: Table<u64> = table_of(clock, ncol * wr, 0)?;
        clock.pay(e as u64 + (ncol * wr) as u64)?;
        for n in 0..e {
            if r.tensor[n / 64] >> (n % 64) & 1 == 1 {
                let tri = [n / (dims[1] * dims[2]), n / dims[2] % dims[1], n % dims[2]];
                let row = tri[a] * dims[b] + tri[b];
                col[tri[axis] * wr + row / 64] |= 1 << (row % 64);
            }
        }
        // the lightest first; a column of zeros is in no basis
        let mut order: Vec<(u32, u32)> = Vec::new();
        if order.try_reserve_exact(ncol).is_err() {
            return Err(clock.end(Why::NoRoom).into());
        }
        for c in 0..ncol {
            let weight: u32 = col[c * wr..(c + 1) * wr].iter().map(|w| w.count_ones()).sum();
            if weight > 0 {
                order.push((weight, c as u32));
            }
        }
        clock.pay(order.len() as u64 * 8 + 1)?;
        order.sort_unstable();
        // elimination: each chosen column reduced by the ones before it,
        // with the place of its lowest one
        let want = t + 1;
        let mut basis: Table<u64> = table_of(clock, want * wr, 0)?;
        let mut pivot: Vec<usize> = Vec::new();
        let mut work: Table<u64> = table_of(clock, wr, 0)?;
        let mut chosen: Vec<u32> = Vec::new();
        if pivot.try_reserve_exact(want).is_err() || chosen.try_reserve_exact(want).is_err() {
            return Err(clock.end(Why::NoRoom).into());
        }
        for &(_, c) in &order {
            clock.pay(((chosen.len() + 2) * wr) as u64)?;
            work.copy_from_slice(&col[c as usize * wr..(c as usize + 1) * wr]);
            for (k, &pv) in pivot.iter().enumerate() {
                if work[pv / 64] >> (pv % 64) & 1 == 1 {
                    for (w, x) in work.iter_mut().zip(&basis[k * wr..(k + 1) * wr]) {
                        *w ^= *x;
                    }
                }
            }
            let Some(word) = work.iter().position(|&w| w != 0) else {
                continue;
            };
            let k = chosen.len();
            basis[k * wr..(k + 1) * wr].copy_from_slice(&work);
            pivot.push(word * 64 + work[word].trailing_zeros() as usize);
            chosen.push(c);
            if chosen.len() == want {
                break;
            }
        }
        bound = bound.max(chosen.len());
        if chosen.len() < want {
            continue;
        }
        // the rows that are not zero on a chosen column
        let mut set: Table<u64> = table_of(clock, wr, 0)?;
        clock.pay((want * wr) as u64)?;
        for &c in &chosen {
            for (s, x) in set.iter_mut().zip(&col[c as usize * wr..(c as usize + 1) * wr]) {
                *s |= *x;
            }
        }
        let rows: usize = set.iter().map(|w| w.count_ones() as usize).sum();
        if best.as_ref().map_or(true, |b| rows < b.0) {
            best = Some((rows, axis, chosen, set));
        }
    }
    let Some((rows, axis, cols, set)) = best else {
        return Ok(Err(bound));
    };
    let (a, b) = match axis {
        0 => (1, 2),
        1 => (0, 2),
        _ => (0, 1),
    };
    let mut eqs: Table<u32> = table(clock, rows * cols.len())?;
    clock.pay((set.len() + 4 * rows * cols.len()) as u64)?;
    for row in 0..dims[a] * dims[b] {
        if set[row / 64] >> (row % 64) & 1 == 0 {
            continue;
        }
        let mut tri = [0usize; 3];
        tri[a] = row / dims[b];
        tri[b] = row % dims[b];
        for &c in &cols {
            tri[axis] = c as usize;
            eqs.push(r.eq_at[(tri[0] * dims[1] + tri[1]) * dims[2] + tri[2]]);
        }
    }
    Ok(Ok(Choice { axis, cols, rows, eqs }))
}

/// The core, ready for the helper.
struct Picked {
    /// By variable of the formula: a bit, set for a variable of the core.
    marked: Vec<u64>,
    /// The helper's variable k + 1 is the formula's `vars[k]`.
    vars: Vec<i32>,
    /// The core's clauses in the helper's numbers, each ended by a 0.
    clauses: Table<i32>,
    /// How many.
    count: usize,
}

/// The core's clauses (step 5 of the module's head): the variables of the
/// chosen equations are marked, and a clause of the buffer is the core's
/// when all its variables are marked.
fn pick(lits: &[i32], max_var: usize, r: &Reading, choice: &Choice, clock: &mut Clock) -> Result<Picked, Out> {
    clock.step("core");
    let t = r.t;
    let words = (max_var + 1).div_ceil(64);
    let mut marked: Table<u64> = table_of(clock, words, 0)?;
    let mut inside: Table<u64> = table_of(clock, r.e.div_ceil(64), 0)?;
    clock.pay((8 * choice.eqs.len() * t + 4 * r.gvars.len()) as u64)?;
    let mut mark = |v: usize| marked[v / 64] |= 1 << (v % 64);
    for &q in choice.eqs.iter() {
        let q = q as usize;
        inside[q / 64] |= 1 << (q % 64);
        for l in 0..t {
            let x = r.eprod[q * t + l] as usize;
            mark(var(r.pout[x]));
            for &y in &r.pin[x] {
                mark(var(y));
            }
        }
    }
    for (gate, vs) in r.gvars.iter().enumerate() {
        let q = r.geq[gate] as usize;
        if inside[q / 64] >> (q % 64) & 1 == 1 {
            for &v in vs {
                mark(v as usize);
            }
        }
    }
    drop(inside);
    // the helper's numbers: the core's variables in the order of their own
    let mut dense: Table<u32> = table_of(clock, max_var + 1, 0)?;
    let nv: usize = marked.iter().map(|w| w.count_ones() as usize).sum();
    let mut vars: Table<i32> = table(clock, nv)?;
    clock.pay((max_var + 1) as u64 / 8 + nv as u64)?;
    for v in 1..=max_var {
        if marked[v / 64] >> (v % 64) & 1 == 1 {
            vars.push(v as i32);
            dense[v] = vars.len() as u32;
        }
    }
    // an equation has 4 t clauses for its products (three of two literals
    // and one of four a product) and 4 (t - 2) for its gates
    let eqs = choice.eqs.len();
    let count = eqs * 8 * (t - 1);
    let entries = eqs * (30 * t - 32);
    let mut out: Table<i32> = table(clock, entries)?;
    clock.pay(lits.len() as u64 / 4 + entries as u64)?;
    let mut found = 0usize;
    for c in clauses(lits) {
        if c.iter().all(|&l| dense[l.unsigned_abs() as usize] != 0) {
            found += 1;
            if out.len() + c.len() + 1 > entries {
                return Err(clock.end(Why::Check).into());
            }
            for &l in c {
                let d = dense[l.unsigned_abs() as usize] as i32;
                out.push(if l < 0 { -d } else { d });
            }
            out.push(0);
        }
    }
    if found != count || out.len() != entries {
        // the chosen equations' clauses and no other: it never should
        return Err(clock.end(Why::Check).into());
    }
    Ok(Picked { marked: std::mem::take(&mut *marked), vars: std::mem::take(&mut *vars), clauses: out, count })
}

/// A refutation of the formula, for the stage to write (`write`).
pub struct Refutation {
    /// The helper's proof with its deletions, in its own numbers.
    steps: Vec<crate::proof::Step>,
    /// The helper's variable k + 1 is the formula's `vars[k]`.
    vars: Vec<i32>,
    /// By variable of the formula: a bit, set for a variable of the core.
    marked: Vec<u64>,
}

enum Asked {
    Refuted(Vec<crate::proof::Step>),
    /// The helper found a model of the core. It never should: the reading
    /// and the rank test say the core has none.
    Model,
    /// No answer within the helper's limit.
    Open,
    /// The helper was told to stop (a time limit, a signal, or memory).
    Stopped,
    /// The limit does not cover the helper's start.
    Limit,
    NoRoom,
}

/// One run of the helper over the core (step 6 of the module's head), up to
/// the tick count `budget` less `reserve` and an eighth of what is left
/// after its start. Its work is added to `ticks` as it goes.
fn ask(core: &[i32], nv: usize, seed: i32, budget: u64, reserve: u64, ticks: &mut u64, stop: &AtomicBool) -> (Asked, u64) {
    let load = 2 * core.len() as u64 + nv as u64;
    if ticks.saturating_add(load).saturating_add(reserve) > budget {
        return (Asked::Limit, 0);
    }
    if stop.load(Ordering::Relaxed) {
        return (Asked::Stopped, 0);
    }
    if !crate::room::helper(nv as u64, core.len() as u64) {
        return (Asked::NoRoom, 0);
    }
    *ticks += load;
    let mut sub = Box::new(crate::internal::init());
    for &(name, value) in HELPER {
        crate::internal::set_option(&mut sub, name, value);
    }
    // the run's seed is the helper's too, so that runs with other seeds are
    // other samples of the helper's search
    crate::internal::set_option(&mut sub, "seed", seed);
    let left = budget - *ticks - reserve;
    crate::internal::set_ticks_limit(&mut sub, left / 8 * 7);
    // kept with a proof file and without one: what the pass says and what
    // it costs must not depend on a proof being asked for
    crate::proof::init_captured_steps(&mut sub);
    sub.parent_stop = stop as *const AtomicBool as usize;
    sub.parent_ticks_base = *ticks;
    sub.parent_ticks = &mut *ticks as *mut u64 as usize;
    for &l in core {
        crate::internal::add(&mut sub, l);
    }
    let res = crate::internal::solve(&mut sub);
    *ticks = sub.parent_ticks_base.saturating_add(sub.statistics.work_clock());
    let conflicts = sub.statistics.conflicts;
    let asked = match res {
        20 => Asked::Refuted(crate::proof::drain_captured_steps(&mut sub)),
        10 => Asked::Model,
        _ if stop.load(Ordering::Relaxed) => Asked::Stopped,
        _ => Asked::Open,
    };
    crate::internal::release(*sub);
    (asked, conflicts)
}

/// The fixed part of the proof's charge, in ticks: the walk over the buffer
/// that writes the deletions, two units a literal.
fn walk_cost(lits: &[i32]) -> u64 {
    (2 * lits.len() as u64).div_ceil(UNITS_PER_TICK)
}

/// The charge for the helper's lines, in ticks: a unit a literal and two a line.
fn steps_cost(steps: &[crate::proof::Step]) -> u64 {
    let units: u64 = steps
        .iter()
        .map(|s| match s {
            crate::proof::Step::Add(l) | crate::proof::Step::Delete(l) => l.len() as u64 + 2,
        })
        .sum();
    units.div_ceil(UNITS_PER_TICK)
}

/// The pass, on the input as parsed (`lits`, every clause ended by 0), up
/// to the tick count `budget`. `Some` when the formula is refuted: the
/// stage then writes the proof's lines (`write`) and hands the solver the
/// empty clause. `short` says whether the stop flag went up for lack of
/// memory (`room::Pass::short`).
pub fn run(solver: &mut Solver, lits: &[i32], budget: u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> Option<Refutation> {
    let max_var = solver.structure.max_var.max(0) as usize;
    let m = solver.structure.clauses;
    if !first_test(lits, m) {
        println!("c structtensor status=not-a-tensor at=first-clauses work=0");
        return None;
    }
    let started = std::time::Instant::now();
    let before = solver.statistics.ticks;
    let seed = solver.options.seed;
    let mut detail = String::new();
    let mut clock = Clock::new(&mut solver.statistics.ticks, stop, short, budget);
    let first: Result<Result<Picked, usize>, Out> = (|| {
        let r = read(lits, max_var, m, &mut clock)?;
        detail = format!(" terms={} dims={}x{}x{}", r.t, r.dims[0], r.dims[1], r.dims[2]);
        let choice = match choose(&r, &mut clock)? {
            Ok(choice) => choice,
            Err(rank) => return Ok(Err(rank)),
        };
        detail.push_str(&format!(" axis={} columns={} rows={} equations={}", choice.axis, choice.cols.len(), choice.rows, choice.eqs.len()));
        let picked = pick(lits, max_var, &r, &choice, &mut clock)?;
        detail.push_str(&format!(" clauses={} vars={}", picked.count, picked.vars.len()));
        Ok(Ok(picked))
    })();
    clock.publish();
    let (over, at) = (clock.over, clock.at);
    drop(clock);
    let (status, extra, refutation): (&'static str, String, Option<Refutation>) = match first {
        Err(Out::Not(at)) => ("not-a-tensor", format!(" at={}", at), None),
        Err(Out::End) => (
            match over {
                Some(Why::Stopped) => "stopped",
                Some(Why::NoRoom) => "no-room",
                Some(Why::Size) => "size",
                Some(Why::Check) => "check",
                _ => "limit",
            },
            format!(" at={}", at),
            None,
        ),
        Ok(Err(rank)) => ("rank-within-bound", format!(" rank={}", rank), None),
        Ok(Ok(picked)) => {
            let reserve = walk_cost(lits);
            let ticks = &mut solver.statistics.ticks;
            let at_start = *ticks;
            let (asked, conflicts) = ask(&picked.clauses, picked.vars.len(), seed, budget, reserve, ticks, stop);
            let helper = format!(" conflicts={} helper={}", conflicts, *ticks - at_start);
            match asked {
                Asked::Refuted(steps) => {
                    // the proof is work of the pass: charged whole before
                    // the pass says "refuted", with a proof file or without
                    let cost = reserve.saturating_add(steps_cost(&steps));
                    if ticks.saturating_add(cost) > budget {
                        ("no-budget-for-proof", helper, None)
                    } else {
                        *ticks += cost;
                        let extra = format!("{} steps={} proof={}", helper, steps.len(), cost);
                        ("refuted", extra, Some(Refutation { steps, vars: picked.vars, marked: picked.marked }))
                    }
                }
                Asked::Model => ("core-has-model", helper, None),
                Asked::Open => ("open", helper, None),
                Asked::Stopped => (if short() { "no-room" } else { "stopped" }, format!(" at=helper{}", helper), None),
                Asked::Limit => ("limit", " at=helper".to_string(), None),
                Asked::NoRoom => ("no-room", " at=helper".to_string(), None),
            }
        }
    };
    let work = solver.statistics.ticks - before;
    println!("c structtensor status={}{}{} work={} ms={}", status, extra, detail, work, started.elapsed().as_millis());
    refutation
}

/// The refutation's lines, into the solver's DRAT proof: first a deletion
/// of every clause of the formula (`lits`, the buffer the pass read) that
/// is no clause of the core and holds a variable of the core, then the
/// helper's lines with the formula's variable numbers. False when the run
/// was told to stop before the first line: nothing is written then, and
/// the caller must not hand over the empty clause. Once begun the lines are
/// written whole, with no look at the stop flag: they delete clauses of the
/// formula, so a part of them followed by a search would be no proof.
/// Without a proof file there is nothing to write, and the helper's word is
/// the answer.
pub fn write(solver: &mut Solver, r: Refutation, lits: &[i32]) -> bool {
    if solver.termination.flagged.load(Ordering::Relaxed) {
        return false;
    }
    if solver.proof.is_none() {
        return true;
    }
    let inside = |l: i32| -> bool {
        let v = l.unsigned_abs() as usize;
        r.marked[v / 64] >> (v % 64) & 1 == 1
    };
    let mut start = 0usize;
    for (i, &l) in lits.iter().enumerate() {
        if l != 0 {
            continue;
        }
        let c = &lits[start..i];
        start = i + 1;
        let held = c.iter().filter(|&&l| inside(l)).count();
        if held != 0 && held != c.len() {
            crate::proof::delete_external_from_proof(solver, c);
        }
    }
    let mut line: Vec<i32> = Vec::new();
    for step in &r.steps {
        let (add, ls) = match step {
            crate::proof::Step::Add(ls) => (true, ls),
            crate::proof::Step::Delete(ls) => (false, ls),
        };
        // (the helper's empty clause: the solver writes its own when the
        // stage hands the empty clause over)
        if ls.is_empty() {
            continue;
        }
        line.clear();
        line.extend(ls.iter().map(|&l| {
            let v = r.vars[l.unsigned_abs() as usize - 1];
            if l < 0 {
                -v
            } else {
                v
            }
        }));
        if add {
            crate::proof::add_external_lits_to_proof(solver, &line);
        } else {
            crate::proof::delete_external_from_proof(solver, &line);
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// x xor y xor z = c as four clauses.
    fn xor3(x: i32, y: i32, z: i32, c: bool, out: &mut Vec<i32>) {
        for mask in 0..8u32 {
            // the clause with these negations forbids the values with as
            // many ones as it has negations
            if (mask.count_ones() % 2 == 1) != c {
                for (k, v) in [x, y, z].into_iter().enumerate() {
                    out.push(if mask >> k & 1 == 1 { -v } else { v });
                }
                out.push(0);
            }
        }
    }

    /// The formula "the tensor `bit` is a sum of t rank-one tensors" as
    /// `tools/tensor_read.py gen` writes it: the factor variables first,
    /// then each triple's products and chain variables. `keep` leaves
    /// triples out.
    fn toy(dims: [usize; 3], t: usize, bit: &dyn Fn(usize, usize, usize) -> bool, keep: &dyn Fn(usize, usize, usize) -> bool) -> (usize, Vec<i32>) {
        let mut nv = 0i32;
        let mut new = || {
            nv += 1;
            nv
        };
        let fac: Vec<Vec<Vec<i32>>> = dims.iter().map(|&d| (0..d).map(|_| (0..t).map(|_| new()).collect()).collect()).collect();
        let mut out = Vec::new();
        for i in 0..dims[0] {
            for j in 0..dims[1] {
                for k in 0..dims[2] {
                    if !keep(i, j, k) {
                        continue;
                    }
                    let mut ps = Vec::new();
                    for l in 0..t {
                        let p = new();
                        let (x, y, z) = (fac[0][i][l], fac[1][j][l], fac[2][k][l]);
                        out.extend_from_slice(&[-p, x, 0, -p, y, 0, -p, z, 0, p, -x, -y, -z, 0]);
                        ps.push(p);
                    }
                    let mut cur = ps[0];
                    for &p in &ps[1..t - 2] {
                        let next = new();
                        xor3(cur, p, next, false, &mut out);
                        cur = next;
                    }
                    xor3(cur, ps[t - 2], ps[t - 1], bit(i, j, k), &mut out);
                }
            }
        }
        (nv as usize, out)
    }

    fn all(_: usize, _: usize, _: usize) -> bool {
        true
    }

    fn count(lits: &[i32]) -> u64 {
        lits.iter().filter(|&&l| l == 0).count() as u64
    }

    /// A small generator of numbers, so that a test's shuffles are its own.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    /// The formula with its variables renamed, a random half of them
    /// negated, its clauses in another order and their literals too.
    fn shuffled(nv: usize, lits: &[i32], seed: u64) -> Vec<i32> {
        let mut rng = Rng(seed);
        let mut perm: Vec<i32> = (1..=nv as i32).collect();
        for i in (1..nv).rev() {
            perm.swap(i, rng.below(i + 1));
        }
        let sign: Vec<i32> = (0..=nv).map(|_| if rng.below(2) == 0 { 1 } else { -1 }).collect();
        let mut cls: Vec<Vec<i32>> = clauses(lits)
            .map(|c| {
                let mut d: Vec<i32> = c.iter().map(|&l| perm[l.unsigned_abs() as usize - 1] * sign[l.unsigned_abs() as usize] * l.signum()).collect();
                for i in (1..d.len()).rev() {
                    d.swap(i, rng.below(i + 1));
                }
                d
            })
            .collect();
        for i in (1..cls.len()).rev() {
            cls.swap(i, rng.below(i + 1));
        }
        cls.into_iter().flat_map(|c| c.into_iter().chain(std::iter::once(0))).collect()
    }

    fn never() -> bool {
        false
    }

    fn reading(nv: usize, lits: &[i32]) -> Result<Reading, Out> {
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &stop, &never, u64::MAX / 16);
        read(lits, nv, count(lits), &mut clock)
    }

    fn reason(nv: usize, lits: &[i32]) -> &'static str {
        match reading(nv, lits) {
            Err(Out::Not(at)) => at,
            Err(Out::End) => "end",
            Ok(_) => "read",
        }
    }

    /// The tensor's ones.
    fn ones(r: &Reading) -> usize {
        r.tensor.iter().map(|w| w.count_ones() as usize).sum()
    }

    fn poly(i: usize, j: usize, k: usize) -> bool {
        i + j == k
    }

    fn chosen(r: &Reading) -> Result<Choice, usize> {
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &stop, &never, u64::MAX / 16);
        choose(r, &mut clock).ok().unwrap()
    }

    #[test]
    fn the_first_test_is_the_clause_count_and_eight_clauses() {
        let (_, lits) = toy([2, 2, 4], 3, &|i, j, k| k == 2 * i + j, &all);
        assert_eq!(count(&lits), 256);
        assert!(first_test(&lits, 256));
        assert!(!first_test(&lits, 255) && !first_test(&lits, 252) && !first_test(&lits, 8));
        // a unit clause, or a clause of five, among the first eight
        let mut unit = vec![1, 0];
        unit.extend_from_slice(&lits);
        assert!(!first_test(&unit, 256));
        let mut five = lits[..9].to_vec();
        five.extend_from_slice(&[1, 2, 3, 4, 5, 0]);
        five.extend_from_slice(&lits);
        assert!(!first_test(&five, 256));
        assert!(!first_test(&[], 16) && !first_test(&[1, 2, 0], 16));
    }

    #[test]
    fn the_toys_are_read_as_the_tensors_they_were_written_from() {
        // polynomial multiplication 4 x 4, three terms
        let (nv, lits) = toy([4, 4, 7], 3, &poly, &all);
        let r = reading(nv, &lits).unwrap();
        assert_eq!((r.t, r.dims, r.e, ones(&r)), (3, [4, 4, 7], 112, 16));
        // six terms: chain variables
        let (nv, lits) = toy([3, 3, 5], 6, &poly, &all);
        let r = reading(nv, &lits).unwrap();
        assert_eq!((r.t, r.dims, r.e, ones(&r)), (6, [3, 3, 5], 45, 9));
        // a table that names the pair (i, j): every column has one row
        let (nv, lits) = toy([2, 2, 4], 3, &|i, j, k| k == 2 * i + j, &all);
        let r = reading(nv, &lits).unwrap();
        assert_eq!((r.t, r.dims, r.e, ones(&r)), (3, [2, 2, 4], 16, 4));
        // 2 x 2 matrix multiplication, seven terms (it has rank seven)
        let mm = |i: usize, j: usize, k: usize| i % 2 == j / 2 && i / 2 == k / 2 && j % 2 == k % 2;
        let (nv, lits) = toy([4, 4, 4], 7, &mm, &all);
        let r = reading(nv, &lits).unwrap();
        assert_eq!((r.t, r.dims, r.e, ones(&r)), (7, [4, 4, 4], 64, 8));
        // the same under any names, signs and orders
        for seed in 1..6 {
            let again = shuffled(nv, &lits, seed);
            let r = reading(nv, &again).unwrap_or_else(|e| panic!("shuffle {}: {:?}", seed, e));
            assert_eq!((r.t, r.e, ones(&r)), (7, 64, 8), "shuffle {}", seed);
            let mut d = r.dims;
            d.sort_unstable();
            assert_eq!(d, [4, 4, 4]);
        }
    }

    #[test]
    fn the_tensor_bits_are_the_generators() {
        // a tensor with no symmetry: read back bit for bit, up to the names
        // of the classes and of the indices, which the count of ones in
        // every slice pins down here
        let bit = |i: usize, j: usize, k: usize| (i * 7 + j * 3 + k * 5 + i * j * k) % 3 == 0;
        let dims = [2, 3, 4];
        let (nv, lits) = toy(dims, 4, &bit, &all);
        for seed in 0..4 {
            let lits = if seed == 0 { lits.clone() } else { shuffled(nv, &lits, seed) };
            let r = reading(nv, &lits).unwrap();
            let total: usize = (0..2).flat_map(|i| (0..3).flat_map(move |j| (0..4).map(move |k| (i, j, k)))).filter(|&(i, j, k)| bit(i, j, k)).count();
            assert_eq!(ones(&r), total);
            // the class with two indices, three, four: found by its size
            let axis_of = |d: usize| r.dims.iter().position(|&x| x == d).unwrap();
            let (a0, a1, a2) = (axis_of(2), axis_of(3), axis_of(4));
            let at = |tri: [usize; 3]| -> bool {
                let n = (tri[0] * r.dims[1] + tri[1]) * r.dims[2] + tri[2];
                r.tensor[n / 64] >> (n % 64) & 1 == 1
            };
            // the multiset of slice weights along every class is the generator's
            for (axis, own, d) in [(a0, 0usize, 2usize), (a1, 1, 3), (a2, 2, 4)] {
                let mut got: Vec<usize> = (0..d)
                    .map(|x| {
                        let mut n = 0;
                        for y in 0..r.dims[(axis + 1) % 3] {
                            for z in 0..r.dims[(axis + 2) % 3] {
                                let mut tri = [0; 3];
                                tri[axis] = x;
                                tri[(axis + 1) % 3] = y;
                                tri[(axis + 2) % 3] = z;
                                n += at(tri) as usize;
                            }
                        }
                        n
                    })
                    .collect();
                let mut want: Vec<usize> = (0..d)
                    .map(|x| {
                        let mut n = 0;
                        for i in 0..2 {
                            for j in 0..3 {
                                for k in 0..4 {
                                    if [i, j, k][own] == x {
                                        n += bit(i, j, k) as usize;
                                    }
                                }
                            }
                        }
                        n
                    })
                    .collect();
                got.sort_unstable();
                want.sort_unstable();
                assert_eq!(got, want, "seed {} class of {} indices", seed, d);
            }
        }
    }

    #[test]
    fn what_is_not_of_the_form_is_declined_where_it_stops() {
        let (nv, lits) = toy([3, 3, 5], 4, &poly, &all);
        assert_eq!(reason(nv, &lits), "read");
        let cls: Vec<Vec<i32>> = clauses(&lits).map(|c| c.to_vec()).collect();
        let flat = |cls: &[Vec<i32>]| -> Vec<i32> { cls.iter().flat_map(|c| c.iter().copied().chain(std::iter::once(0))).collect() };
        // a clause of five literals, a unit clause
        let mut bad = cls.clone();
        bad[20] = vec![1, 2, 3, 4, 5];
        assert_eq!(reason(nv, &flat(&bad)), "lengths");
        let mut bad = cls.clone();
        bad[20] = vec![1];
        assert_eq!(reason(nv, &flat(&bad)), "lengths");
        // a clause missing: the counts do not fit
        let mut bad = cls.clone();
        bad.remove(0);
        assert_eq!(reason(nv, &flat(&bad)), "counts");
        // a product's two-literal clause names another variable
        let mut bad = cls.clone();
        let k = bad.iter().position(|c| c.len() == 2).unwrap();
        bad[k][1] = if bad[k][1] == 1 { 2 } else { 1 };
        assert!(["product", "factor-both-signs", "product-of-product"].contains(&reason(nv, &flat(&bad))), "{}", reason(nv, &flat(&bad)));
        // a product's input negated in its four-literal clause
        let mut bad = cls.clone();
        let k = bad.iter().position(|c| c.len() == 4).unwrap();
        bad[k][1] = -bad[k][1];
        assert_eq!(reason(nv, &flat(&bad)), "product");
        // one clause of a gate with a negation more: no parity
        let mut bad = cls.clone();
        let k = bad.iter().position(|c| c.len() == 3).unwrap();
        bad[k][0] = -bad[k][0];
        assert!(["gate", "gate-parity"].contains(&reason(nv, &flat(&bad))), "{}", reason(nv, &flat(&bad)));
        // a clause twice in place of another
        let mut bad = cls.clone();
        let k = bad.iter().position(|c| c.len() == 3).unwrap();
        bad[k + 1] = bad[k].clone();
        assert!(["gate", "gate-parity"].contains(&reason(nv, &flat(&bad))), "{}", reason(nv, &flat(&bad)));
        // triples left out: the tensor is not whole
        let (nv, part) = toy([4, 4, 4], 3, &poly, &|i, j, _| i + j <= 3);
        assert_eq!(reason(nv, &part), "partial");
        // a class of one index
        let (nv, thin) = toy([4, 4, 1], 3, &|i, j, _| i == j, &all);
        assert_eq!(reason(nv, &thin), "thin");
        // two terms of one triple share a factor variable: the terms are not apart
        let (nv, lits) = toy([2, 2, 4], 3, &|i, j, k| k == 2 * i + j, &all);
        let mut cls: Vec<Vec<i32>> = clauses(&lits).map(|c| c.to_vec()).collect();
        // (variable 1 is a(0, term 0), variable 2 is a(0, term 1))
        for c in cls.iter_mut() {
            for l in c.iter_mut() {
                if l.abs() == 2 {
                    *l = l.signum();
                }
            }
        }
        let why = reason(nv, &flat(&cls));
        assert!(["term-twice", "term-count", "classes", "match", "partial", "product"].contains(&why), "{}", why);
    }

    #[test]
    fn the_rank_test_takes_the_lightest_independent_columns() {
        // polynomial multiplication 8 x 8 with six terms: the flattening
        // with the 15 sums as columns has rank 15, and the seven lightest
        // columns are the two ends (weights 1, 1, 2, 2, 3, 3, 4)
        let (nv, lits) = toy([8, 8, 15], 6, &poly, &all);
        let r = reading(nv, &lits).unwrap();
        let c = chosen(&r).ok().expect("a core");
        assert_eq!((c.axis, c.cols.len(), c.rows, c.eqs.len()), (2, 7, 16, 112));
        // seven terms: the two other flattenings have rank 8 too, with 8
        // rows a column; the sums' flattening needs fewer rows
        let (nv, lits) = toy([8, 8, 15], 7, &poly, &all);
        let r = reading(nv, &lits).unwrap();
        let c = chosen(&r).ok().expect("a core");
        assert_eq!((c.axis, c.cols.len(), c.rows), (2, 8, 20));
        // 4 x 4 with seven terms: no flattening has rank above 7
        let (nv, lits) = toy([4, 4, 7], 7, &poly, &all);
        let r = reading(nv, &lits).unwrap();
        assert_eq!(chosen(&r).err(), Some(7));
        // 2 x 2 matrix multiplication: every flattening has rank 4
        let mm = |i: usize, j: usize, k: usize| i % 2 == j / 2 && i / 2 == k / 2 && j % 2 == k % 2;
        let (nv, lits) = toy([4, 4, 4], 4, &mm, &all);
        assert_eq!(chosen(&reading(nv, &lits).unwrap()).err(), Some(4));
        let (nv, lits) = toy([4, 4, 4], 3, &mm, &all);
        let c = chosen(&reading(nv, &lits).unwrap()).ok().expect("a core");
        assert_eq!((c.cols.len(), c.rows, c.eqs.len()), (4, 8, 32));
        // dependent columns are passed over: column 2 is column 0 xor column 1
        let dep = |i: usize, j: usize, k: usize| match k {
            0 => i == 0 && j == 0,
            1 => i == 1 && j == 1,
            2 => (i == 0 && j == 0) || (i == 1 && j == 1),
            _ => i == k - 1 && j == 0,
        };
        let (nv, lits) = toy([4, 2, 5], 3, &dep, &all);
        let r = reading(nv, &lits).unwrap();
        let c = chosen(&r).ok().expect("a core");
        // (the classes are named as they come: find the one with five indices)
        assert_eq!(r.dims[c.axis], 5);
        assert_eq!(c.cols.len(), 4);
    }

    #[test]
    fn the_core_is_the_chosen_equations_clauses_and_no_other() {
        let (nv, lits) = toy([5, 5, 9], 3, &poly, &all);
        for seed in 0..3 {
            let lits = if seed == 0 { lits.clone() } else { shuffled(nv, &lits, seed) };
            let r = reading(nv, &lits).unwrap();
            let c = chosen(&r).ok().expect("a core");
            // four columns of weights 1, 1, 2, 2: six rows
            assert_eq!((c.cols.len(), c.rows, c.eqs.len()), (4, 6, 24));
            let stop = AtomicBool::new(false);
            let mut ticks = 0u64;
            let mut clock = Clock::new(&mut ticks, &stop, &never, u64::MAX / 16);
            let p = pick(&lits, nv, &r, &c, &mut clock).ok().unwrap();
            assert_eq!(p.count, 24 * 8 * 2);
            assert_eq!(count(&p.clauses) as usize, p.count);
            // every clause of the core is a clause of the formula under the
            // helper's numbers, and the formula has that many over the
            // core's variables
            let mut formula: Vec<Vec<i32>> = clauses(&lits)
                .map(|c| {
                    let mut c = c.to_vec();
                    c.sort_unstable();
                    c
                })
                .collect();
            formula.sort();
            let mut inside = 0;
            for c in clauses(&lits) {
                inside += c.iter().all(|&l| p.marked[l.unsigned_abs() as usize / 64] >> (l.unsigned_abs() % 64) & 1 == 1) as usize;
            }
            assert_eq!(inside, p.count);
            for c in clauses(&p.clauses) {
                let mut back: Vec<i32> = c.iter().map(|&l| p.vars[l.unsigned_abs() as usize - 1] * l.signum()).collect();
                back.sort_unstable();
                assert!(formula.binary_search(&back).is_ok(), "{:?} is no clause of the formula", back);
            }
        }
    }

    #[test]
    fn a_charge_the_limit_does_not_cover_ends_the_reading() {
        let (nv, lits) = toy([3, 3, 5], 3, &poly, &all);
        let stop = AtomicBool::new(false);
        let mut whole = 0u64;
        {
            let mut clock = Clock::new(&mut whole, &stop, &never, u64::MAX / 16);
            let r = read(&lits, nv, count(&lits), &mut clock).ok().unwrap();
            assert!(choose(&r, &mut clock).ok().unwrap().is_ok());
            clock.publish();
        }
        assert!(whole > 0);
        let mut ended = 0;
        for limit in 0..=whole + 1 {
            let mut ticks = 1000u64;
            let mut clock = Clock::new(&mut ticks, &stop, &never, 1000 + limit);
            let got = read(&lits, nv, count(&lits), &mut clock).and_then(|r| choose(&r, &mut clock).map(|_| ()));
            clock.publish();
            let over = clock.over;
            drop(clock);
            assert!(ticks - 1000 <= limit, "limit {}: work {}", limit, ticks - 1000);
            match got {
                Ok(()) => assert!(limit >= whole, "limit {}: read with less than the whole work {}", limit, whole),
                Err(Out::End) => {
                    assert_eq!(over, Some(Why::Limit));
                    assert!(limit <= whole, "limit {} covers the whole work {}", limit, whole);
                    ended += 1;
                }
                Err(Out::Not(at)) => panic!("limit {}: declined at {}", limit, at),
            }
        }
        assert!(ended as u64 >= whole);
        // the stop flag ends it too
        let raised = AtomicBool::new(true);
        let mut ticks = 0u64;
        let mut clock = Clock::new(&mut ticks, &raised, &never, u64::MAX / 16);
        assert!(matches!(read(&lits, nv, count(&lits), &mut clock), Err(Out::End)));
        assert_eq!(clock.over, Some(Why::Stopped));
    }
}
