//! Not in kissat. The divider and square-root pass of the structure pass
//! (bead SAT-playground-skz.23, 2026-10-27): a one-output miter of two
//! dividers, or of two square roots, is decided by proving the rows'
//! signals equal one by one.
//!
//! In plain terms. Each of the five 2025 div and sqrt miters compares one
//! output bit of two versions of an EPFL circuit (the original against its
//! best 6-input-LUT version). Both versions compute that bit the textbook
//! way, row by row: in long division row j brings down dividend bit j,
//! compares the partial remainder with the divisor and subtracts when it
//! fits; the digit-by-digit square root brings down two bits a step. So
//! each row's quotient (root) bit and remainder bits exist as signals on
//! both sides. Proving them equal row after row is a chain of small checks,
//! each easy once the rows above it are proven; the last one is the
//! compared bit, and the miter then needs no search at all (solver README
//! "Divider and square-root miters: census and certificate";
//! `tools/divsqrt_census.py` is the prototype).
//!
//! What the pass does, in order:
//! 1. reads the formula as a circuit by first literal: every clause belongs
//!    to the gate its first literal names (the shape of ABC's write_cnf),
//!    and each group must define its variable by a truth table over at most
//!    six inputs; a unit on any other variable is a constant, and the one
//!    unit on a gate is the miter's root, an xor of one signal per side.
//!    A few clauses added to the circuit are set aside (bead skz.27, at
//!    most MAX_ASIDE): a group that defines nothing gives up the clauses on
//!    one of its variables when the rest define it, or all of them when
//!    they are all on one variable (a symmetry-breaking clause on two
//!    inputs, as Satsuma adds to div_miter_lec__2). Without a unit on a
//!    gate, the root may be two such clauses, x | y and ~x | ~y over two
//!    gates: a root unit propagated into its xor, as Satsuma's fix mode
//!    leaves it. The clauses set aside stay in the sub-calls (but for the
//!    root's); every gate read is still implied by the formula;
//! 2. finds the function by probes: a divider (the first side's output is
//!    bit k of floor(a / b) for n-bit a and b, b = 0 giving all ones as a
//!    restoring array does; the inputs are a[k..n-1] and b[0..n-1], and one
//!    input set at a time tells a's bits from b's) or a square root (the low
//!    bit of isqrt of the inputs read as one number). The inputs' bit
//!    positions are their order, or the text order of their names (b[0],
//!    b[10], ..., b[19], b[1], ...), whichever simulation on random inputs
//!    confirms; the pass declines otherwise;
//! 3. runs the restoring recurrence next to the circuit on random inputs
//!    (divisors of random bit length, so every row's quotient bit varies)
//!    and takes, for each row value, the shallowest signal of each side that
//!    computes it or its complement: a pair. A value a gate of both sides
//!    computes needs no pair;
//! 4. proves the pairs in row order (rows top down; in a row the quotient
//!    or root bit, then the remainder bits from the lowest), each by a
//!    sub-call of the full solver (variable addition, pre- and inprocessing
//!    off) on the circuit, the pairs proven so far and "the two signals
//!    differ". A satisfiable sub-call's model is an input on which the
//!    circuit is simulated: every pending pair that differs there is
//!    dropped. With a proof file a fresh d = x xor y is defined by four red
//!    steps, the sub-call's clauses are the rup steps of a pbc that gives
//!    ~d, and (~x | y) and (x | ~y) follow by rup. With `--structdivassume`
//!    (bead SAT-playground-lhf) the pairs are instead questions to one
//!    solver that is loaded once and keeps what it learned (`chain_one`
//!    below);
//! 5. adds the proven pairs' clauses to F'. The search then sees the miter
//!    with them (on the 2025 cells it needs no conflicts).

use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use crate::fixedhash::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};

const MAX_SUPPORT: usize = 6; // a gate's truth table fits in a u64
const MAX_VARS: i32 = 1 << 18; // beyond this the pass does not read (the simulation keeps 32 words a variable)
const MAX_INPUTS: usize = 512;
const MAX_WIDTH: usize = 64; // divider operands of at most 64 bits (the rows fit in u128)
const MAX_SQRT_INPUTS: usize = 124; // radicand bits (the rows fit in u128)
const SAMPLES: usize = 2048; // random inputs for the candidates
const WORDS: usize = SAMPLES / 64;
const CHECK_SAMPLES: usize = 1024; // random inputs for the function check
// The sub-call's conflict limit per pair. On div_miter_lec__2 every row pair
// but one takes at most 95K conflicts (all but five under 20K); the compared
// bit's own pair is the miter itself, and the search (every technique on,
// with the proven pairs) finishes it in 630K conflicts where a plain sub-call
// does not in 4M. On the four smaller cells the compared bit takes 44K-67K.
const PAIR_CONFLICTS: u32 = 250_000;

fn debug() -> bool {
    std::env::var_os("SAT_STRUCT_DEBUG").is_some()
}

/// Work in one piece: charged when the limit covers it, else Err.
fn reserve(work: &mut u64, cost: u64, stopped: &dyn Fn(u64) -> bool) -> Result<(), String> {
    if stopped(work.saturating_add(cost)) {
        return Err("budget".into());
    }
    *work += cost;
    Ok(())
}

// ---------------------------------------------------------------------------
// reading the circuit
// ---------------------------------------------------------------------------

/// The function `tt` of `sup` (sorted variables; minterm m: bit i of m is
/// the value of sup[i]).
#[derive(Clone)]
struct Gate {
    sup: Vec<i32>,
    tt: u64,
}

struct Net {
    nv: usize,
    gates: Vec<Option<Gate>>,
    /// The gates, every one after its inputs.
    order: Vec<i32>,
    /// 1 true, -1 false, 0 no constant.
    constant: Vec<i8>,
    inputs: Vec<i32>,
    /// Per clause id: the root's clauses, left out of the sub-calls: a copy
    /// of its unit, or the two binary clauses of a root propagated into
    /// them (bead skz.27).
    root_unit: Vec<bool>,
    /// The two side signals, and whether the root asserts a == b (so a
    /// refutation shows a is b's complement).
    a: i32,
    b: i32,
    invert: bool,
    level: Vec<u32>,
    /// 1 in a's cone, 2 in b's, 3 in both.
    side: Vec<u8>,
    /// The simulation's slot of each variable the circuit uses (inputs,
    /// constants, gates), so its tables are the circuit's size whatever the
    /// formula's numbers are; `consts` the constant variables.
    pos: Vec<u32>,
    slots: usize,
    consts: Vec<i32>,
}

impl Net {
    fn shared(&self, v: i32) -> bool {
        self.side[v as usize] == 3
    }
    /// The simulation slot of a variable the circuit uses.
    fn at(&self, v: i32) -> usize {
        self.pos[v as usize] as usize
    }
}

/// Truth table of v over `support` if the clauses determine v for every
/// assignment of the support, else None.
fn definition_tt(v: i32, ids: &[u32], f: &Formula, support: &[i32], work: &mut u64) -> Option<u64> {
    let n = support.len();
    let mut pos: Vec<Vec<(u8, bool)>> = Vec::new();
    let mut neg: Vec<Vec<(u8, bool)>> = Vec::new();
    for &ci in ids {
        let c = f.clause(ci as usize);
        let mut others = Vec::with_capacity(c.len());
        let mut sign = 0i8;
        for &l in c {
            if l.abs() == v {
                sign = if l > 0 { 1 } else { -1 };
            } else {
                let i = support.iter().position(|&u| u == l.abs())? as u8;
                others.push((i, l > 0));
            }
        }
        match sign {
            1 => pos.push(others),
            -1 => neg.push(others),
            _ => return None,
        }
        *work += c.len() as u64;
    }
    let mut tt = 0u64;
    for m in 0..(1u32 << n) {
        *work += (pos.len() + neg.len()) as u64;
        let violated = |others: &Vec<(u8, bool)>| others.iter().all(|&(i, val)| (((m >> i) & 1) == 1) != val);
        let pv = pos.iter().any(violated);
        let nv = neg.iter().any(violated);
        if pv == nv {
            return None; // both: a constraint; neither: v is free here
        }
        if pv {
            tt |= 1u64 << m;
        }
    }
    Some(tt)
}

/// The gate `ids` define on v, or Err with the size of their support when
/// they do not define it (none, or more than MAX_SUPPORT variables, or no
/// function of them). The table's work is reserved in full: a visit per
/// literal, then every clause per minterm (definition_tt counts the same
/// into a scratch counter; Codex review round 1).
fn define(v: i32, ids: &[u32], f: &Formula, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<Result<Gate, usize>, String> {
    let size: u64 = ids.iter().map(|&ci| f.clause(ci as usize).len() as u64 + 1).sum();
    reserve(work, size, stopped)?;
    let mut sup: Vec<i32> = Vec::new();
    for &ci in ids {
        for &l in f.clause(ci as usize) {
            if l.abs() != v {
                sup.push(l.abs());
            }
        }
    }
    sup.sort_unstable();
    sup.dedup();
    if sup.is_empty() || sup.len() > MAX_SUPPORT {
        return Ok(Err(sup.len()));
    }
    reserve(work, size + (1u64 << sup.len()) * ids.len() as u64, stopped)?;
    let n = sup.len();
    Ok(definition_tt(v, ids, f, &sup, &mut 0).map(|tt| Gate { sup, tt }).ok_or(n))
}

/// At most this many clauses may be set aside as no part of any gate (a
/// clause added after the circuit was written joins the group of its first
/// literal; past this the formula is no circuit with a few extras).
const MAX_ASIDE: usize = 64;

/// A group of clauses that does not define its variable v (bead skz.27):
/// the split that sets aside the clauses on one other variable u so that
/// the rest define v (the fewest clauses aside, then the smallest u), else,
/// when every clause of the group is on one u, the whole group (v is then
/// no gate), else None. Only a gate's group with a clause or two more is
/// tried: at most 2 * MAX_SUPPORT variables and a 6-input gate's clauses
/// plus MAX_ASIDE. The clauses set aside stay in the formula and in the
/// sub-calls; they are only not read as a gate. A gate read from part of
/// its group is still implied by the formula, whose clauses those are.
fn split_group(v: i32, group: &[u32], f: &Formula, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<Option<(Option<Gate>, Vec<u32>)>, String> {
    if group.len() > (1 << MAX_SUPPORT) + MAX_ASIDE {
        return Ok(None);
    }
    let size: u64 = group.iter().map(|&ci| f.clause(ci as usize).len() as u64 + 1).sum();
    reserve(work, size, stopped)?;
    let mut vars: Vec<i32> = Vec::new();
    for &ci in group {
        for &l in f.clause(ci as usize) {
            if l.abs() != v {
                vars.push(l.abs());
            }
        }
    }
    vars.sort_unstable();
    vars.dedup();
    if vars.len() > 2 * MAX_SUPPORT {
        return Ok(None);
    }
    // a partition per variable: a visit per literal each
    reserve(work, vars.len() as u64 * size, stopped)?;
    let mut best: Option<(Gate, Vec<u32>)> = None;
    let mut whole = false;
    for &u in &vars {
        let (aside, rest): (Vec<u32>, Vec<u32>) = group.iter().partition(|&&ci| f.clause(ci as usize).iter().any(|l| l.abs() == u));
        if rest.is_empty() {
            whole = true;
            continue;
        }
        if best.as_ref().is_some_and(|(_, b)| b.len() <= aside.len()) {
            continue;
        }
        if let Ok(g) = define(v, &rest, f, work, stopped)? {
            best = Some((g, aside));
        }
    }
    Ok(match best {
        Some((g, aside)) => Some((Some(g), aside)),
        None if whole => Some((None, group.to_vec())),
        None => None,
    })
}

fn read_net(f: &Formula, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<Net, String> {
    let nv = f.vars as usize + 1;
    // the grouping by first literal: three tables per variable, one slot per
    // clause, a visit per literal and clause
    reserve(work, 3 * nv as u64 + 3 * f.len() as u64 + f.lits.len() as u64, stopped)?;
    let mut count = vec![0u32; nv + 1];
    let mut present = vec![false; nv];
    let mut units: Vec<(usize, i32)> = Vec::new();
    for i in 0..f.len() {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if c.is_empty() {
            return Err("the empty clause".into());
        }
        for &l in c {
            present[l.unsigned_abs() as usize] = true;
        }
        if c.len() == 1 {
            units.push((i, c[0]));
        } else {
            count[c[0].unsigned_abs() as usize] += 1;
        }
    }
    let mut first = vec![0u32; nv + 1];
    for v in 0..nv {
        first[v + 1] = first[v] + count[v];
    }
    let mut pos = first.clone();
    let mut ids = vec![0u32; first[nv] as usize];
    for i in 0..f.len() {
        if f.taut[i] || f.clause(i).len() < 2 {
            continue;
        }
        let v = f.clause(i)[0].unsigned_abs() as usize;
        ids[pos[v] as usize] = i as u32;
        pos[v] += 1;
    }
    // every group a definition, but for a few clauses set aside (a clause
    // added to the circuit, such as a symmetry-breaking one, or a root that
    // was propagated into two binary clauses: bead skz.27)
    let mut gates: Vec<Option<Gate>> = vec![None; nv];
    let mut aside: Vec<u32> = Vec::new();
    for v in 1..nv {
        let group = &ids[first[v] as usize..first[v + 1] as usize];
        if group.is_empty() {
            continue;
        }
        let support = match define(v as i32, group, f, work, stopped)? {
            Ok(g) => {
                gates[v] = Some(g);
                continue;
            }
            Err(n) => n,
        };
        match split_group(v as i32, group, f, work, stopped)? {
            Some((g, out)) => {
                gates[v] = g;
                aside.extend(out);
                if aside.len() > MAX_ASIDE {
                    return Err(format!("more than {} clauses define no gate", MAX_ASIDE));
                }
            }
            None if support == 0 || support > MAX_SUPPORT => return Err(format!("the clauses of {} read {} inputs", v, support)),
            None => return Err(format!("the clauses of {} do not define it", v)),
        }
    }
    // units: the root on a gate, constants elsewhere
    let mut constant = vec![0i8; nv];
    let mut root: Option<i32> = None;
    let mut root_unit = vec![false; f.len()];
    for &(i, l) in &units {
        let v = l.unsigned_abs() as usize;
        if gates[v].is_some() {
            match root {
                None => root = Some(l),
                Some(r) if r == l => {}
                Some(_) => return Err("a second unit on a gate".into()),
            }
            root_unit[i] = true;
        } else {
            let b: i8 = if l > 0 { 1 } else { -1 };
            if constant[v] == -b {
                return Err("two opposite units".into());
            }
            constant[v] = b;
        }
    }
    // without a unit on a gate, the root may be two binary clauses set
    // aside, x | y and ~x | ~y over two gates: the root's unit propagated
    // into its xor's clauses, as a preprocessor leaves it (bead skz.27).
    // Both are the root's, left out of the sub-calls like its unit.
    let mut root_pair: Option<(i32, i32)> = None;
    if root.is_none() {
        let bins: Vec<(u32, i32, i32)> = aside
            .iter()
            .filter_map(|&ci| {
                let c = f.clause(ci as usize);
                (c.len() == 2).then(|| (ci, c[0], c[1]))
            })
            .collect();
        reserve(work, (bins.len() * bins.len()) as u64, stopped)?;
        let gate = |l: i32| gates[l.unsigned_abs() as usize].is_some();
        let mut found: Option<(u32, u32, i32, i32)> = None;
        for (x, &(ci, p, q)) in bins.iter().enumerate() {
            for &(cj, p2, q2) in &bins[x + 1..] {
                let complement = (p2 == -p && q2 == -q) || (p2 == -q && q2 == -p);
                if complement && p.abs() != q.abs() && gate(p) && gate(q) {
                    if found.is_some() {
                        return Err("two roots in clauses set aside".into());
                    }
                    found = Some((ci, cj, p, q));
                }
            }
        }
        let (ci, cj, p, q) = found.ok_or("no unit on a gate")?;
        root_unit[ci as usize] = true;
        root_unit[cj as usize] = true;
        root_pair = Some((p, q));
    }
    // the order, every gate after its inputs; a cycle ends the reading
    reserve(work, 4 * nv as u64, stopped)?;
    let mut order: Vec<i32> = Vec::new();
    let mut state = vec![0u8; nv]; // 1 open, 2 done
    for r in 1..nv {
        if gates[r].is_none() || state[r] != 0 {
            continue;
        }
        let mut stack: Vec<(i32, bool)> = vec![(r as i32, false)];
        while let Some((v, done)) = stack.pop() {
            let vi = v as usize;
            if done {
                state[vi] = 2;
                order.push(v);
                continue;
            }
            if state[vi] == 2 {
                continue;
            }
            if state[vi] == 1 {
                return Err(format!("a cycle through {}", v));
            }
            state[vi] = 1;
            stack.push((v, true));
            for &u in &gates[vi].as_ref().unwrap().sup {
                let ui = u as usize;
                if gates[ui].is_some() {
                    if state[ui] == 1 {
                        return Err(format!("a cycle through {}", u));
                    }
                    if state[ui] == 0 {
                        stack.push((u, false));
                    }
                }
            }
        }
        *work += 1;
        if stopped(*work) {
            return Err("budget".into());
        }
    }
    let inputs: Vec<i32> = (1..nv as i32).filter(|&v| present[v as usize] && gates[v as usize].is_none() && constant[v as usize] == 0).collect();
    if inputs.is_empty() || inputs.len() > MAX_INPUTS {
        return Err(format!("{} inputs", inputs.len()));
    }
    let (a, b, invert) = match (root, root_pair) {
        (Some(root), _) => {
            let rg = gates[root.unsigned_abs() as usize].as_ref().unwrap();
            if rg.sup.len() != 2 || (rg.tt != 0b0110 && rg.tt != 0b1001) {
                return Err("the root is no xor of two signals".into());
            }
            // an xnor asserted, or an xor denied: a == b asserted
            (rg.sup[0], rg.sup[1], (rg.tt == 0b1001) == (root > 0))
        }
        // p | q and ~p | ~q: p and q differ, so the variables agree when
        // exactly one of the two literals is negative
        (None, Some((p, q))) => (p.abs().min(q.abs()), p.abs().max(q.abs()), (p < 0) != (q < 0)),
        (None, None) => unreachable!("the root was found above"),
    };
    // the levels and the two cones: a visit per gate input, three times, and
    // two tables
    let edges: u64 = order.iter().map(|&v| gates[v as usize].as_ref().unwrap().sup.len() as u64).sum();
    reserve(work, 3 * edges + 2 * nv as u64, stopped)?;
    let mut level = vec![0u32; nv];
    for &v in &order {
        let g = gates[v as usize].as_ref().unwrap();
        level[v as usize] = 1 + g.sup.iter().map(|&u| level[u as usize]).max().unwrap_or(0);
    }
    let mut side = vec![0u8; nv];
    for (bit, start) in [(1u8, a), (2u8, b)] {
        let mut stack = vec![start];
        while let Some(v) = stack.pop() {
            let vi = v as usize;
            if side[vi] & bit != 0 {
                continue;
            }
            side[vi] |= bit;
            if let Some(g) = &gates[vi] {
                stack.extend(g.sup.iter().copied());
            }
        }
    }
    let mut pos = vec![u32::MAX; nv];
    let mut slots = 0usize;
    let mut consts: Vec<i32> = Vec::new();
    for v in 1..nv {
        if gates[v].is_some() || constant[v] != 0 || (present[v] && gates[v].is_none()) {
            pos[v] = slots as u32;
            slots += 1;
            if constant[v] != 0 {
                consts.push(v as i32);
            }
        }
    }
    Ok(Net { nv, gates, order, constant, inputs, root_unit, a, b, invert, level, side, pos, slots, consts })
}

// ---------------------------------------------------------------------------
// simulation
// ---------------------------------------------------------------------------

/// Every signal's value on `words * 64` input patterns; `set(v, out)`
/// writes input v's words.
fn simulate(net: &Net, words: usize, set: &dyn Fn(i32, &mut [u64]), work: &mut u64) -> Vec<u64> {
    let mut val = vec![0u64; net.slots * words];
    for &v in &net.inputs {
        let p = net.at(v);
        set(v, &mut val[p * words..(p + 1) * words]);
    }
    for &v in &net.consts {
        if net.constant[v as usize] == 1 {
            let p = net.at(v);
            for w in 0..words {
                val[p * words + w] = u64::MAX;
            }
        }
    }
    for &v in &net.order {
        let g = net.gates[v as usize].as_ref().unwrap();
        *work += (words as u64) << g.sup.len();
        for w in 0..words {
            let mut out = 0u64;
            for m in 0..(1u32 << g.sup.len()) {
                if (g.tt >> m) & 1 == 1 {
                    let mut term = u64::MAX;
                    for (i, &u) in g.sup.iter().enumerate() {
                        let x = val[net.at(u) * words + w];
                        term &= if (m >> i) & 1 == 1 { x } else { !x };
                    }
                    out |= term;
                }
            }
            val[net.at(v) * words + w] = out;
        }
    }
    val
}

fn sim_cost(net: &Net, words: usize) -> u64 {
    net.order.iter().map(|&v| (words as u64) << net.gates[v as usize].as_ref().unwrap().sup.len()).sum::<u64>() + (net.slots * words + net.consts.len()) as u64
}

/// splitmix64: the pass's own generator, seeded the same on every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// A random number of `bits` bits (at most 128).
    fn bits(&mut self, bits: usize) -> u128 {
        let x = ((self.next() as u128) << 64) | self.next() as u128;
        if bits >= 128 {
            x
        } else {
            x & ((1u128 << bits) - 1)
        }
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn isqrt(x: u128) -> u128 {
    // the bit-by-bit method: exact for every u128
    let mut rem = x;
    let mut root: u128 = 0;
    let mut bit: u128 = 1u128 << 126;
    while bit > x {
        bit >>= 2;
    }
    while bit != 0 {
        if rem >= root + bit {
            rem -= root + bit;
            root = (root >> 1) + bit;
        } else {
            root >>= 1;
        }
        bit >>= 2;
    }
    root
}

/// Bit indices lo..hi in the text order of their names (`b[0]`, `b[10]`,
/// ..., `b[19]`, `b[1]`, `b[20]`, ...).
fn text_order(lo: usize, hi: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (lo..hi).collect();
    v.sort_by_key(|&i| format!("{}]", i));
    v
}

// ---------------------------------------------------------------------------
// the function
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum Func {
    /// bit k of floor(a / b) for width-bit a and b; (input, bit) per operand
    Div { width: usize, k: usize, a: Vec<(i32, usize)>, b: Vec<(i32, usize)> },
    /// the low bit of isqrt(x) for the inputs read as one n-bit number
    Sqrt { n: usize, x: Vec<(i32, usize)> },
}

/// Samples as (a, b) for a divider, (x, 0) for a square root.
fn samples(func: &Func, count: usize, rng: &mut Rng) -> Vec<(u128, u128)> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        match func {
            Func::Div { width, k, .. } => {
                // mostly divisors of a random bit length up to width-k, so that
                // every row's quotient bit is 1 on some samples, 0 on others
                let small = width - k;
                let r = rng.below(100);
                let b = if r < 5 {
                    0
                } else if r < 15 || small == 0 {
                    rng.bits(*width)
                } else {
                    let len = 1 + rng.below(small as u64) as usize;
                    (1u128 << (len - 1)) | rng.bits(len - 1)
                };
                let a = rng.bits(*width) & !((1u128 << k) - 1);
                out.push((a, b));
            }
            Func::Sqrt { n, .. } => out.push((rng.bits(*n), 0)),
        }
    }
    out
}

/// The inputs' words for the samples.
fn input_words(func: &Func, samples: &[(u128, u128)]) -> HashMap<i32, Vec<u64>> {
    let words = samples.len().div_ceil(64);
    let mut m: HashMap<i32, Vec<u64>> = HashMap::default();
    let mut put = |v: i32, s: usize, on: bool| {
        let e = m.entry(v).or_insert_with(|| vec![0u64; words]);
        if on {
            e[s / 64] |= 1u64 << (s % 64);
        }
    };
    for (s, &(x, y)) in samples.iter().enumerate() {
        match func {
            Func::Div { a, b, .. } => {
                for &(v, i) in a {
                    put(v, s, (x >> i) & 1 == 1);
                }
                for &(v, i) in b {
                    put(v, s, (y >> i) & 1 == 1);
                }
            }
            Func::Sqrt { x: bits, .. } => {
                for &(v, i) in bits {
                    put(v, s, (x >> i) & 1 == 1);
                }
            }
        }
    }
    m
}

/// The compared bit on a sample.
fn output(func: &Func, (x, y): (u128, u128)) -> bool {
    match func {
        Func::Div { width, k, .. } => {
            let q = if y == 0 { (1u128 << width) - 1 } else { x / y };
            (q >> k) & 1 == 1
        }
        Func::Sqrt { .. } => isqrt(x) & 1 == 1,
    }
}

/// Simulate the samples and compare signal `sig` with the function.
/// Some(negated) when it equals the function or its complement.
fn check(net: &Net, func: &Func, sig: i32, rng: &mut Rng, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<Option<bool>, String> {
    let words = CHECK_SAMPLES / 64;
    reserve(work, sim_cost(net, words) + (CHECK_SAMPLES as u64) * (net.inputs.len() as u64 + 4), stopped)?;
    let s = samples(func, CHECK_SAMPLES, rng);
    let iw = input_words(func, &s);
    let val = simulate(net, words, &|v, out| {
        if let Some(w) = iw.get(&v) {
            out.copy_from_slice(w);
        }
    }, &mut 0);
    let mut want = vec![0u64; words];
    for (i, &smp) in s.iter().enumerate() {
        if output(func, smp) {
            want[i / 64] |= 1u64 << (i % 64);
        }
    }
    let got = &val[net.at(sig) * words..(net.at(sig) + 1) * words];
    if got == &want[..] {
        return Ok(Some(false));
    }
    if got.iter().zip(&want).all(|(g, w)| *g == !w) {
        return Ok(Some(true));
    }
    Ok(None)
}

fn recognize(net: &Net, rng: &mut Rng, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<(Func, bool), String> {
    let n = net.inputs.len();
    // one input set at a time (pattern 0: none)
    let words = (n + 1).div_ceil(64);
    reserve(work, sim_cost(net, words), stopped)?;
    let idx: HashMap<i32, usize> = net.inputs.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let val = simulate(net, words, &|v, out| {
        let p = 1 + idx[&v];
        out[p / 64] |= 1u64 << (p % 64);
    }, &mut 0);
    let bit = |p: usize| (val[net.at(net.a) * words + p / 64] >> (p % 64)) & 1 == 1;
    let zero = bit(0);
    let a_like: Vec<i32> = net.inputs.iter().enumerate().filter(|&(i, _)| bit(1 + i) == zero).map(|(_, &v)| v).collect();
    let b_like: Vec<i32> = net.inputs.iter().enumerate().filter(|&(i, _)| bit(1 + i) != zero).map(|(_, &v)| v).collect();
    let width = b_like.len();
    if (2..=MAX_WIDTH).contains(&width) && !a_like.is_empty() && a_like.len() <= width {
        let k = width - a_like.len();
        let orders: [(Vec<usize>, Vec<usize>); 2] = [
            ((0..width).collect(), (k..width).collect()),
            (text_order(0, width), text_order(k, width)),
        ];
        for (bo, ao) in orders {
            let func = Func::Div {
                width,
                k,
                a: a_like.iter().copied().zip(ao.iter().copied()).collect(),
                b: b_like.iter().copied().zip(bo.iter().copied()).collect(),
            };
            if let Some(neg) = check(net, &func, net.a, rng, work, stopped)? {
                return Ok((func, neg));
            }
        }
    }
    if n % 2 == 0 && (2..=MAX_SQRT_INPUTS).contains(&n) {
        let mut orders: Vec<Vec<usize>> = vec![(0..n).collect()];
        if n <= 128 {
            // the text order of a[lo..127], as for the 128-bit EPFL square root
            let lo = 128 - n;
            orders.push(text_order(lo, 128).into_iter().map(|i| i - lo).collect());
        }
        for o in orders {
            let func = Func::Sqrt { n, x: net.inputs.iter().copied().zip(o.iter().copied()).collect() };
            if let Some(neg) = check(net, &func, net.a, rng, work, stopped)? {
                return Ok((func, neg));
            }
        }
    }
    Err("neither a divider nor a square root".into())
}

// ---------------------------------------------------------------------------
// the candidates
// ---------------------------------------------------------------------------

struct Pair {
    name: String,
    x: i32,
    y: i32,
}

/// The row values in chain order, as (name, per-sample bits).
fn row_values(func: &Func, s: &[(u128, u128)]) -> Vec<(String, Vec<u64>)> {
    let words = s.len().div_ceil(64);
    let mut out: Vec<(String, Vec<u64>)> = Vec::new();
    for (smp, &(x, y)) in s.iter().enumerate() {
        // every sample yields the same values in the same order: the first
        // one names them
        let mut t = 0usize;
        let mut set = |name: &dyn Fn() -> String, on: bool| {
            if smp == 0 {
                out.push((name(), vec![0u64; words]));
            }
            if on {
                out[t].1[smp / 64] |= 1u64 << (smp % 64);
            }
            t += 1;
        };
        match func {
            Func::Div { width, k, .. } => {
                let mut r: u128 = 0;
                for j in (*k..*width).rev() {
                    let t = 2 * r + ((x >> j) & 1);
                    let q = t >= y;
                    r = if q { t - y } else { t };
                    set(&|| format!("q{}", j), q);
                    for i in 0..=(width - j) {
                        set(&|| format!("R{}.{}", j, i), (r >> i) & 1 == 1);
                    }
                }
            }
            Func::Sqrt { n, .. } => {
                let steps = n / 2;
                for i in (0..steps).rev() {
                    let part = x >> (2 * i);
                    let q = isqrt(part);
                    let r = part - q * q;
                    set(&|| format!("r{}", i), q & 1 == 1);
                    for b in 0..(steps - i + 2) {
                        set(&|| format!("R{}.{}", i, b), (r >> b) & 1 == 1);
                    }
                }
            }
        }
    }
    out
}

/// Per side, the canonical signature (the one with the first sample 0) to
/// the gates computing it, as (shared, level, literal): the literal is
/// negative when the gate computes the complement.
fn candidates(net: &Net, func: &Func, rng: &mut Rng, work: &mut u64, stopped: &dyn Fn(u64) -> bool) -> Result<Vec<Pair>, String> {
    // the simulation, the index (a signature per gate and side), the input
    // words and the recurrence's values per sample
    let values: u64 = match func {
        Func::Div { width, k, .. } => ((*k..*width).map(|j| width - j + 2).sum::<usize>()) as u64,
        Func::Sqrt { n, .. } => ((0..n / 2).map(|i| n / 2 - i + 3).sum::<usize>()) as u64,
    };
    reserve(work, sim_cost(net, WORDS) + 3 * (net.slots * WORDS) as u64 + net.nv as u64 + (SAMPLES as u64) * (net.inputs.len() as u64 + 4 * values), stopped)?;
    let s = samples(func, SAMPLES, rng);
    let iw = input_words(func, &s);
    let val = simulate(net, WORDS, &|v, out| {
        if let Some(w) = iw.get(&v) {
            out.copy_from_slice(w);
        }
    }, &mut 0);
    let sig = |v: i32| &val[net.at(v) * WORDS..(net.at(v) + 1) * WORDS];
    let canonical = |w: &[u64]| -> (Vec<u64>, bool) {
        if w[0] & 1 == 1 {
            (w.iter().map(|x| !x).collect(), true)
        } else {
            (w.to_vec(), false)
        }
    };
    // the sides agree on every sample, or the miter is no theorem the pass
    // could prove
    let (sa, sb) = (sig(net.a), sig(net.b));
    if !sa.iter().zip(sb).all(|(x, y)| if net.invert { *x == !y } else { x == y }) {
        return Err("the sides differ on a sample".into());
    }
    let mut index: [HashMap<Vec<u64>, (bool, u32, i32)>; 2] = [HashMap::default(), HashMap::default()];
    let mut by_shared: crate::fixedhash::HashSet<Vec<u64>> = crate::fixedhash::HashSet::default();
    for v in 1..net.nv as i32 {
        if net.gates[v as usize].is_none() {
            continue;
        }
        let side = net.side[v as usize];
        let (key, neg) = canonical(sig(v));
        if net.shared(v) {
            by_shared.insert(key.clone());
        }
        let entry = (net.shared(v), net.level[v as usize], if neg { -v } else { v });
        for (k, bit) in [(0usize, 1u8), (1usize, 2u8)] {
            if side & bit != 0 {
                let e = index[k].entry(key.clone()).or_insert(entry);
                // a side's own gates first, then the shallowest, then the lowest number
                if (entry.0, entry.1, entry.2.abs()) < (e.0, e.1, e.2.abs()) {
                    *e = entry;
                }
            }
        }
    }
    let mut pairs: Vec<Pair> = Vec::new();
    for (name, w) in row_values(func, &s) {
        if w.iter().all(|&x| x == 0) || w.iter().all(|&x| x == u64::MAX) {
            continue; // constant on the samples: no candidate
        }
        let (key, neg) = canonical(&w);
        if by_shared.contains(&key) {
            continue; // a gate both sides share computes it: nothing to prove
        }
        let (Some(ea), Some(eb)) = (index[0].get(&key), index[1].get(&key)) else { continue };
        let (x, y) = if neg { (-ea.2, -eb.2) } else { (ea.2, eb.2) };
        pairs.push(Pair { name, x, y });
    }
    Ok(pairs)
}

// ---------------------------------------------------------------------------
// the chain
// ---------------------------------------------------------------------------

/// The circuit as the sub-calls see it, renamed once: every variable the
/// sub-calls use numbered 1..k in order of first use, so each sub-solver's
/// tables are the circuit's size whatever the formula's numbers are (a
/// stray unit on a high variable would size every one of them).
struct Import {
    /// the circuit's clauses without the root's units, renamed, each ended by 0
    lits: Vec<i32>,
    dense: Vec<i32>,
    back: Vec<i32>,
}

impl Import {
    fn new(f: &Formula, net: &Net) -> Import {
        let mut dense = vec![0i32; net.nv];
        let mut back = vec![0i32];
        let mut lits: Vec<i32> = Vec::with_capacity(f.lits.len() + f.len());
        for i in 0..f.len() {
            if f.taut[i] || net.root_unit[i] {
                continue;
            }
            for &l in f.clause(i) {
                lits.push(Import::name(&mut dense, &mut back, l));
            }
            lits.push(0);
        }
        Import { lits, dense, back }
    }
    fn name(dense: &mut [i32], back: &mut Vec<i32>, l: i32) -> i32 {
        let v = l.unsigned_abs() as usize;
        if dense[v] == 0 {
            back.push(v as i32);
            dense[v] = back.len() as i32 - 1;
        }
        if l < 0 {
            -dense[v]
        } else {
            dense[v]
        }
    }
    /// A literal of the circuit in the sub-calls' numbers (every gate and
    /// input the pairs name occurs in the circuit).
    fn to_dense(&self, l: i32) -> i32 {
        let d = self.dense[l.unsigned_abs() as usize];
        debug_assert!(d != 0);
        if l < 0 {
            -d
        } else {
            d
        }
    }
    fn to_formula(&self, l: i32) -> i32 {
        let v = self.back[l.unsigned_abs() as usize];
        if l < 0 {
            -v
        } else {
            v
        }
    }
}

enum Verdict {
    /// The sub-call's clauses, each implied by unit propagation from the
    /// circuit, the proven pairs, "x and y differ" and the ones before it;
    /// the last one is the empty clause (only with `capture`).
    Refuted(Vec<Vec<i32>>),
    /// The inputs a model sets true.
    Sat(Vec<i32>),
    Unknown,
}

/// A fresh solver for the chain: the plain search (no pre- or inprocessing),
/// no variable addition, the structure passes and the engines off, silent.
fn new_sub() -> Box<crate::internal::Solver> {
    let mut sub = Box::new(crate::internal::init());
    crate::config::set_configuration(&mut sub.options, "plain");
    for (name, value) in [
        ("quiet", 1),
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
        // the cutting-planes pass and the input enumeration (on by default
        // since 2026-12-11) are steps of the main run's stage
        ("structplanes", 0),
        ("structenum", 0),
        ("structenumwide", 0),
        ("gausssubsumed", 0),
        ("structparts", 0),
        ("structweigh", 0),
        ("structdouble", 0),
        ("structmatchtight", 0),
        ("structmatchlift", 0),
        ("structcancel", 0),
        ("structexclclique", 0),
        ("structarith", 0),
        ("structsort", 0),
        ("structdiv", 0),
        ("gauss", 0),
        ("card", 0),
        ("freewalk", 0),
        ("ctlsplit", 0),
    ] {
        crate::internal::set_option(&mut sub, name, value);
    }
    sub
}

#[allow(clippy::too_many_arguments)]
fn sub_refute(imp: &Import, net: &Net, eqs: &[[i32; 2]], x: i32, y: i32, capture: bool, ticks: u64, work: &mut u64, stop: &AtomicBool) -> Verdict {
    if ticks == 0 || stop.load(Ordering::Relaxed) {
        return Verdict::Unknown;
    }
    // Not in kissat (src/room.rs): no helper solver without room for it
    if !crate::room::helper(imp.lits.len() as u64, imp.lits.len() as u64) {
        return Verdict::Unknown;
    }
    let mut sub = new_sub();
    crate::internal::set_conflict_limit(&mut sub, PAIR_CONFLICTS);
    crate::internal::set_ticks_limit(&mut sub, ticks);
    if capture {
        crate::proof::init_captured_proof(&mut sub);
    }
    // (the parent's alarm stops it; its work reaches the parent's tick
    // counter as it goes)
    sub.parent_stop = stop as *const AtomicBool as usize;
    sub.parent_ticks_base = *work;
    sub.parent_ticks = work as *mut u64 as usize;
    for (i, &l) in imp.lits.iter().enumerate() {
        if i % 65536 == 0 && stop.load(Ordering::Relaxed) {
            crate::internal::release(*sub);
            return Verdict::Unknown;
        }
        crate::internal::add(&mut sub, l);
    }
    for e in eqs {
        for &l in e {
            crate::internal::add(&mut sub, imp.to_dense(l));
        }
        crate::internal::add(&mut sub, 0);
    }
    for c in [[x, y], [-x, -y]] {
        for &l in &c {
            crate::internal::add(&mut sub, imp.to_dense(l));
        }
        crate::internal::add(&mut sub, 0);
    }
    let res = crate::internal::solve(&mut sub);
    *work = sub.parent_ticks_base.saturating_add(sub.statistics.work_clock());
    if debug() && sub.statistics.conflicts >= 20_000 {
        eprintln!("structdiv: a sub-call of {} conflicts, work {}K, result {}", sub.statistics.conflicts, sub.statistics.work_clock() / 1000, res);
    }
    let verdict = match res {
        20 => {
            let mut steps: Vec<Vec<i32>> = Vec::new();
            if capture {
                for c in crate::proof::take_captured_proof(&mut sub) {
                    if !c.is_empty() {
                        *work += c.len() as u64 + 1;
                        steps.push(c.iter().map(|&l| imp.to_formula(l)).collect());
                    }
                }
                steps.push(Vec::new());
            }
            Verdict::Refuted(steps)
        }
        10 => {
            let mut on: Vec<i32> = Vec::new();
            for &v in &net.inputs {
                if imp.dense[v as usize] != 0 && crate::internal::value(&mut sub, imp.dense[v as usize]) > 0 {
                    on.push(v);
                }
            }
            Verdict::Sat(on)
        }
        _ => Verdict::Unknown,
    };
    crate::internal::release(*sub);
    verdict
}

struct Outcome {
    /// (clause, proof id) per proven pair half, in order.
    clauses: Vec<([i32; 2], u64)>,
    proven: usize,
    dropped: usize,
    by_model: usize,
    /// The one solver found the circuit without its root unsatisfiable: the
    /// proof id of the empty clause (0 without a proof).
    refuted: Option<u64>,
    /// It did, and there was no room for the empty clause in the stage's
    /// list (bead 8e2): the lines were not written, and nothing is handed
    /// over.
    no_room: bool,
}

#[allow(clippy::too_many_arguments)]
fn chain(f: &Formula, net: &Net, pairs: &[Pair], mut proof: Option<&mut Writer>, next_var: &mut i32, budget: u64, work: &mut u64, stop: &AtomicBool) -> Result<Outcome, String> {
    let stopped = |w: u64| w >= budget || stop.load(Ordering::Relaxed);
    let dbg = debug();
    let mut alive = vec![true; pairs.len()];
    let mut done = vec![false; pairs.len()];
    let mut eqs: Vec<[i32; 2]> = Vec::new();
    let mut out = Outcome { clauses: Vec::new(), proven: 0, dropped: 0, by_model: 0, refuted: None, no_room: false };
    let size: u64 = f.lits.len() as u64 + f.len() as u64;
    // the renamed circuit: a visit per literal and clause, and two tables
    reserve(work, size + 2 * net.nv as u64, &stopped)?;
    let imp = Import::new(f, net);
    for i in 0..pairs.len() {
        if !alive[i] {
            continue;
        }
        // the sub-call's import of the circuit and the pairs (the budget's end
        // keeps what was proven)
        if reserve(work, size + 3 * eqs.len() as u64 + 6, &stopped).is_err() {
            break;
        }
        let (x, y) = (pairs[i].x, pairs[i].y);
        let before = *work;
        let left = budget.saturating_sub(*work);
        let verdict = sub_refute(&imp, net, &eqs, x, y, proof.is_some(), left, work, stop);
        match verdict {
            Verdict::Refuted(steps) => {
                if let Some(w) = proof.as_deref_mut() {
                    // the definition of d = x xor y, ~d by contradiction with
                    // the sub-call's clauses, then the pair's two clauses;
                    // written whole or not at all (a pbc block cannot stop
                    // halfway), so its cost is reserved first
                    let block: u64 = steps.iter().map(|c| c.len() as u64 + 1).sum::<u64>() + 32;
                    if reserve(work, block, &stopped).is_err() {
                        break;
                    }
                    *next_var += 1;
                    let d = *next_var;
                    let write = |w: &mut Writer| -> std::io::Result<(u64, u64)> {
                        w.red_const(&[-d, x, y], d, false)?;
                        w.red_const(&[-d, -x, -y], d, false)?;
                        w.red_const(&[d, -x, y], d, true)?;
                        w.red_const(&[d, x, -y], d, true)?;
                        w.pbc(&[(1, -d)], 1, &steps)?;
                        Ok((w.rup(&[-x, y])?, w.rup(&[x, -y])?))
                    };
                    let (id1, id2) = write(w).map_err(|e| e.to_string())?;
                    out.clauses.push(([-x, y], id1));
                    out.clauses.push(([x, -y], id2));
                } else {
                    out.clauses.push(([-x, y], 0));
                    out.clauses.push(([x, -y], 0));
                }
                eqs.push([-x, y]);
                eqs.push([x, -y]);
                done[i] = true;
                out.proven += 1;
                if dbg && (out.proven % 100 == 0 || i + 1 == pairs.len()) {
                    eprintln!("structdiv: {} pairs proven ({}), work {}K", out.proven, pairs[i].name, *work / 1000);
                }
            }
            Verdict::Sat(on) => {
                alive[i] = false;
                out.dropped += 1;
                // the model is an input on which pair i differs: simulate it,
                // and every pending pair that differs there goes too
                if reserve(work, sim_cost(net, 1) + pairs.len() as u64, &stopped).is_err() {
                    break;
                }
                let val = simulate(net, 1, &|v, w| w[0] = if on.binary_search(&v).is_ok() { 1 } else { 0 }, &mut 0);
                let lit = |l: i32| (val[net.at(l.abs())] & 1 == 1) != (l < 0);
                for j in 0..pairs.len() {
                    if alive[j] && lit(pairs[j].x) != lit(pairs[j].y) {
                        if done[j] {
                            return Err(format!("proven pair {} differs on a model", pairs[j].name));
                        }
                        alive[j] = false;
                        if j != i {
                            out.by_model += 1;
                        }
                    }
                }
                if dbg {
                    eprintln!("structdiv: {} is no equivalence (work {}K)", pairs[i].name, (*work - before) / 1000);
                }
            }
            Verdict::Unknown => {
                alive[i] = false;
                out.dropped += 1;
                if dbg {
                    eprintln!("structdiv: {}: no verdict within the limits (work {}K)", pairs[i].name, (*work - before) / 1000);
                }
                if stopped(*work) {
                    break;
                }
            }
        }
    }
    Ok(out)
}


// ---------------------------------------------------------------------------
// the chain asked of one solver (bead SAT-playground-lhf, 2026-11-18)
// ---------------------------------------------------------------------------
//
// In plain terms. The chain above starts a fresh solver for every pair and
// loads the whole circuit into it again. Here one solver is loaded once and
// asked pair after pair, under an assumption (src/assume.rs), and it keeps
// what it learned for the next pair.
//
// Every pair gets a variable d that means "the two signals differ"
// (d = x xor y, four clauses), all of them before the first question: the
// solver takes no clauses between two questions. The question for a pair is
// "assume d". When the solver refutes it, d is false from then on, and with
// d false the four clauses say x = y: so a proven pair is known to every
// later question, as the pairs added to a fresh solver are in the chain
// above. A model drops every pending pair that differs on it, as above.
//
// A small example, three pairs:
//
//                              the chain above        one solver
//   loads of the circuit       3                      1
//   pair 3 starts from         the circuit and        the same, and every
//                              "pairs 1 and 2 are     clause learned on
//                              equal"                 pairs 1 and 2
//
// The proof. A clause the solver learns follows from the circuit and the
// definitions alone, whatever was assumed at the time. So each one is a
// `rup` step at the top level of the VeriPB proof, where the chain above
// wraps a pair's clauses in a block that forgets them at its end. Later
// clauses lean on earlier ones, so they have to stay; and to keep the
// checker's set of clauses as small as the solver's, every clause the
// solver deletes is deleted in the proof too (`del id`). When the chain
// ends, the clauses still there are deleted, with the definitions of the
// pairs that were not proven: what is left is what the chain above leaves
// (per proven pair its definition, ~d and the two clauses).

/// The one solver's lines as steps of the VeriPB proof: an added line is a
/// `rup` step, a deleted line the `del` of one step with these literals.
struct Lines {
    /// sorted literals to the ids of the steps still there
    live: HashMap<Vec<i32>, Vec<u64>>,
    /// ids to delete with the next `del` line
    gone: Vec<u64>,
}

impl Lines {
    fn flush(&mut self, w: &mut Writer) -> std::io::Result<()> {
        if !self.gone.is_empty() {
            w.delete(&self.gone)?;
            self.gone.clear();
        }
        Ok(())
    }

    /// Write the steps in the solver's order. Returns the id of the empty
    /// clause when the solver derived it.
    fn write(&mut self, w: &mut Writer, imp: &Import, steps: Vec<crate::proof::Step>) -> std::io::Result<Option<u64>> {
        for step in steps {
            match step {
                crate::proof::Step::Add(c) => {
                    self.flush(w)?;
                    let mut key: Vec<i32> = c.iter().map(|&l| imp.to_formula(l)).collect();
                    let id = w.rup(&key)?;
                    if key.is_empty() {
                        return Ok(Some(id));
                    }
                    key.sort_unstable();
                    self.live.entry(key).or_default().push(id);
                }
                crate::proof::Step::Delete(c) => {
                    // a clause of the circuit or a definition is no step of
                    // ours: it stays in the proof, which only makes the
                    // checker's set larger than the solver's
                    let mut key: Vec<i32> = c.iter().map(|&l| imp.to_formula(l)).collect();
                    key.sort_unstable();
                    if let Some(ids) = self.live.get_mut(&key) {
                        if let Some(id) = ids.pop() {
                            self.gone.push(id);
                        }
                        if ids.is_empty() {
                            self.live.remove(&key);
                        }
                    }
                    if self.gone.len() >= 64 {
                        self.flush(w)?;
                    }
                }
            }
        }
        self.flush(w)?;
        Ok(None)
    }

    /// Delete every step still there (the solver is gone), lowest id first.
    fn clear(&mut self, w: &mut Writer) -> std::io::Result<()> {
        self.flush(w)?;
        let mut ids: Vec<u64> = self.live.drain().flat_map(|(_, ids)| ids).collect();
        ids.sort_unstable();
        for chunk in ids.chunks(64) {
            w.delete(chunk)?;
        }
        Ok(())
    }
}

/// What the steps of one question cost: every literal read, sorted and
/// written, and a step's deletion later on.
fn steps_cost(steps: &[crate::proof::Step]) -> u64 {
    steps
        .iter()
        .map(|s| match s {
            crate::proof::Step::Add(c) => 2 * c.len() as u64 + 3,
            crate::proof::Step::Delete(c) => c.len() as u64 + 1,
        })
        .sum()
}

/// `handed` is the stage's list of derived clauses: the chain asks it for the
/// room of the empty clause before it writes a refutation's lines.
#[allow(clippy::too_many_arguments)]
fn chain_one(f: &Formula, net: &Net, pairs: &[Pair], mut proof: Option<&mut Writer>, handed: &mut Vec<Vec<i32>>, next_var: &mut i32, budget: u64, work: &mut u64, stop: &AtomicBool) -> Result<Outcome, String> {
    let stopped = |w: u64| w >= budget || stop.load(Ordering::Relaxed);
    let dbg = debug();
    let io = |e: std::io::Error| e.to_string();
    let mut alive = vec![true; pairs.len()];
    let mut done = vec![false; pairs.len()];
    let mut out = Outcome { clauses: Vec::new(), proven: 0, dropped: 0, by_model: 0, refuted: None, no_room: false };
    let size: u64 = f.lits.len() as u64 + f.len() as u64;
    // the renamed circuit: a visit per literal and clause, and two tables
    reserve(work, size + 2 * net.nv as u64, &stopped)?;
    let mut imp = Import::new(f, net);
    // the one load: the circuit, and per pair four clauses of three
    // literals (the budget's end leaves nothing proven and nothing written)
    if reserve(work, size + 16 * pairs.len() as u64 + 6, &stopped).is_err() {
        return Ok(out);
    }
    // Not in kissat (src/room.rs): nor does the lack of room for the one
    // solver
    let entries = imp.lits.len() as u64 + 16 * pairs.len() as u64;
    if !crate::room::helper(entries, entries) {
        return Ok(out);
    }
    // pair i's d is the solver's variable dbase + i
    let dbase = imp.back.len() as i32;
    let mut defs: Vec<[u64; 4]> = Vec::new();
    if let Some(w) = proof.as_deref_mut() {
        // the definitions, four `red` steps a pair, and their deletion for a
        // pair that is not proven
        if reserve(work, 20 * pairs.len() as u64, &stopped).is_err() {
            return Ok(out);
        }
        for p in pairs {
            *next_var += 1;
            let d = *next_var;
            imp.back.push(d);
            let (x, y) = (p.x, p.y);
            defs.push([
                w.red_const(&[-d, x, y], d, false).map_err(io)?,
                w.red_const(&[-d, -x, -y], d, false).map_err(io)?,
                w.red_const(&[d, -x, y], d, true).map_err(io)?,
                w.red_const(&[d, x, -y], d, true).map_err(io)?,
            ]);
        }
    }
    let mut sub = new_sub();
    // The focused search only. The plain configuration searches in kissat's
    // stable mode only (slow restarts, scores that change slowly), which
    // suits one long question. A solver asked hundreds of short questions
    // does better when it turns to each new one quickly. Measured on the five
    // 2025 cells (2026-11-18, the pass's work against the chain above): stable
    // only 0.44 to 1.02, focused only 0.43 to 0.71, and on div_miter_lec__2
    // focused also proves the compared bit's own pair, which stable does
    // not within the conflict limit. The simplifying passes stay off: with
    // them on the work was 0.83 to 0.94.
    crate::internal::set_option(&mut sub, "stable", 0);
    if proof.is_some() {
        crate::proof::init_captured_steps(&mut sub);
    }
    // (the parent's alarm stops it; its work reaches the parent's tick
    // counter as it goes, question by question)
    sub.parent_stop = stop as *const AtomicBool as usize;
    let mut loaded = true;
    for (i, &l) in imp.lits.iter().enumerate() {
        if i % 65536 == 0 && stop.load(Ordering::Relaxed) {
            loaded = false;
            break;
        }
        crate::internal::add(&mut sub, l);
    }
    if loaded {
        for (i, p) in pairs.iter().enumerate() {
            let (x, y, d) = (imp.to_dense(p.x), imp.to_dense(p.y), dbase + i as i32);
            for c in [[-d, x, y], [-d, -x, -y], [d, -x, y], [d, x, -y]] {
                for l in c {
                    crate::internal::add(&mut sub, l);
                }
                crate::internal::add(&mut sub, 0);
            }
        }
        // what the unit clauses set off while they were added is on the
        // solver's clock already: charged here, once
        *work = work.saturating_add(sub.statistics.work_clock());
    }
    let mut lines = Lines { live: HashMap::default(), gone: Vec::new() };
    let mut i = 0;
    while loaded && i < pairs.len() {
        let at = i;
        i += 1;
        if !alive[at] {
            continue;
        }
        if reserve(work, 8, &stopped).is_err() {
            break;
        }
        let (x, y) = (pairs[at].x, pairs[at].y);
        let before = *work;
        if crate::assume::assume(&mut sub, dbase + at as i32).is_err() {
            crate::assume::forget(&mut sub);
            crate::internal::release(*sub);
            return Err(format!("pair {} cannot be assumed", pairs[at].name));
        }
        crate::assume::limit(&mut sub, Some(PAIR_CONFLICTS as u64), Some(budget.saturating_sub(*work)));
        let clock = sub.statistics.work_clock();
        sub.parent_ticks_base = before.saturating_sub(clock);
        sub.parent_ticks = work as *mut u64 as usize;
        let res = crate::assume::solve(&mut sub);
        sub.parent_ticks = 0;
        let used = sub.statistics.work_clock().saturating_sub(clock);
        *work = before.saturating_add(used);
        if dbg && used >= 100_000_000 {
            eprintln!("structdiv: {}: a question of work {}K, result {}", pairs[at].name, used / 1000, res);
        }
        // a refutation: the room for the empty clause and, with a proof, its
        // kept line, before the lines that end in it are written (bead 8e2);
        // without it the chain ends here, and nothing is handed over
        if res == 20 && sub.inconsistent && !crate::structure::room_for(handed, proof.as_deref_mut(), 1) {
            out.no_room = true;
            break;
        }
        // what the solver learned on this question stays in it whatever the
        // answer, so its lines go into the proof whatever the answer; they
        // are written whole or the chain ends here
        let mut empty: Option<u64> = None;
        if let Some(w) = proof.as_deref_mut() {
            let steps = crate::proof::drain_captured_steps(&mut sub);
            if reserve(work, steps_cost(&steps), &stopped).is_err() {
                break;
            }
            empty = lines.write(w, &imp, steps).map_err(io)?;
        }
        if res == 20 && sub.inconsistent {
            // the circuit without its root is unsatisfiable by itself, so
            // the formula is: nothing is left to prove pair by pair
            if proof.is_some() && empty.is_none() {
                crate::internal::release(*sub);
                return Err("the solver is inconsistent and its proof has no empty clause".into());
            }
            out.refuted = Some(empty.unwrap_or(0));
            break;
        }
        match res {
            20 => {
                if !crate::assume::failed(&sub, 0) {
                    crate::internal::release(*sub);
                    return Err(format!("pair {} refuted without its assumption", pairs[at].name));
                }
                if let Some(w) = proof.as_deref_mut() {
                    // d is false in the solver for good: ~d by `rup`, then
                    // the pair's two clauses from d's definition
                    if reserve(work, 16, &stopped).is_err() {
                        break;
                    }
                    let d = imp.back[(dbase + at as i32) as usize];
                    w.rup(&[-d]).map_err(io)?;
                    let id1 = w.rup(&[-x, y]).map_err(io)?;
                    let id2 = w.rup(&[x, -y]).map_err(io)?;
                    out.clauses.push(([-x, y], id1));
                    out.clauses.push(([x, -y], id2));
                } else {
                    out.clauses.push(([-x, y], 0));
                    out.clauses.push(([x, -y], 0));
                }
                done[at] = true;
                out.proven += 1;
                if dbg && (out.proven % 100 == 0 || at + 1 == pairs.len()) {
                    eprintln!("structdiv: {} pairs proven ({}), work {}K", out.proven, pairs[at].name, *work / 1000);
                }
            }
            10 => {
                alive[at] = false;
                out.dropped += 1;
                // the model is an input on which pair `at` differs: simulate
                // it, and every pending pair that differs there goes too
                if reserve(work, sim_cost(net, 1) + pairs.len() as u64 + net.inputs.len() as u64, &stopped).is_err() {
                    break;
                }
                let mut on: Vec<i32> = Vec::new();
                for &v in &net.inputs {
                    if imp.dense[v as usize] != 0 && crate::internal::value(&mut sub, imp.dense[v as usize]) > 0 {
                        on.push(v);
                    }
                }
                let val = simulate(net, 1, &|v, w| w[0] = if on.binary_search(&v).is_ok() { 1 } else { 0 }, &mut 0);
                let lit = |l: i32| (val[net.at(l.abs())] & 1 == 1) != (l < 0);
                let mut wrong: Option<usize> = None;
                for j in 0..pairs.len() {
                    if alive[j] && lit(pairs[j].x) != lit(pairs[j].y) {
                        if done[j] {
                            wrong = Some(j);
                            break;
                        }
                        alive[j] = false;
                        if j != at {
                            out.by_model += 1;
                        }
                    }
                }
                if let Some(j) = wrong {
                    crate::internal::release(*sub);
                    return Err(format!("proven pair {} differs on a model", pairs[j].name));
                }
                if dbg {
                    eprintln!("structdiv: {} is no equivalence (work {}K)", pairs[at].name, (*work - before) / 1000);
                }
            }
            _ => {
                alive[at] = false;
                out.dropped += 1;
                if dbg {
                    eprintln!("structdiv: {}: no verdict within the limits (work {}K)", pairs[at].name, (*work - before) / 1000);
                }
                if stopped(*work) {
                    break;
                }
            }
        }
    }
    crate::internal::release(*sub);
    if let Some(w) = proof.as_deref_mut() {
        if out.refuted.is_none() {
            // the solver is gone, and so are its lines and the definitions
            // no proven pair uses (paid for when they were written)
            lines.clear(w).map_err(io)?;
            for (j, ids) in defs.iter().enumerate() {
                if !done[j] {
                    w.delete(ids).map_err(io)?;
                }
            }
        }
    }
    Ok(out)
}

/// `one`: the chain is asked of one solver (`--structdivassume`), not of a
/// fresh solver per pair.
#[allow(clippy::too_many_arguments)]
pub fn run(f: &Formula, derived: &mut Derived, budget: u64, _hard: u64, work: &mut u64, stop: &AtomicBool, one: bool) {
    let stopped = |w: u64| w >= budget || stop.load(Ordering::Relaxed);
    if stopped(*work) || f.vars > MAX_VARS || derived.refuted {
        return;
    }
    let start = *work;
    let dbg = debug();
    let net = match read_net(f, work, &stopped) {
        Ok(n) => n,
        Err(why) => {
            if dbg {
                eprintln!("structdiv: {}", why);
            }
            return;
        }
    };
    let mut rng = Rng(0x5eed_d1f5);
    let (func, negated) = match recognize(&net, &mut rng, work, &stopped) {
        Ok(r) => r,
        Err(why) => {
            if dbg {
                eprintln!("structdiv: {}", why);
            }
            return;
        }
    };
    let what = match &func {
        Func::Div { width, k, .. } => format!("quotient bit {} of a {}/{} divider", k, width, width),
        Func::Sqrt { n, .. } => format!("the low root bit of a {}-bit square root", n),
    };
    let pairs = match candidates(&net, &func, &mut rng, work, &stopped) {
        Ok(p) => p,
        Err(why) => {
            if dbg {
                eprintln!("structdiv: {}: {}", what, why);
            }
            return;
        }
    };
    if dbg {
        eprintln!("structdiv: {}{}, {} inputs, {} gates, {} pairs", what, if negated { " (negated)" } else { "" }, net.inputs.len(), net.order.len(), pairs.len());
    }
    if pairs.is_empty() {
        return;
    }
    // the fresh variables (one d per pair) come after every number used so
    // far, and the counter goes back to `derived` on every path: a later
    // pass must not reuse a number this pass's proof holds
    let mut next_var: i32 = derived.last_var.max(f.vars);
    let outcome = if one {
        chain_one(f, &net, &pairs, derived.proof.as_mut(), &mut derived.clauses, &mut next_var, budget, work, stop)
    } else {
        chain(f, &net, &pairs, derived.proof.as_mut(), &mut next_var, budget, work, stop)
    };
    derived.last_var = next_var;
    let o = match outcome {
        Ok(o) => o,
        Err(why) => {
            if dbg {
                eprintln!("structdiv: the chain stopped: {}", why);
            }
            return;
        }
    };
    if o.no_room {
        // (the proven pairs are not handed over either: their room is what
        // was refused)
        derived.notes.push(format!("div/sqrt: {}, no-room for the empty clause of a refutation, nothing handed over", what));
        return;
    }
    if let Some(id) = o.refuted {
        // the circuit without its root has no model, so the formula has none
        derived.add(&[], id);
        derived.notes.push(format!(
            "div/sqrt: {}, the circuit without its root is unsatisfiable (asked of one solver), work {}K",
            what,
            (*work - start) / 1000
        ));
        return;
    }
    for (c, id) in &o.clauses {
        derived.add(c, *id);
    }
    derived.notes.push(format!(
        "div/sqrt: {}, {} of {} row pairs proven equal ({} dropped by a check, {} by a model){}, work {}K",
        what,
        o.proven,
        pairs.len(),
        o.dropped,
        o.by_model,
        if one { ", asked of one solver" } else { "" },
        (*work - start) / 1000
    ));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structure::testing::{assert_no_empty_clause_without_its_room, fixture};

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: a 6 by 6 divider whose clauses contradict each other
        // without the miter's root (the toy of tests/structdiv.rs,
        // `the_unit_test_fixture_is_the_toy`): the one solver refutes the
        // circuit, and the room for the empty clause and its kept line is
        // asked before the lines that end in it
        let f = fixture("divider_toy_6_2_constants.cnf");
        let stop = AtomicBool::new(false);
        assert_no_empty_clause_without_its_room(&f, "structdiv", Some("no-room for the empty clause of a refutation, nothing handed over"), &|d| {
            let mut work = 0u64;
            run(&f, d, u64::MAX, u64::MAX, &mut work, &stop, true);
        });
    }
}
