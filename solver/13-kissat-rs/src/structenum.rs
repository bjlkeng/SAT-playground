//! Not in kissat. The input-enumeration step (bead SAT-playground-d96.31.6,
//! option `structenum`, off by default): a formula that is a circuit with
//! few free inputs is answered by trying every input value, 64 at a time.
//!
//! Some formulas are a circuit: every variable but k "inputs" is the output
//! of a small gate over variables that come before it, and unit clauses fix
//! some outputs (a cipher with a known plaintext and ciphertext and a key
//! of 32 bits, say). A value for the k inputs then fixes every other
//! variable, so the models are the input values whose evaluation agrees
//! with the rest of the formula. Clause learning rules out a few input
//! values a conflict; evaluating the gates on machine words tries 64 input
//! values with one operation a gate (bit-parallel simulation), and 2^32
//! values are a matter of seconds.
//!
//! What it does:
//! 1. **Reads gates by meaning, not by shape** (`read`). The clauses over a
//!    set T of at most six variables (every clause whose variables all lie
//!    in T) allow some of the 2^|T| value combinations. A variable v of T is
//!    *determined* in that group when no combination of the other variables
//!    allows both values of v: then v is a function of the others where
//!    that combination is allowed at all. An AND gate, an XOR, an equality,
//!    a majority, a multiplexer are all read this way, in every direction
//!    that is a function (an XOR in all of them).
//! 2. **Finds a cut** (`plan`): unit clauses give constants; a variable
//!    follows when a group determines it and the group's other variables
//!    are known; when nothing follows, an unknown variable becomes an
//!    input. The inputs are the cut. Every clause that is not part of a
//!    group used as a definition is a *check*.
//! 3. **Enumerates** (`run`): for each word of 64 input values, the
//!    definitions in order, each check as soon as its variables are
//!    computed, and the word is dropped when no value of it survives. The
//!    first surviving value is expanded to a full assignment and **checked
//!    against every clause of the formula** before it is called a model.
//!
//! Soundness: the step only ever reports a model, and a model is reported
//! only after that check, so a gate read wrongly can cost time and nothing
//! else. When no input value survives the step says nothing: 2^k failed
//! evaluations are an answer no proof checker can follow.
//!
//! When it runs: the reading and the cut are made in the structure pass
//! (cheap: linear in the formula). The enumeration itself can cost as much
//! as a minute, and on a formula without a model that is lost. So it is
//! not run at once: it runs when the search has done as much work as the
//! enumeration is estimated to cost (`due`). A formula the search answers
//! sooner never pays for it; a formula the search does not answer pays at
//! most twice the cheaper of the two.

use crate::structure::Formula;
use std::sync::atomic::AtomicBool;

/// The most variables of a group read as a relation.
const MAX_T: usize = 6;
/// Operations on words that count as one tick of the work clock.
pub const OPS_PER_TICK: u64 = 64;

const PAT: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

/// The clauses over a set of at most six variables.
struct Group {
    /// The variables, ascending.
    vars: Vec<u32>,
    /// Bit a is set when value combination a (bit i of a: the value of
    /// vars[i]) falsifies none of the group's clauses.
    allowed: u64,
    /// Bit i: vars[i] is determined by the others.
    determined: u8,
}

/// The clauses of 2 to MAX_T variables, filed under their variable set.
type BySet = std::collections::HashMap<Key, Vec<u32>>;

/// One step of the evaluation.
enum Op {
    /// A variable fixed by a unit clause.
    Const { var: u32, value: bool },
    /// Input number `k`.
    Input { var: u32, k: u32 },
    /// var = lit.
    Copy { var: u32, lit: i32 },
    /// var = (a AND b) XOR neg, over literals.
    And { var: u32, a: i32, b: i32, neg: bool },
    /// var = a XOR b XOR neg, over variables.
    Xor2 { var: u32, a: u32, b: u32, neg: bool },
    /// var = a XOR b XOR c XOR neg, over variables.
    Xor3 { var: u32, a: u32, b: u32, c: u32, neg: bool },
    /// var from a table over up to five inputs: bit r of `truth` is the value
    /// for input combination r, bit r of `none` says no value is allowed
    /// there (the lane is dropped).
    Table { var: u32, ins: [u32; 5], n: u8, truth: u32, none: u32 },
    /// A clause that has to hold: literals `lits[start..end]`.
    Check { start: u32, end: u32 },
}

/// What the structure pass leaves for the search: the program and its cost.
pub struct Plan {
    ops: Vec<Op>,
    lits: Vec<i32>,
    /// The inputs, the first six varied inside a word.
    pub inputs: Vec<u32>,
    vars: usize,
    /// The formula as parsed (every clause ended by 0), for the check of a
    /// model.
    original: Vec<i32>,
    /// Word operations of one whole enumeration, at most.
    pub cost: u64,
    /// Word operations of one batch of 512 input values, at most.
    batch_ops: u64,
    /// The next word to try, so a limit can interrupt it.
    next_word: u64,
    pub done: bool,
}

#[derive(Default)]
pub struct State {
    pub plan: Option<Box<Plan>>,
    /// The search work at which the enumeration runs.
    pub due_at: u64,
    pub status: &'static str,
    pub words: u64,
    pub ops: u64,
    pub ticks: u64,
}

#[inline]
fn var_of(l: i32) -> u32 {
    l.unsigned_abs()
}

/// The reading's work: the solver's tick counter (so that a signal reports
/// what was done), the count it may reach, and the solver's termination
/// flag (a time limit or a signal).
struct Meter<'a> {
    work: &'a mut u64,
    limit: u64,
    stop: &'a AtomicBool,
}

impl Meter<'_> {
    /// Pay for `n` units of work: false, with nothing charged, when the
    /// limit does not cover them or the run is being ended. Every piece is
    /// paid before it is done, so the reading never goes past its limit and
    /// ends at the next piece after a termination request.
    #[inline]
    fn pay(&mut self, n: u64) -> bool {
        if self.stop.load(std::sync::atomic::Ordering::Relaxed) {
            return false;
        }
        match self.work.checked_add(n) {
            Some(w) if w <= self.limit => {
                *self.work = w;
                true
            }
            _ => false,
        }
    }
}

/// A variable set of at most MAX_T variables, ascending, padded with 0.
type Key = ([u32; MAX_T], u8);

fn key_of(vars: &[u32]) -> Key {
    let mut k = [0u32; MAX_T];
    k[..vars.len()].copy_from_slice(vars);
    (k, vars.len() as u8)
}

/// The groups of the formula. The clauses of 2 to MAX_T variables are
/// filed under their variable set; a group is made for every such set of
/// three or more variables, for every pair with two clauses (an equality),
/// and for the union of two three-variable clauses that share two
/// variables (a majority or a multiplexer: clauses of three literals over
/// four variables). A group's clauses are those of every subset of its
/// variables, found by looking each subset up, so the work does not grow
/// with how often a variable occurs. Only groups that determine a variable
/// are kept. `Err("limit")` when the work limit does not cover the next
/// piece, `Err("units")` on two unit clauses that contradict each other.
fn read(f: &Formula, meter: &mut Meter) -> Result<(Vec<Group>, Vec<i8>, BySet), &'static str> {
    let n = f.vars.max(0) as usize;
    let mut unit: Vec<i8> = vec![0; n + 1];
    let m = f.len();
    let mut by_set: BySet = std::collections::HashMap::new();
    let mut pairs: std::collections::HashMap<(u32, u32), Vec<u32>> = std::collections::HashMap::new();
    let mut vars: Vec<u32> = Vec::with_capacity(MAX_T);
    for i in 0..m {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        // filing a clause under its variable set is a hash-table insert: a
        // few hundred nanoseconds, where a tick of the search is about fifty
        if !meter.pay(if c.len() >= 2 && c.len() <= MAX_T { 9 } else { 1 }) {
            return Err("limit");
        }
        if c.len() == 1 {
            let v = var_of(c[0]) as usize;
            let want = if c[0] > 0 { 1 } else { -1 };
            if unit[v] != 0 && unit[v] != want {
                return Err("units");
            }
            unit[v] = want;
            continue;
        }
        if c.len() > MAX_T {
            continue;
        }
        vars.clear();
        vars.extend(c.iter().map(|&l| var_of(l)));
        vars.sort_unstable();
        vars.dedup();
        if vars.len() != c.len() {
            continue;
        }
        if vars.len() == 3 {
            for (x, y, z) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
                let third = pairs.entry((vars[x], vars[y])).or_default();
                if third.len() < 8 && !third.contains(&vars[z]) {
                    third.push(vars[z]);
                }
            }
        }
        by_set.entry(key_of(&vars)).or_default().push(i as u32);
    }
    // the sets to look at (listing and sorting them is one piece)
    let pair_seeds: u64 = pairs.values().map(|t| (t.len() * t.len()) as u64).sum();
    if !meter.pay(5 * by_set.len() as u64 + 5 * pair_seeds + 1) {
        return Err("limit");
    }
    let mut seeds: Vec<Key> = Vec::new();
    for (key, clauses) in &by_set {
        if key.1 >= 3 || clauses.len() >= 2 {
            seeds.push(*key);
        }
    }
    for (&(a, b), thirds) in &pairs {
        for i in 0..thirds.len() {
            for j in i + 1..thirds.len() {
                let mut v = [a, b, thirds[i], thirds[j]];
                v.sort_unstable();
                let key = key_of(&v);
                if !by_set.contains_key(&key) {
                    seeds.push(key);
                }
            }
        }
    }
    drop(pairs);
    // an order that does not depend on the hash maps': largest first
    seeds.sort_unstable_by(|x, y| y.1.cmp(&x.1).then_with(|| x.0.cmp(&y.0)));
    seeds.dedup();
    let mut groups: Vec<Group> = Vec::new();
    let mut sub = [0u32; MAX_T];
    for key in seeds.iter() {
        let t = key.1 as usize;
        // the look-ups of the group's subsets, and the check of what it
        // determines
        if !meter.pay(2 * (1u64 << t) + 8) {
            return Err("limit");
        }
        let tv = &key.0[..t];
        let mut allowed: u64 = if t == 6 { u64::MAX } else { (1u64 << (1 << t)) - 1 };
        // every subset of two or more of the group's variables (the group
        // keeps no list of its clauses: a clause lies in many groups, and
        // such lists outgrow the formula)
        for mask in 1u32..(1u32 << t) {
            if mask.count_ones() < 2 {
                continue;
            }
            let mut k = 0;
            for (j, &v) in tv.iter().enumerate() {
                if mask >> j & 1 == 1 {
                    sub[k] = v;
                    k += 1;
                }
            }
            let Some(list) = by_set.get(&key_of(&sub[..k])) else {
                continue;
            };
            if !meter.pay(list.len() as u64 * (2 + (1u64 << t) / 8)) {
                return Err("limit");
            }
            for &ci in list {
                let d = f.clause(ci as usize);
                // the combinations that falsify d: its literals all false
                let (mut fixed, mut value) = (0u32, 0u32);
                for &l in d {
                    let s = tv.iter().position(|&v| v == var_of(l)).unwrap() as u32;
                    fixed |= 1 << s;
                    if l < 0 {
                        value |= 1 << s;
                    }
                }
                for a in 0..(1u32 << t) {
                    if a & fixed == value {
                        allowed &= !(1u64 << a);
                    }
                }
            }
        }
        // determined: no combination of the others allows both values, and
        // some combination allows one
        let mut determined = 0u8;
        for i in 0..t {
            let bit = 1u32 << i;
            let mut both = false;
            let mut any = false;
            for a in 0..(1u32 << t) {
                if a & bit != 0 {
                    continue;
                }
                let lo = allowed >> a & 1;
                let hi = allowed >> (a | bit) & 1;
                if lo == 1 && hi == 1 {
                    both = true;
                    break;
                }
                any |= lo == 1 || hi == 1;
            }
            if !both && any {
                determined |= 1 << i;
            }
        }
        if determined != 0 {
            groups.push(Group { vars: tv.to_vec(), allowed, determined });
        }
    }
    Ok((groups, unit, by_set))
}

/// A cheap look before the reading: is the formula a circuit at all? For a
/// sample of the variables, could any group of clauses determine the
/// variable? One that occurs in no clause of at most MAX_T variables, or
/// whose clauses allow both of its values for some combination of the
/// others in every candidate set, has to be an input. More such variables
/// in the sample than `max_bits`: the formula is declined here, for the
/// cost of one pass over it. (Only the clauses that hold the variable are
/// looked at, so a variable can be called an input here that the reading
/// would see determined through another clause; the sample has to hold
/// more than `max_bits` of them for that to matter.)
fn screen(f: &Formula, max_bits: u32, meter: &mut Meter) -> Result<bool, ()> {
    let n = f.vars.max(0) as usize;
    let m = f.len();
    // the occurrence lists are one piece: built only when the limit covers
    // them, and not charged otherwise
    if !meter.pay(f.lits.len() as u64 / 2 + n as u64 / 4 + 1) {
        return Err(());
    }
    let mut unit: Vec<bool> = vec![false; n + 1];
    let mut used: Vec<bool> = vec![false; n + 1];
    let mut start: Vec<u32> = vec![0; n + 2];
    for i in 0..m {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if c.len() == 1 {
            unit[var_of(c[0]) as usize] = true;
        }
        for &l in c {
            used[var_of(l) as usize] = true;
            if c.len() >= 2 && c.len() <= MAX_T {
                start[var_of(l) as usize + 1] += 1;
            }
        }
    }
    for v in 1..start.len() {
        start[v] += start[v - 1];
    }
    let mut occ: Vec<u32> = vec![0; start[n + 1] as usize];
    let mut fill = start.clone();
    for i in 0..m {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        if c.len() >= 2 && c.len() <= MAX_T {
            for &l in c {
                let v = var_of(l) as usize;
                occ[fill[v] as usize] = i as u32;
                fill[v] += 1;
            }
        }
    }
    drop(fill);
    let candidates: Vec<u32> = (1..=n as u32).filter(|&v| used[v as usize] && !unit[v as usize]).collect();
    if candidates.len() as u32 <= max_bits {
        return Ok(true);
    }
    let stride = (candidates.len() / 4096).max(1);
    let mut inputs = 0u32;
    let mut sets: Vec<Vec<u32>> = Vec::new();
    for &v in candidates.iter().step_by(stride) {
        let list = &occ[start[v as usize] as usize..start[v as usize + 1] as usize];
        // the variable's candidate sets, and each of them against its clauses
        let n_list = list.len() as u64;
        let cost = 1 + n_list + if list.len() <= 64 { n_list * n_list / 2 + n_list * (n_list + 2) * 9 } else { 0 };
        if !meter.pay(cost) {
            return Err(());
        }
        if list.is_empty() {
            inputs += 1;
        } else if list.len() <= 64 {
            // the candidate sets: each clause's own, and the union of two
            // three-variable clauses that share a second variable
            sets.clear();
            for &ci in list {
                let mut t: Vec<u32> = f.clause(ci as usize).iter().map(|&l| var_of(l)).collect();
                t.sort_unstable();
                t.dedup();
                sets.push(t);
            }
            let k = sets.len();
            for a in 0..k {
                for b in a + 1..k {
                    if sets[a].len() == 3 && sets[b].len() == 3 {
                        let mut u = sets[a].clone();
                        u.extend_from_slice(&sets[b]);
                        u.sort_unstable();
                        u.dedup();
                        if u.len() == 4 {
                            sets.push(u);
                        }
                    }
                }
            }
            sets.sort_unstable();
            sets.dedup();
            let mut determined = false;
            for t in &sets {
                let Some(pos) = t.iter().position(|&x| x == v) else { continue };
                let tn = t.len();
                let mut allowed: u64 = if tn == 6 { u64::MAX } else { (1u64 << (1 << tn)) - 1 };
                for &ci in list {
                    let d = f.clause(ci as usize);
                    let (mut fixed, mut value) = (0u32, 0u32);
                    let mut inside = true;
                    for &l in d {
                        match t.iter().position(|&x| x == var_of(l)) {
                            Some(sl) => {
                                fixed |= 1 << sl;
                                if l < 0 {
                                    value |= 1 << sl;
                                }
                            }
                            None => {
                                inside = false;
                                break;
                            }
                        }
                    }
                    if !inside {
                        continue;
                    }
                    for a in 0..(1u32 << tn) {
                        if a & fixed == value {
                            allowed &= !(1u64 << a);
                        }
                    }
                }
                let bit = 1u32 << pos;
                let both = (0..(1u32 << tn)).any(|a| a & bit == 0 && allowed >> a & 1 == 1 && allowed >> (a | bit) & 1 == 1);
                if !both {
                    determined = true;
                    break;
                }
            }
            if !determined {
                inputs += 1;
            }
        }
        if inputs > max_bits {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The definition of a determined variable as a table over the group's
/// other variables: (inputs, truth, none).
fn table_of(g: &Group, i: usize) -> (Vec<u32>, u32, u32) {
    let t = g.vars.len();
    let ins: Vec<u32> = (0..t).filter(|&j| j != i).map(|j| g.vars[j]).collect();
    let (mut truth, mut none) = (0u32, 0u32);
    for r in 0..(1u32 << (t - 1)) {
        // spread the row over the group's positions, skipping i
        let mut a = 0u32;
        let mut k = 0;
        for j in 0..t {
            if j == i {
                continue;
            }
            a |= (r >> k & 1) << j;
            k += 1;
        }
        let lo = g.allowed >> a & 1;
        let hi = g.allowed >> (a | 1 << i) & 1;
        if hi == 1 {
            truth |= 1 << r;
        } else if lo == 0 {
            none |= 1 << r;
        }
    }
    (ins, truth, none)
}

/// The cheapest operation that computes the table.
fn op_of(var: u32, ins: &[u32], truth: u32, none: u32) -> Op {
    let n = ins.len();
    let rows = 1u32 << n;
    let full = if rows == 32 { u32::MAX } else { (1u32 << rows) - 1 };
    let general = || {
        let mut a = [0u32; 5];
        a[..n].copy_from_slice(ins);
        Op::Table { var, ins: a, n: n as u8, truth, none }
    };
    if none != 0 {
        return general();
    }
    match n {
        1 => match truth & 0b11 {
            0b10 => Op::Copy { var, lit: ins[0] as i32 },
            0b01 => Op::Copy { var, lit: -(ins[0] as i32) },
            // the same value whatever the input: (x v y) and (-x v y) fix y
            0b11 => Op::Const { var, value: true },
            _ => Op::Const { var, value: false },
        },
        2 => {
            let t = truth & full;
            // one row true: an AND of literals; one row false: its negation
            for (pattern, neg) in [(t, false), (!t & full, true)] {
                if pattern.count_ones() == 1 {
                    let r = pattern.trailing_zeros();
                    let a = if r & 1 != 0 { ins[0] as i32 } else { -(ins[0] as i32) };
                    let b = if r & 2 != 0 { ins[1] as i32 } else { -(ins[1] as i32) };
                    return Op::And { var, a, b, neg };
                }
            }
            if t == 0b0110 {
                Op::Xor2 { var, a: ins[0], b: ins[1], neg: false }
            } else if t == 0b1001 {
                Op::Xor2 { var, a: ins[0], b: ins[1], neg: true }
            } else {
                general()
            }
        }
        3 => {
            let t = truth & full;
            if t == 0b1001_0110 {
                Op::Xor3 { var, a: ins[0], b: ins[1], c: ins[2], neg: false }
            } else if t == 0b0110_1001 {
                Op::Xor3 { var, a: ins[0], b: ins[1], c: ins[2], neg: true }
            } else {
                general()
            }
        }
        _ => general(),
    }
}

/// The cut and the program. `None`: no circuit with a cut of at most
/// `max_bits` inputs, or the work limit.
pub fn plan(f: &Formula, original: &[i32], max_bits: u32, limit: u64, work: &mut u64, stop: &AtomicBool) -> Result<Plan, &'static str> {
    let n = f.vars.max(0) as usize;
    let mut meter = Meter { work, limit, stop };
    let m = &mut meter;
    // room for the look's tables (src/room.rs): the occurrence lists
    if crate::room::ask(4 * f.lits.len() as u64 + 16 * (n as u64 + 1)).is_err() {
        return Err("no-room");
    }
    match screen(f, max_bits, m) {
        Err(()) => return Err("limit"),
        Ok(false) => return Err("no-circuit"),
        Ok(true) => {}
    }
    // and for the reading's: the clauses filed under their variable sets, the
    // pairs of the three-variable clauses, the sets, the groups, the cut's
    // tables, and a copy of the input for the check of a model. All of them
    // grow with the formula and with nothing else.
    if crate::room::ask(64 * f.lits.len() as u64 + 512 * f.len() as u64 + 64 * (n as u64 + 1)).is_err() {
        return Err("no-room");
    }
    let (groups, unit, by_set) = read(f, m)?;
    if groups.is_empty() {
        return Err("no-gates");
    }
    // the tables of the cut are one piece too
    if !m.pay(f.lits.len() as u64 / 4 + n as u64 + groups.len() as u64 * 4) {
        return Err("limit");
    }
    // which variables occur at all (in a clause that is no tautology)
    let mut used: Vec<bool> = vec![false; n + 1];
    for i in 0..f.len() {
        if !f.taut[i] {
            for &l in f.clause(i) {
                used[var_of(l) as usize] = true;
            }
        }
    }
    let mut of_var: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    for (gi, g) in groups.iter().enumerate() {
        for &v in &g.vars {
            of_var[v as usize].push(gi as u32);
        }
    }
    let mut known: Vec<bool> = vec![false; n + 1];
    let mut left: Vec<u8> = groups.iter().map(|g| g.vars.len() as u8).collect();
    let mut defining: Vec<bool> = vec![false; groups.len()];
    let mut ops: Vec<Op> = Vec::new();
    let mut position: Vec<u32> = vec![u32::MAX; n + 1];
    let mut stack: Vec<u32> = Vec::new();
    let mut inputs: Vec<u32> = Vec::new();
    let mut order: Vec<u32> = Vec::new();
    macro_rules! learn {
        ($v:expr, $op:expr) => {{
            let v: u32 = $v;
            known[v as usize] = true;
            position[v as usize] = order.len() as u32;
            order.push(v);
            ops.push($op);
            stack.push(v);
        }};
    }
    macro_rules! close {
        () => {{
            while let Some(v) = stack.pop() {
                if !m.pay(of_var[v as usize].len() as u64) {
                    return Err("limit");
                }
                for k in 0..of_var[v as usize].len() {
                    let gi = of_var[v as usize][k] as usize;
                    left[gi] -= 1;
                    if left[gi] != 1 {
                        continue;
                    }
                    let g = &groups[gi];
                    // (a variable learned a moment ago and still on the stack
                    // has not been counted off yet: then none is unknown)
                    let Some(i) = (0..g.vars.len()).find(|&i| !known[g.vars[i] as usize]) else {
                        continue;
                    };
                    if g.determined >> i & 1 == 0 {
                        continue;
                    }
                    let (ins, truth, none) = table_of(g, i);
                    let u = g.vars[i];
                    defining[gi] = true;
                    learn!(u, op_of(u, &ins, truth, none));
                }
            }
        }};
    }
    for v in 1..=n {
        if unit[v] != 0 {
            learn!(v as u32, Op::Const { var: v as u32, value: unit[v] > 0 });
        }
    }
    close!();
    for v in 1..=n {
        if known[v] || !used[v] {
            continue;
        }
        if inputs.len() as u32 >= max_bits {
            return Err("too-many-inputs");
        }
        let k = inputs.len() as u32;
        inputs.push(v as u32);
        learn!(v as u32, Op::Input { var: v as u32, k });
        close!();
    }
    if inputs.is_empty() {
        // unit propagation over the gates fixes everything: the search does
        // that at once
        return Err("no-inputs");
    }
    // the checks: every clause of two or more literals that is in no group
    // used as a definition, and every unit clause is a constant already
    // (the checks are listed and sorted in this piece too: at most one a clause)
    if !m.pay(2 * f.len() as u64 + f.lits.len() as u64 / 4) {
        return Err("limit");
    }
    let mut covered: Vec<bool> = vec![false; f.len()];
    let mut sub = [0u32; MAX_T];
    for (gi, g) in groups.iter().enumerate() {
        if !defining[gi] {
            continue;
        }
        // the group's clauses: those filed under every subset of its variables
        let t = g.vars.len();
        if !m.pay(2 * (1u64 << t)) {
            return Err("limit");
        }
        for mask in 1u32..(1u32 << t) {
            if mask.count_ones() < 2 {
                continue;
            }
            let mut k = 0;
            for (j, &v) in g.vars.iter().enumerate() {
                if mask >> j & 1 == 1 {
                    sub[k] = v;
                    k += 1;
                }
            }
            if let Some(list) = by_set.get(&key_of(&sub[..k])) {
                if !m.pay(list.len() as u64) {
                    return Err("limit");
                }
                for &c in list {
                    covered[c as usize] = true;
                }
            }
        }
    }
    drop(by_set);
    let mut checks: Vec<(u32, u32)> = Vec::new();
    for i in 0..f.len() {
        if f.taut[i] || covered[i] || f.clause(i).len() < 2 {
            continue;
        }
        let ready = f.clause(i).iter().map(|&l| position[var_of(l) as usize]).max().unwrap();
        checks.push((ready, i as u32));
    }
    checks.sort_unstable();
    // interleave: a check right after the last of its variables
    let mut program: Vec<Op> = Vec::with_capacity(ops.len() + checks.len());
    let mut lits: Vec<i32> = Vec::new();
    let mut next = 0usize;
    // the most operations one word can take: counted as `eval_body` counts
    // them (one an operation, a table's rows, a check's literals)
    let mut cost_ops = 0u64;
    for (p, op) in ops.into_iter().enumerate() {
        cost_ops += match &op {
            Op::Table { n, .. } => 1 + (2u64 << *n),
            _ => 1,
        };
        program.push(op);
        while next < checks.len() && checks[next].0 as usize == p {
            let c = f.clause(checks[next].1 as usize);
            let start = lits.len() as u32;
            lits.extend_from_slice(c);
            cost_ops += 1 + c.len() as u64;
            program.push(Op::Check { start, end: lits.len() as u32 });
            next += 1;
        }
    }
    let words = 1u64 << (inputs.len().max(6) - 6);
    Ok(Plan {
        ops: program,
        lits,
        inputs,
        vars: n,
        original: original.to_vec(),
        cost: cost_ops.saturating_mul(words),
        batch_ops: cost_ops.saturating_mul(W as u64),
        next_word: 0,
        done: false,
    })
}

/// How many words of 64 input values one step of the evaluation handles.
const W: usize = 8;
type V = [u64; W];

#[inline(always)]
fn lit_value(val: &[V], l: i32) -> V {
    let x = unsafe { *val.get_unchecked(l.unsigned_abs() as usize) };
    if l > 0 {
        x
    } else {
        let mut y = [0u64; W];
        for i in 0..W {
            y[i] = !x[i];
        }
        y
    }
}

/// The value of an input for batch `batch` (512 input values): the first
/// six inputs vary inside a word, the next three from word to word, the
/// others with the batch number.
#[inline(always)]
fn input_value(k: u32, batch: u64) -> V {
    let mut x = [0u64; W];
    for (i, w) in x.iter_mut().enumerate() {
        *w = if k < 6 {
            PAT[k as usize]
        } else if k < 9 {
            0u64.wrapping_sub((i as u64) >> (k - 6) & 1)
        } else {
            0u64.wrapping_sub(batch >> (k - 9) & 1)
        };
    }
    x
}

/// One pass over the operations for one batch. `ok` holds the surviving
/// input values and is narrowed by every check; the pass ends early when
/// none is left. Returns the operations done.
#[inline(always)]
fn eval_body(ops: &[Op], lits: &[i32], val: &mut [V], batch: u64, ok: &mut V) -> u64 {
    let mut count = 0u64;
    for op in ops {
        count += 1;
        match *op {
            Op::Const { var, value } => val[var as usize] = [if value { u64::MAX } else { 0 }; W],
            Op::Input { var, k } => val[var as usize] = input_value(k, batch),
            Op::Copy { var, lit } => val[var as usize] = lit_value(val, lit),
            Op::And { var, a, b, neg } => {
                let (x, y) = (lit_value(val, a), lit_value(val, b));
                let flip = if neg { u64::MAX } else { 0 };
                let mut z = [0u64; W];
                for i in 0..W {
                    z[i] = (x[i] & y[i]) ^ flip;
                }
                val[var as usize] = z;
            }
            Op::Xor2 { var, a, b, neg } => {
                let (x, y) = (val[a as usize], val[b as usize]);
                let flip = if neg { u64::MAX } else { 0 };
                let mut z = [0u64; W];
                for i in 0..W {
                    z[i] = x[i] ^ y[i] ^ flip;
                }
                val[var as usize] = z;
            }
            Op::Xor3 { var, a, b, c, neg } => {
                let (x, y, u) = (val[a as usize], val[b as usize], val[c as usize]);
                let flip = if neg { u64::MAX } else { 0 };
                let mut z = [0u64; W];
                for i in 0..W {
                    z[i] = x[i] ^ y[i] ^ u[i] ^ flip;
                }
                val[var as usize] = z;
            }
            Op::Table { var, ins, n, truth, none } => {
                let (mut out, mut bad) = ([0u64; W], [0u64; W]);
                for r in 0..(1u32 << n) {
                    if truth >> r & 1 == 0 && none >> r & 1 == 0 {
                        continue;
                    }
                    let mut m = [u64::MAX; W];
                    for (j, &x) in ins[..n as usize].iter().enumerate() {
                        let x = val[x as usize];
                        let flip = if r >> j & 1 == 1 { 0 } else { u64::MAX };
                        for i in 0..W {
                            m[i] &= x[i] ^ flip;
                        }
                    }
                    if truth >> r & 1 == 1 {
                        for i in 0..W {
                            out[i] |= m[i];
                        }
                    } else {
                        for i in 0..W {
                            bad[i] |= m[i];
                        }
                    }
                }
                count += 2u64 << n;
                val[var as usize] = out;
                let mut any = 0u64;
                for i in 0..W {
                    ok[i] &= !bad[i];
                    any |= ok[i];
                }
                if any == 0 {
                    break;
                }
            }
            Op::Check { start, end } => {
                let mut sat = [0u64; W];
                for &l in &lits[start as usize..end as usize] {
                    let x = lit_value(val, l);
                    for i in 0..W {
                        sat[i] |= x[i];
                    }
                }
                count += (end - start) as u64;
                let mut any = 0u64;
                for i in 0..W {
                    ok[i] &= sat[i];
                    any |= ok[i];
                }
                if any == 0 {
                    break;
                }
            }
        }
    }
    count
}

fn eval_generic(ops: &[Op], lits: &[i32], val: &mut [V], batch: u64, ok: &mut V) -> u64 {
    eval_body(ops, lits, val, batch, ok)
}

/// The same pass compiled for AVX2 (four words to a register), used when
/// the processor has it. The solver as a whole is built for generic x86-64
/// on purpose (README, "Build"): this one loop is all bit operations on
/// whole words, where the wider registers only help.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn eval_avx2(ops: &[Op], lits: &[i32], val: &mut [V], batch: u64, ok: &mut V) -> u64 {
    eval_body(ops, lits, val, batch, ok)
}

impl Plan {
    /// Try the input values from where the last call stopped, for at most
    /// `max_ops` word operations. A model that satisfies every clause, or
    /// `None` (with `done` set when every value was tried). The work goes
    /// onto `ticks` as it is done.
    #[allow(unused_assignments)]
    pub fn run(&mut self, max_ops: u64, stop: &AtomicBool, ticks: &mut u64, spent: &mut u64, words_done: &mut u64) -> Option<Vec<bool>> {
        let k = self.inputs.len();
        let batches = 1u64 << (k.max(9) - 9);
        // with fewer than nine inputs only the first 2^k values of a batch count
        let mut first = [u64::MAX; W];
        if k < 9 {
            for (i, w) in first.iter_mut().enumerate() {
                *w = if k < 6 {
                    if i == 0 {
                        (1u64 << (1 << k)) - 1
                    } else {
                        0
                    }
                } else if (i as u64) < (1u64 << (k - 6)) {
                    u64::MAX
                } else {
                    0
                };
            }
        }
        #[cfg(target_arch = "x86_64")]
        let wide = std::is_x86_feature_detected!("avx2");
        #[cfg(not(target_arch = "x86_64"))]
        let wide = false;
        let mut ops_done = 0u64;
        // the operations already on the clock, as ticks
        let mut published = 0u64;
        macro_rules! publish {
            () => {{
                let t = ops_done / OPS_PER_TICK;
                *ticks += t - published;
                published = t;
            }};
        }
        // the table of values is a piece of work too (a word a lane for
        // every variable): made only when the allowance covers it
        let table_ops = (W * (self.vars + 1)) as u64;
        if table_ops > max_ops {
            return None;
        }
        ops_done += table_ops;
        let mut val: Vec<V> = vec![[0u64; W]; self.vars + 1];
        // what reading one surviving value out and checking it against the
        // input costs: a step for every variable and every literal
        let check_ops = (self.vars + self.original.len()) as u64;
        while self.next_word < batches {
            // a batch is evaluated only when the allowance covers all of it
            if ops_done.saturating_add(self.batch_ops) > max_ops {
                publish!();
                *spent += ops_done;
                return None;
            }
            let batch = self.next_word;
            let mut ok = first;
            let count = if wide {
                #[cfg(target_arch = "x86_64")]
                unsafe {
                    eval_avx2(&self.ops, &self.lits, &mut val, batch, &mut ok)
                }
                #[cfg(not(target_arch = "x86_64"))]
                0
            } else {
                eval_generic(&self.ops, &self.lits, &mut val, batch, &mut ok)
            };
            ops_done += count * W as u64;
            self.next_word += 1;
            *words_done += W as u64;
            // every surviving value: the whole assignment, then the check
            for i in 0..W {
                let mut left = ok[i];
                while left != 0 {
                    let lane = left.trailing_zeros();
                    left &= left - 1;
                    // reading the value out and checking it is paid before
                    // either is done (review round 7: the assignment was
                    // built first)
                    if ops_done.saturating_add(check_ops) > max_ops {
                        // no allowance left for the check: the batch is not
                        // counted as tried
                        self.next_word -= 1;
                        *words_done -= W as u64;
                        publish!();
                        *spent += ops_done;
                        return None;
                    }
                    ops_done += check_ops;
                    let mut model = vec![false; self.vars + 1];
                    for v in 1..=self.vars {
                        model[v] = val[v][i] >> lane & 1 == 1;
                    }
                    if crate::freewalk::satisfies(&model, &self.original) {
                        publish!();
                        *spent += ops_done;
                        return Some(model);
                    }
                }
            }
            // every 64 batches the work goes on the clock, so that a signal
            // during the enumeration reports it
            let poll = self.next_word & 0x3f == 0;
            if poll {
                publish!();
            }
            if ops_done >= max_ops || (poll && stop.load(std::sync::atomic::Ordering::Relaxed)) {
                publish!();
                *spent += ops_done;
                return None;
            }
        }
        self.done = true;
        publish!();
        *spent += ops_done;
        None
    }
}

/// In the structure pass: read the formula and keep a plan when it is a
/// circuit with at most `structenumbits` inputs. `original` is the input
/// as parsed, every clause ended by 0.
pub fn prepare(solver: &mut crate::internal::Solver, f: &Formula, original: &[i32], limit: u64) {
    let bits = solver.options.structenumbits as u32;
    // the work goes straight onto the solver's clock, piece by piece, so
    // that a signal during the reading reports it
    let before = solver.statistics.ticks;
    let res = plan(f, original, bits, limit, &mut solver.statistics.ticks, &solver.termination.flagged);
    let work = solver.statistics.ticks;
    // (a reading that a termination request ended says so)
    let res = match res {
        Err(_) if solver.termination.flagged.load(std::sync::atomic::Ordering::Relaxed) => Err("stopped"),
        other => other,
    };
    match res {
        Ok(p) => {
            let cost_ticks = p.cost / OPS_PER_TICK;
            let delay = solver.options.structenumdelay as u64;
            solver.enumer.due_at = (cost_ticks / 100).saturating_mul(delay);
            solver.enumer.status = "planned";
            println!(
                "c structenum status=planned inputs={} steps={} cost_ticks={} due_at_search_ticks={} work={}",
                p.inputs.len(),
                p.ops.len(),
                cost_ticks,
                solver.enumer.due_at,
                work - before
            );
            solver.enumer.plan = Some(Box::new(p));
        }
        Err(why) => {
            solver.enumer.status = why;
            println!("c structenum status={} work={}", why, work - before);
        }
    }
}

/// The enumeration is due: the search has done as much work as the whole
/// enumeration is estimated to cost.
#[inline]
pub fn due(solver: &crate::internal::Solver) -> bool {
    solver.enumer.plan.is_some() && solver.statistics.search_ticks >= solver.enumer.due_at
}

/// The enumeration, once, within its work limit; true when it found a
/// model, checked against the input (it is then in `solver.freewalk.model`,
/// where the free-choice walk's model is answered from).
pub fn turn(solver: &mut crate::internal::Solver) -> bool {
    let Some(mut plan) = solver.enumer.plan.take() else {
        return false;
    };
    // the values of every variable for 512 input values at a time
    if crate::room::ask(8 * W as u64 * (plan.vars as u64 + 1)).is_err() {
        solver.enumer.status = "no-room";
        println!("c structenum status=no-room where=enumeration");
        return false;
    }
    let mut limit_ticks = (solver.options.structenumticks as u64).saturating_mul(1000);
    if solver.limited.ticks {
        limit_ticks = limit_ticks.min(solver.limits.ticks.saturating_sub(solver.statistics.work_clock()));
    }
    let started = std::time::Instant::now();
    let (mut spent, mut words) = (0u64, 0u64);
    let before = solver.statistics.ticks;
    let model = plan.run(limit_ticks.saturating_mul(OPS_PER_TICK), &solver.termination.flagged, &mut solver.statistics.ticks, &mut spent, &mut words);
    let ticks = solver.statistics.ticks - before;
    solver.enumer.ticks += ticks;
    solver.enumer.ops += spent;
    solver.enumer.words += words;
    solver.enumer.status = if model.is_some() {
        "model"
    } else if plan.done {
        "exhausted"
    } else {
        "limit"
    };
    println!(
        "c structenum status={} inputs={} words={} ops={} ticks={} ms={}",
        solver.enumer.status,
        plan.inputs.len(),
        words,
        spent,
        ticks,
        started.elapsed().as_millis()
    );
    match model {
        Some(m) => {
            solver.freewalk.model = Some(m);
            true
        }
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn formula(clauses: &[Vec<i32>]) -> (Formula, Vec<i32>) {
        let mut lits: Vec<i32> = Vec::new();
        let mut max = 0;
        for c in clauses {
            for &l in c {
                lits.push(l);
                max = max.max(l.abs());
            }
            lits.push(0);
        }
        (crate::structure::build_formula(&lits, max), lits)
    }

    fn and(o: i32, a: i32, b: i32) -> Vec<Vec<i32>> {
        vec![vec![-o, a], vec![-o, b], vec![o, -a, -b]]
    }

    fn xor(o: i32, a: i32, b: i32) -> Vec<Vec<i32>> {
        vec![vec![-o, a, b], vec![-o, -a, -b], vec![o, -a, b], vec![o, a, -b]]
    }

    fn run_all(f: &Formula, lits: &[i32], bits: u32) -> (Result<Option<Vec<bool>>, &'static str>, usize) {
        let mut work = 0u64;
        match plan(f, lits, bits, u64::MAX, &mut work, &AtomicBool::new(false)) {
            Err(why) => (Err(why), 0),
            Ok(mut p) => {
                let stop = AtomicBool::new(false);
                let (mut spent, mut words, mut ticks) = (0u64, 0u64, 0u64);
                let k = p.inputs.len();
                let res = p.run(u64::MAX, &stop, &mut ticks, &mut spent, &mut words);
                assert_eq!(ticks, spent / OPS_PER_TICK, "the work on the clock is the work done");
                (Ok(res), k)
            }
        }
    }

    #[test]
    fn the_toy_of_the_head_comment() {
        // g = x1 AND x2, h = g XOR x3, x3 = x4, not x4, h: the cut is x1, x2
        let mut cl = and(5, 1, 2);
        cl.extend(xor(6, 5, 3));
        cl.push(vec![-3, 4]);
        cl.push(vec![3, -4]);
        cl.push(vec![-4]);
        cl.push(vec![6]);
        let (f, lits) = formula(&cl);
        let (res, k) = run_all(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert_eq!(k, 2);
        assert!(model[1] && model[2] && model[5] && model[6] && !model[3] && !model[4]);
    }

    #[test]
    fn a_chain_of_gates_with_a_fixed_output_is_inverted_through_xors_only() {
        // a cipher in small: s0 = k (8 bits), round: s' = (s rotated AND s) XOR k XOR c;
        // three rounds, the last state fixed by units. The cut is the key.
        let bits = 8i32;
        let mut next = bits;
        let key: Vec<i32> = (1..=bits).collect();
        let mut state = key.clone();
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for round in 0..3 {
            let mut new = Vec::new();
            for i in 0..bits as usize {
                let a = state[i];
                let b = state[(i + 1) % bits as usize];
                next += 1;
                let g = next;
                cl.extend(and(g, a, b));
                next += 1;
                let x = next;
                cl.extend(xor(x, g, key[(i + round) % bits as usize]));
                new.push(x);
            }
            state = new;
        }
        // the output for the key 0b10110010
        let secret: Vec<bool> = (0..bits).map(|i| 0b1011_0010u32 >> i & 1 == 1).collect();
        let mut s: Vec<bool> = secret.clone();
        for round in 0..3 {
            let mut new = Vec::new();
            for i in 0..bits as usize {
                new.push((s[i] && s[(i + 1) % bits as usize]) ^ secret[(i + round) % bits as usize]);
            }
            s = new;
        }
        for (i, &x) in state.iter().enumerate() {
            cl.push(vec![if s[i] { x } else { -x }]);
        }
        let (f, lits) = formula(&cl);
        let (res, k) = run_all(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert!(k <= bits as usize, "{} inputs", k);
        assert!(crate::freewalk::satisfies(&model, &lits));
    }

    #[test]
    fn no_model_is_no_answer_and_too_many_inputs_is_declined() {
        // x1 AND x2 = g, g true, x1 false: nothing survives
        let mut cl = and(3, 1, 2);
        cl.push(vec![3]);
        cl.push(vec![-1]);
        let (f, lits) = formula(&cl);
        let (res, _) = run_all(&f, &lits, 20);
        // unit propagation alone fixes everything here: no inputs at all
        assert!(matches!(res, Err("no-inputs")) || matches!(res, Ok(None)));
        // 12 free variables under a limit of 4
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for i in 0..6 {
            cl.extend(and(13 + i, 1 + 2 * i, 2 + 2 * i));
        }
        let (f, lits) = formula(&cl);
        // (declined by the look before the reading, or by the cut itself)
        assert!(matches!(run_all(&f, &lits, 4).0, Err("too-many-inputs") | Err("no-circuit")));
        assert!(matches!(run_all(&f, &lits, 12).0, Ok(Some(_))));
    }

    #[test]
    fn a_gate_with_the_same_output_for_both_input_values_is_a_constant() {
        // (-x1 v x2)(x1 v x2) fix x2 whatever x1 is; (x1 v x3)(x1 v -x3) fix
        // x1. Read as "x2 is the negation of x1" the enumeration found no
        // model (review round 1).
        let cl = vec![vec![-1, 2], vec![1, 2], vec![1, 3], vec![1, -3]];
        let (f, lits) = formula(&cl);
        let (res, _) = run_all(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert!(model[1] && model[2]);
    }

    #[test]
    fn many_copies_of_a_short_clause_do_not_grow_the_groups() {
        // 2,000 copies each of (-x1 v x2) and (x1 v x2), and for 300 more
        // variables (-x1 v xv), (x1 v xv) and (x1 v x2 v xv): every
        // three-variable group holds the pair's 4,000 clauses. The groups
        // keep no clause lists, so nothing grows with that product (review
        // round 2: such lists ended a run under a memory limit).
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for _ in 0..2000 {
            cl.push(vec![-1, 2]);
            cl.push(vec![1, 2]);
        }
        for v in 3..=302 {
            cl.push(vec![-1, v]);
            cl.push(vec![1, v]);
            cl.push(vec![1, 2, v]);
        }
        let (f, lits) = formula(&cl);
        let (res, k) = run_all(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert_eq!(k, 1);
        assert!(model[2] && model[3] && model[302]);
    }

    #[test]
    fn a_termination_request_ends_the_reading() {
        // the flag is looked at with every piece of work (review round 4: a
        // time limit had to wait for the reading)
        let mut cl = and(5, 1, 2);
        cl.extend(xor(6, 5, 3));
        cl.push(vec![6]);
        let (f, lits) = formula(&cl);
        let mut work = 0u64;
        let stop = AtomicBool::new(true);
        assert!(matches!(plan(&f, &lits, 20, u64::MAX, &mut work, &stop), Err("limit")));
        assert_eq!(work, 0, "work was done after the request");
    }

    #[test]
    fn no_allowance_no_evaluation() {
        let mut cl = and(5, 1, 2);
        cl.extend(xor(6, 5, 3));
        cl.push(vec![6]);
        let (f, lits) = formula(&cl);
        let mut work = 0u64;
        let mut p = plan(&f, &lits, 20, u64::MAX, &mut work, &AtomicBool::new(false)).unwrap();
        let stop = AtomicBool::new(false);
        for allowance in [0u64, 1, 7] {
            let (mut spent, mut words, mut ticks) = (0u64, 0u64, 0u64);
            let res = p.run(allowance, &stop, &mut ticks, &mut spent, &mut words);
            assert!(res.is_none() && !p.done, "an allowance of {}", allowance);
            assert!(spent <= allowance, "{} operations for an allowance of {}", spent, allowance);
        }
        let (mut spent, mut words, mut ticks) = (0u64, 0u64, 0u64);
        assert!(p.run(u64::MAX, &stop, &mut ticks, &mut spent, &mut words).is_some());
    }

    #[test]
    fn the_reading_stops_at_its_work_limit() {
        // a limit of nothing: no pass over the formula is made
        let mut cl = and(5, 1, 2);
        cl.extend(xor(6, 5, 3));
        cl.push(vec![6]);
        let (f, lits) = formula(&cl);
        for limit in 0..200u64 {
            let mut work = 0u64;
            match plan(&f, &lits, 20, limit, &mut work, &AtomicBool::new(false)) {
                Err("limit") => assert!(work <= limit, "limit {}: {} ticks of work", limit, work),
                Err(why) => panic!("limit {}: {}", limit, why),
                Ok(_) => assert!(work <= limit, "limit {}: {} ticks of work", limit, work),
            }
        }
    }

    #[test]
    fn a_majority_and_a_multiplexer_are_read_as_tables() {
        // m = majority(1,2,3) as six clauses; y = if 4 then m else 5; y true, 4 true, 1 false
        let m = 6;
        let mut cl = vec![vec![-1, -2, m], vec![-1, -3, m], vec![-2, -3, m], vec![1, 2, -m], vec![1, 3, -m], vec![2, 3, -m]];
        let y = 7;
        cl.extend(vec![vec![-4, -m, y], vec![-4, m, -y], vec![4, -5, y], vec![4, 5, -y]]);
        cl.push(vec![y]);
        cl.push(vec![4]);
        cl.push(vec![-1]);
        let (f, lits) = formula(&cl);
        let (res, _) = run_all(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert!(model[2] && model[3] && model[m as usize] && model[y as usize]);
    }
}
