//! Not in kissat. The input-enumeration step (bead SAT-playground-d96.31.6,
//! option `structenum`, on by default): a formula that is a circuit with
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
//!
//! Gates over more than six variables (bead SAT-playground-d96.31.8, option
//! `structenumwide`, on by default). A gate with several inputs and several
//! outputs can be written as a relation: over the gate's k variables, one
//! clause of k literals for every value combination that is not a row of
//! its table (6 inputs and 6 outputs: 4,032 clauses of 12 literals). No
//! clause of such a gate lies over six variables, so the reading above sees
//! nothing. With the option:
//! 1. **A look for such groups** (`look`), before anything else: the
//!    clauses of k literals, 7 <= k <= 16, of which the formula has at
//!    least 2^(k-1), are filed under a hash of their variable set; a group
//!    of at least 2^(k-1) different clauses over one set is read as a
//!    relation (2^k bits, one a value combination, cleared by the clause
//!    that forbids it) and kept when some variable is determined by the
//!    others. A formula without such a group pays for the look and is then
//!    read as without the option, with its whole limit.
//! 2. **In the cut** (`Wide::touch`): a constant among a group's variables
//!    removes the rows that disagree with it. When the rows that are left
//!    differ pairwise on the group's known variables, every other variable
//!    of the group is a function of the known ones (with no known variable
//!    and one row left: a constant). That is the reading by meaning for
//!    several outputs: nothing says which variables are the inputs, and a
//!    gate whose outputs are fixed by unit clauses gives its inputs.
//! 3. **In the evaluation** (`eval_wide`): for each row the lanes whose key
//!    variables have the row's values, and the row's other values on them;
//!    a lane that fits no row is dropped.

use crate::structure::Formula;
use std::sync::atomic::AtomicBool;

/// The most variables of a group read as a relation.
const MAX_T: usize = 6;
/// Operations on words that count as one tick of the work clock.
pub const OPS_PER_TICK: u64 = 64;
/// The fewest and the most variables of a group of full-length clauses
/// read as a relation (option structenumwide).
const WIDE_MIN: usize = MAX_T + 1;
const WIDE_MAX: usize = 16;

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
type BySet = crate::fixedhash::HashMap<Key, Vec<u32>>;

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
    /// The variables of a group of 7 to 16 variables from its key
    /// variables: `wides[id]` (option structenumwide).
    Wide { id: u32 },
}

/// A group of 7 to 16 variables as one step of the evaluation: for each
/// allowed row, the lanes whose key variables have the row's values get the
/// row's other values; a lane that fits no row is dropped.
struct WideOp {
    /// The key variables.
    key: Vec<u32>,
    /// The variables whose value a row gives: the first `computed` of them
    /// are set, the others (known before the group fired and not in the
    /// key) are compared.
    outs: Vec<u32>,
    computed: usize,
    /// Per row: the key's values (bit j: key[j]) and the others' (bit j:
    /// outs[j]).
    rows: Vec<(u16, u16)>,
    /// The minterms of the two halves of the key are made first.
    split: bool,
    /// Word operations of one evaluation, as `eval_wide` does them.
    cost: u64,
}

/// What the structure pass leaves for the search: the program and its cost.
pub struct Plan {
    ops: Vec<Op>,
    lits: Vec<i32>,
    /// The groups of 7 to 16 variables, as `Op::Wide` names them.
    wides: Vec<WideOp>,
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

/// A group of full-length clauses over one set of 7 to 16 variables, as a
/// relation (option structenumwide).
struct Wide {
    /// The variables, in the order of the group's first clause.
    vars: Vec<u32>,
    /// The allowed value combinations (bit j: the value of vars[j]); in the
    /// cut, those that agree with the constants among the variables.
    rows: Vec<u16>,
    /// Bit j: vars[j] is known in the cut and no constant.
    known: u16,
    /// Bit j: vars[j] is a constant.
    konst: u16,
    /// The group has given its other variables.
    fired: bool,
}

/// What a group says when one of its variables has become known.
#[derive(Default)]
struct Touched {
    /// Bit j: every row that is left has the same value of vars[j], and
    /// vars[j] is not yet known to the group: a constant (the value is any
    /// row's). The caller learns those that are not known at all; each of
    /// them comes back to the group later, and the group fires then.
    agree: u16,
    /// The group fires: the rows differ pairwise on these known variables.
    key: Option<u16>,
}

/// The work of sorting `n` small numbers.
#[inline]
fn sort_cost(n: usize) -> u64 {
    let n = n as u64;
    n * (64 - n.leading_zeros() as u64 + 1) / 32 + 1
}

/// Do the rows differ pairwise on the variables of `mask`?
fn injective(rows: &[u16], mask: u16, scratch: &mut Vec<u16>) -> bool {
    scratch.clear();
    scratch.extend(rows.iter().map(|&r| r & mask));
    scratch.sort_unstable();
    scratch.windows(2).all(|w| w[0] != w[1])
}

impl Wide {
    /// The variables that have one value in every row that is left and are
    /// not known to the group.
    fn agree(&self) -> u16 {
        let (mut all, mut any) = (u16::MAX, 0u16);
        for &r in &self.rows {
            all &= r;
            any |= r;
        }
        let full = ((1u32 << self.vars.len()) - 1) as u16;
        (all | !any) & full & !(self.known | self.konst)
    }

    /// The variable at `pos` has become known in the cut (`value`: 1 or -1
    /// when it is a constant, else 0). A constant removes the rows that
    /// disagree with it; a variable on which the rows that are left agree
    /// is a constant too (`Touched::agree`). The group fires when no such
    /// variable is waiting and its rows differ pairwise on the known
    /// variables: then the key is made small (a known variable is dropped
    /// from it while the rows still differ on the rest).
    /// `Err("no-rows")`: the constants leave no row, so the formula has no
    /// model, and the step has nothing to say.
    fn touch(&mut self, pos: u8, value: i8, scratch: &mut Vec<u16>, m: &mut Meter) -> Result<Touched, &'static str> {
        if self.fired {
            // (a variable the group itself gave, or one it compared)
            return Ok(Touched::default());
        }
        let bit = 1u16 << pos;
        if value != 0 {
            if !m.pay(self.rows.len() as u64 / 4 + 1) {
                return Err("limit");
            }
            let want = (value > 0) as u16;
            self.rows.retain(|&r| r >> pos & 1 == want);
            self.konst |= bit;
            if self.rows.is_empty() {
                return Err("no-rows");
            }
            let agree = self.agree();
            if agree != 0 {
                return Ok(Touched { agree, key: None });
            }
        } else {
            self.known |= bit;
        }
        let nk = self.known.count_ones();
        if nk < 16 && (1usize << nk) < self.rows.len() {
            return Ok(Touched::default());
        }
        if !m.pay(sort_cost(self.rows.len())) {
            return Err("limit");
        }
        if !injective(&self.rows, self.known, scratch) {
            return Ok(Touched::default());
        }
        self.fired = true;
        let mut key = self.known;
        for j in (0..self.vars.len()).rev() {
            let b = 1u16 << j;
            if key & b != 0 && (1usize << (key.count_ones() - 1)) >= self.rows.len() {
                if !m.pay(sort_cost(self.rows.len())) {
                    return Err("limit");
                }
                if injective(&self.rows, key & !b, scratch) {
                    key &= !b;
                }
            }
        }
        Ok(Touched { agree: 0, key: Some(key) })
    }
}

/// What the look for groups of 7 to 16 variables found.
#[derive(Default)]
pub struct WideRead {
    groups: Vec<Wide>,
    /// Per clause: it is a clause of a kept group (empty without a group).
    in_wide: Vec<bool>,
    /// Those clauses, and their literals.
    pub clauses: u64,
    pub lits: u64,
}

impl WideRead {
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }
    pub fn groups(&self) -> usize {
        self.groups.len()
    }
    #[inline]
    fn holds(&self, clause: usize) -> bool {
        !self.in_wide.is_empty() && self.in_wide[clause]
    }
}

/// A 64-bit mix of a variable number (the finalizer of splitmix64): the
/// hash of a variable set is the sum of its variables' mixes, so it does
/// not depend on the order of a clause's literals.
#[inline]
fn mix(v: u32) -> u64 {
    let mut z = (v as u64).wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// The look for gates over more than six variables (option structenumwide).
/// A gate with several outputs written as a relation is, over its k
/// variables, one clause of k literals for every value combination that is
/// no row of its table. A variable of such a group can be determined by the
/// others only when at least 2^(k-1) combinations are forbidden, so:
/// a. a length k, 7 <= k <= 16, is looked at only when the formula has
///    2^(k-1) clauses of it (most formulas end here, for a count of the
///    clause lengths);
/// b. every clause of such a length gets the hash of its variable set and
///    counts in one slot of a table; a clause whose slot holds fewer than
///    2^(k-1) is in no group that is large enough;
/// c. the clauses that are left, in the order of the formula, as runs of
///    equal hash; the runs sorted by hash; the runs of one hash are a group;
/// d. the group as a relation: 2^k bits, one a value combination, set by
///    the clause that forbids it (a clause over another variable set, two
///    sets with one hash, is left out and stays an ordinary clause); kept
///    when at least 2^(k-1) combinations are forbidden and some variable is
///    determined by the others.
/// Every pass is paid in one piece before it is made. The work is counted
/// so that a tick is not cheaper than the search's (measured on the
/// formulas of the 2024 track's random circuits: 35 ns a clause of 12
/// literals for the hashes, 7 ns for the runs, 17 ns for the relation).
fn look(f: &Formula, meter: &mut Meter) -> Result<WideRead, &'static str> {
    let m = f.len();
    if !meter.pay(m as u64 / 32 + 1) {
        return Err("limit");
    }
    let mut by_len = [0u64; WIDE_MAX + 1];
    for i in 0..m {
        let k = (f.start[i + 1] - f.start[i]) as usize;
        if k <= WIDE_MAX {
            by_len[k] += 1;
        }
    }
    let mut wanted = [false; WIDE_MAX + 1];
    let (mut count, mut hash_units) = (0u64, 0u64);
    for k in WIDE_MIN..=WIDE_MAX {
        if by_len[k] >= 1u64 << (k - 1) {
            wanted[k] = true;
            count += by_len[k];
            hash_units += by_len[k] * (8 + k as u64);
        }
    }
    if count == 0 {
        return Ok(WideRead::default());
    }
    // room for the look's tables (src/room.rs): a hash and an index a
    // clause, the slots, the clauses that are left and their runs (at most
    // one a clause), the mark a clause of the formula, and the rows (a
    // group has no more rows than clauses). The slots are at most a
    // megabyte, so that the table stays in the cache (with slots for twice
    // the clauses, a formula of three million clauses of eight literals
    // took 166 ns a clause, most of it waiting for memory): with ten
    // million clauses a slot then holds 19 on average, and 64 by chance in
    // none. A slot counts to 65,535 and stays there; the most a group needs
    // is 32,768.
    let size = ((2 * count).next_power_of_two() as usize).clamp(1 << 10, 1 << 19);
    if crate::room::ask(36 * count + 2 * size as u64 + m as u64 + (1 << 16)).is_err() {
        return Err("no-room");
    }
    // b. the hashes and the slots
    if !meter.pay(hash_units / 16 + size as u64 / 64 + 1) {
        return Err("limit");
    }
    let shift = 64 - size.trailing_zeros();
    let slot_of = |h: u64| (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize;
    let mut slot: Vec<u16> = vec![0; size];
    let mut hashes: Vec<u64> = Vec::with_capacity(count as usize);
    let mut index: Vec<u32> = Vec::with_capacity(count as usize);
    for i in 0..m {
        let k = (f.start[i + 1] - f.start[i]) as usize;
        if k > WIDE_MAX || !wanted[k] {
            continue;
        }
        let mut h = (k as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93);
        for &l in f.clause(i) {
            h = h.wrapping_add(mix(var_of(l)));
        }
        let s = &mut slot[slot_of(h)];
        *s = s.saturating_add(1);
        hashes.push(h);
        index.push(i as u32);
    }
    // c. the clauses whose slot is full enough, as runs of equal hash
    if !meter.pay(count / 4 + 1) {
        return Err("limit");
    }
    let mut passing = 0usize;
    let mut n_runs = 0usize;
    let mut last = None;
    for (j, &h) in hashes.iter().enumerate() {
        let i = index[j] as usize;
        let k = (f.start[i + 1] - f.start[i]) as usize;
        if (slot[slot_of(h)] as u64) < 1u64 << (k - 1) {
            continue;
        }
        passing += 1;
        if last != Some(h) {
            n_runs += 1;
            last = Some(h);
        }
    }
    if passing == 0 {
        return Ok(WideRead::default());
    }
    let mut cand: Vec<u32> = Vec::with_capacity(passing);
    // (hash, where the run starts in `cand`, its length)
    let mut runs: Vec<(u64, u32, u32)> = Vec::with_capacity(n_runs);
    for (j, &h) in hashes.iter().enumerate() {
        let i = index[j] as usize;
        let k = (f.start[i + 1] - f.start[i]) as usize;
        if (slot[slot_of(h)] as u64) < 1u64 << (k - 1) {
            continue;
        }
        match runs.last_mut() {
            Some(r) if r.0 == h => r.2 += 1,
            _ => runs.push((h, cand.len() as u32, 1)),
        }
        cand.push(i as u32);
    }
    drop(hashes);
    drop(index);
    drop(slot);
    if !meter.pay(runs.len() as u64 * (64 - (runs.len() as u64).leading_zeros() as u64 + 1) / 8 + 1) {
        return Err("limit");
    }
    runs.sort_unstable();
    // d. each group as a relation
    let mut out = WideRead::default();
    let mut kept: Vec<(u32, Wide)> = Vec::new();
    let mut forb: Vec<u64> = vec![0; 1 << (WIDE_MAX - 6)];
    let mut odd: Vec<u32> = Vec::new();
    let mut a = 0;
    while a < runs.len() {
        let mut b = a;
        let mut total = 0u64;
        while b < runs.len() && runs[b].0 == runs[a].0 {
            total += runs[b].2 as u64;
            b += 1;
        }
        let first_clause = cand[runs[a].1 as usize];
        let first = f.clause(first_clause as usize);
        let k = first.len();
        let group = a..b;
        a = b;
        if total < 1u64 << (k - 1) {
            continue;
        }
        if !meter.pay(total / 2 + (1u64 << k) / 32 + 8) {
            return Err("limit");
        }
        let words = 1usize << (k - 6);
        for w in forb[..words].iter_mut() {
            *w = 0;
        }
        let mut gvars = [0u32; WIDE_MAX];
        for (j, &l) in first.iter().enumerate() {
            gvars[j] = var_of(l);
        }
        let gvars = &gvars[..k];
        let full = (1u32 << k) - 1;
        let mut nforb = 0u64;
        odd.clear();
        for r in &runs[group.clone()] {
            for &ci in &cand[r.1 as usize..(r.1 + r.2) as usize] {
                let c = f.clause(ci as usize);
                // the clause forbids the combination that makes every
                // literal false: a variable is true there when its literal
                // is negative
                let mut row = 0u32;
                let mut same = c.len() == k;
                if same {
                    for j in 0..k {
                        if var_of(c[j]) != gvars[j] {
                            same = false;
                            break;
                        }
                        row |= ((c[j] < 0) as u32) << j;
                    }
                }
                if !same {
                    // the literals in another order, or another variable set
                    let mut seen = 0u32;
                    row = 0;
                    for &l in c {
                        if let Some(p) = gvars.iter().position(|&v| v == var_of(l)) {
                            seen |= 1 << p;
                            row |= ((l < 0) as u32) << p;
                        }
                    }
                    if c.len() != k || seen != full {
                        odd.push(ci);
                        continue;
                    }
                }
                let (w, bit) = ((row >> 6) as usize, 1u64 << (row & 63));
                if forb[w] & bit == 0 {
                    forb[w] |= bit;
                    nforb += 1;
                }
            }
        }
        if nforb < 1u64 << (k - 1) {
            continue;
        }
        let n_rows = (1usize << k) - nforb as usize;
        if !meter.pay(n_rows as u64 * k as u64 / 8 + 1) {
            return Err("limit");
        }
        let mut rows: Vec<u16> = Vec::with_capacity(n_rows);
        for r in 0..(1u32 << k) {
            if forb[(r >> 6) as usize] >> (r & 63) & 1 == 0 {
                rows.push(r as u16);
            }
        }
        // determined: no allowed combination stays allowed with the
        // variable flipped
        let determined = !rows.is_empty()
            && (0..k).any(|j| {
                rows.iter().all(|&r| {
                    let o = r as u32 ^ (1 << j);
                    forb[(o >> 6) as usize] >> (o & 63) & 1 == 1
                })
            });
        if !determined {
            continue;
        }
        if out.in_wide.is_empty() {
            if !meter.pay(m as u64 / 64 + 1) {
                return Err("limit");
            }
            out.in_wide = vec![false; m];
        }
        for r in &runs[group] {
            for &ci in &cand[r.1 as usize..(r.1 + r.2) as usize] {
                out.in_wide[ci as usize] = true;
            }
        }
        for &ci in &odd {
            out.in_wide[ci as usize] = false;
        }
        out.clauses += total - odd.len() as u64;
        out.lits += (total - odd.len() as u64) * k as u64;
        kept.push((first_clause, Wide { vars: gvars.to_vec(), rows, known: 0, konst: 0, fired: false }));
    }
    // the groups in the order of their first clause, whatever the hashes
    kept.sort_unstable_by_key(|g| g.0);
    out.groups = kept.into_iter().map(|g| g.1).collect();
    Ok(out)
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
fn read(f: &Formula, wide: &WideRead, meter: &mut Meter) -> Result<(Vec<Group>, Vec<i8>, BySet), &'static str> {
    let n = f.vars.max(0) as usize;
    let mut unit: Vec<i8> = vec![0; n + 1];
    let m = f.len();
    let mut by_set: BySet = crate::fixedhash::HashMap::default();
    let mut pairs: crate::fixedhash::HashMap<(u32, u32), Vec<u32>> = crate::fixedhash::HashMap::default();
    let mut vars: Vec<u32> = Vec::with_capacity(MAX_T);
    let mut held = 0u64;
    for i in 0..m {
        if f.taut[i] {
            continue;
        }
        if wide.holds(i) {
            // a clause of a group of 7 to 16 variables (option
            // structenumwide): the look has read it, and it lies in no set
            // of at most six variables; eight of them are a tick here
            held += 1;
            if held & 7 == 0 && !meter.pay(1) {
                return Err("limit");
            }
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
fn screen(f: &Formula, wide: &WideRead, max_bits: u32, meter: &mut Meter) -> Result<bool, ()> {
    let n = f.vars.max(0) as usize;
    let m = f.len();
    // the occurrence lists are one piece: built only when the limit covers
    // them, and not charged otherwise (the clauses of the groups of 7 to 16
    // variables, option structenumwide, are not walked: the look has read
    // them)
    if !meter.pay((f.lits.len() as u64 - wide.lits) / 2 + n as u64 / 4 + 1) {
        return Err(());
    }
    let mut unit: Vec<bool> = vec![false; n + 1];
    let mut used: Vec<bool> = vec![false; n + 1];
    let mut start: Vec<u32> = vec![0; n + 2];
    // a variable of such a group: used, and the look has seen that the
    // group determines some of its variables, so none of them is counted
    // as an input here
    let mut in_group: Vec<bool> = Vec::new();
    if !wide.is_empty() {
        in_group = vec![false; n + 1];
        for g in &wide.groups {
            for &v in &g.vars {
                used[v as usize] = true;
                in_group[v as usize] = true;
            }
        }
    }
    for i in 0..m {
        if f.taut[i] || wide.holds(i) {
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
        if f.taut[i] || wide.holds(i) {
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
        if !in_group.is_empty() && in_group[v as usize] {
            continue;
        }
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
    plan_with(f, original, max_bits, limit, work, stop, WideRead::default())
}

/// The look for groups of 7 to 16 variables alone (option structenumwide),
/// within `limit`: what it found, or why it found nothing.
pub fn look_within(f: &Formula, limit: u64, work: &mut u64, stop: &AtomicBool) -> Result<WideRead, &'static str> {
    let mut meter = Meter { work, limit, stop };
    look(f, &mut meter)
}

/// The word operations of one evaluation of a group with `nk` key
/// variables, `rows` rows, `bits` ones among the rows' other values and
/// `outs` other variables: a minterm a row, or the minterms of the two
/// halves of the key first. The cheaper one, and whether it is the second.
fn wide_cost(nk: usize, rows: usize, bits: u64, outs: usize) -> (u64, bool) {
    let rows = rows as u64;
    let direct = rows * (nk as u64 + 1) + bits + outs as u64 + 1;
    let a = nk / 2;
    let b = nk - a;
    let split = (2u64 << a) + (2u64 << b) + 2 * rows + bits + outs as u64 + 1;
    if nk >= 2 && split < direct {
        (split, true)
    } else {
        (direct, false)
    }
}

/// `plan` with what the look for groups of 7 to 16 variables found.
pub fn plan_with(f: &Formula, original: &[i32], max_bits: u32, limit: u64, work: &mut u64, stop: &AtomicBool, mut wide: WideRead) -> Result<Plan, &'static str> {
    let n = f.vars.max(0) as usize;
    let mut meter = Meter { work, limit, stop };
    let m = &mut meter;
    // room for the look's tables (src/room.rs): the occurrence lists
    if crate::room::ask(4 * f.lits.len() as u64 + 16 * (n as u64 + 1)).is_err() {
        return Err("no-room");
    }
    match screen(f, &wide, max_bits, m) {
        Err(()) => return Err("limit"),
        Ok(false) => return Err("no-circuit"),
        Ok(true) => {}
    }
    // and for the reading's: the clauses filed under their variable sets, the
    // pairs of the three-variable clauses, the sets, the groups, the cut's
    // tables, and a copy of the input for the check of a model. All of them
    // grow with the formula and with nothing else. (A clause of a group of
    // 7 to 16 variables is filed nowhere: it costs its place in the copy
    // of the input and in the lists of the checks, and the group's rows as
    // an operation.)
    let filed = 64 * (f.lits.len() as u64 - wide.lits) + 512 * (f.len() as u64 - wide.clauses);
    if crate::room::ask(filed + 8 * (wide.lits + wide.clauses) + 64 * (n as u64 + 1)).is_err() {
        return Err("no-room");
    }
    let (groups, unit, by_set) = read(f, &wide, m)?;
    if groups.is_empty() && wide.is_empty() {
        return Err("no-gates");
    }
    // the tables of the cut are one piece too (the clauses of the groups of
    // 7 to 16 variables are not walked: their variables are in the groups)
    let wide_vars: u64 = wide.groups.iter().map(|g| g.vars.len() as u64).sum();
    if !m.pay((f.lits.len() as u64 - wide.lits) / 4 + n as u64 + groups.len() as u64 * 4 + wide_vars) {
        return Err("limit");
    }
    // which variables occur at all (in a clause that is no tautology)
    let mut used: Vec<bool> = vec![false; n + 1];
    for i in 0..f.len() {
        if !f.taut[i] && !wide.holds(i) {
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
    // the groups of 7 to 16 variables a variable is in, with its place
    // there; and which variables are constants (they cut such a group's
    // rows down). Both are made only when there is such a group.
    let mut wide_of: Vec<Vec<(u32, u8)>> = Vec::new();
    let mut konst: Vec<i8> = Vec::new();
    if !wide.is_empty() {
        wide_of = vec![Vec::new(); n + 1];
        konst = vec![0; n + 1];
        for (gi, g) in wide.groups.iter().enumerate() {
            for (j, &v) in g.vars.iter().enumerate() {
                used[v as usize] = true;
                wide_of[v as usize].push((gi as u32, j as u8));
            }
        }
    }
    let mut wides: Vec<WideOp> = Vec::new();
    let mut scratch: Vec<u16> = Vec::new();
    let mut known: Vec<bool> = vec![false; n + 1];
    let mut left: Vec<u8> = groups.iter().map(|g| g.vars.len() as u8).collect();
    let mut defining: Vec<bool> = vec![false; groups.len()];
    let mut ops: Vec<Op> = Vec::new();
    let mut position: Vec<u32> = vec![u32::MAX; n + 1];
    let mut stack: Vec<u32> = Vec::new();
    let mut inputs: Vec<u32> = Vec::new();
    macro_rules! learn {
        ($v:expr, $op:expr) => {{
            let v: u32 = $v;
            let op: Op = $op;
            if !konst.is_empty() {
                if let Op::Const { value, .. } = &op {
                    konst[v as usize] = if *value { 1 } else { -1 };
                }
            }
            known[v as usize] = true;
            position[v as usize] = ops.len() as u32;
            ops.push(op);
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
                if wide_of.is_empty() {
                    continue;
                }
                // the groups of 7 to 16 variables that hold v
                if !m.pay(wide_of[v as usize].len() as u64) {
                    return Err("limit");
                }
                for k in 0..wide_of[v as usize].len() {
                    let (gi, pos) = wide_of[v as usize][k];
                    let value = konst[v as usize];
                    let touched = wide.groups[gi as usize].touch(pos, value, &mut scratch, m)?;
                    let g = &wide.groups[gi as usize];
                    if touched.agree != 0 {
                        // the rows that are left agree on these variables:
                        // constants (one that is known already is on its
                        // way to the group)
                        for j in 0..g.vars.len() {
                            let u = g.vars[j];
                            if touched.agree >> j & 1 == 1 && !known[u as usize] {
                                learn!(u, Op::Const { var: u, value: g.rows[0] >> j & 1 == 1 });
                            }
                        }
                    }
                    let Some(key) = touched.key else {
                        continue;
                    };
                    // the group fires. Its key; the variables it computes
                    // (not known anywhere yet); and the ones it compares
                    // (known, and not in the key: a variable the group has
                    // not been told of yet is among them). A constant the
                    // group has been told of is in every row and needs
                    // neither.
                    let nk = key.count_ones() as usize;
                    let mut key_vars: Vec<u32> = Vec::with_capacity(nk);
                    let (mut computed, mut checked): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
                    for j in 0..g.vars.len() {
                        if key >> j & 1 == 1 {
                            key_vars.push(g.vars[j]);
                        } else if g.konst >> j & 1 == 1 {
                        } else if known[g.vars[j] as usize] {
                            checked.push(j);
                        } else {
                            computed.push(j);
                        }
                    }
                    if computed.is_empty() && checked.is_empty() && g.rows.len() == 1usize << nk {
                        // every combination of the key is a row: nothing to
                        // compute and nothing to compare
                        continue;
                    }
                    // the operation: each row in terms of the key and of
                    // the other variables, the computed ones first
                    if !m.pay(g.rows.len() as u64 * g.vars.len() as u64 / 4 + 4) {
                        return Err("limit");
                    }
                    let mut rows: Vec<(u16, u16)> = Vec::with_capacity(g.rows.len());
                    let mut bits = 0u64;
                    for &r in &g.rows {
                        let (mut kb, mut vb) = (0u16, 0u16);
                        let mut q = 0;
                        for j in 0..g.vars.len() {
                            if key >> j & 1 == 1 {
                                kb |= (r >> j & 1) << q;
                                q += 1;
                            }
                        }
                        for (q, &j) in computed.iter().chain(checked.iter()).enumerate() {
                            vb |= (r >> j & 1) << q;
                        }
                        bits += vb.count_ones() as u64;
                        rows.push((kb, vb));
                    }
                    let outs: Vec<u32> = computed.iter().chain(checked.iter()).map(|&j| g.vars[j]).collect();
                    let (cost, split) = wide_cost(nk, rows.len(), bits, outs.len());
                    let at = ops.len() as u32;
                    ops.push(Op::Wide { id: wides.len() as u32 });
                    wides.push(WideOp { key: key_vars, outs: outs.clone(), computed: computed.len(), rows, split, cost });
                    for &u in &outs[..computed.len()] {
                        known[u as usize] = true;
                        position[u as usize] = at;
                        stack.push(u);
                    }
                }
            }
        }};
    }
    for v in 1..=n {
        if unit[v] != 0 {
            learn!(v as u32, Op::Const { var: v as u32, value: unit[v] > 0 });
        }
    }
    // a variable with one value in every row of a group of 7 to 16
    // variables is a constant from the start
    for gi in 0..wide.groups.len() {
        let g = &wide.groups[gi];
        if !m.pay(g.rows.len() as u64 / 8 + 1) {
            return Err("limit");
        }
        let agree = g.agree();
        for j in 0..g.vars.len() {
            let u = g.vars[j];
            if agree >> j & 1 == 1 && !known[u as usize] {
                learn!(u, Op::Const { var: u, value: g.rows[0] >> j & 1 == 1 });
            }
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
    if inputs.is_empty() && wide.is_empty() {
        // unit propagation over the gates fixes everything: the search does
        // that at once (not so with a group of 7 to 16 variables, whose
        // clauses give nothing to unit propagation: there the one value is
        // evaluated and checked)
        return Err("no-inputs");
    }
    // the checks: every clause of two or more literals that is in no group
    // used as a definition, and every unit clause is a constant already
    // (the checks are listed and sorted in this piece too: at most one a
    // clause; a clause of a group of 7 to 16 variables is in the group's
    // operation, every such group has fired by now, and eight of them are
    // a tick here)
    if !m.pay(2 * (f.len() as u64 - wide.clauses) + wide.clauses / 8 + (f.lits.len() as u64 - wide.lits) / 4) {
        return Err("limit");
    }
    debug_assert!(wide.groups.iter().all(|g| g.fired));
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
        if f.taut[i] || covered[i] || wide.holds(i) || f.clause(i).len() < 2 {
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
            Op::Wide { id } => 1 + wides[*id as usize].cost,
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
        wides,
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

/// The minterms of up to eight key variables: entry r of `t` holds the
/// lanes on which each variable has the value of its bit in r.
#[inline(always)]
fn minterms(t: &mut [V], keys: &[u32], val: &[V]) {
    t[0] = [u64::MAX; W];
    for (j, &v) in keys.iter().enumerate() {
        let x = val[v as usize];
        for i in 0..(1usize << j) {
            let lo = t[i];
            let (mut on, mut off) = ([0u64; W], [0u64; W]);
            for q in 0..W {
                on[q] = lo[q] & x[q];
                off[q] = lo[q] & !x[q];
            }
            t[i | 1 << j] = on;
            t[i] = off;
        }
    }
}

/// One group of 7 to 16 variables for one batch (`WideOp`): for each row
/// the lanes whose key variables have the row's values; the row's other
/// values are set on them (the computed variables) or compared (the
/// checked ones); a lane that fits no row, or whose checked variable
/// differs, is dropped. False when no lane is left.
#[inline(always)]
fn eval_wide(w: &WideOp, val: &mut [V], tab: &mut [V], ok: &mut V) -> bool {
    let nk = w.key.len();
    let mut out = [[0u64; W]; WIDE_MAX];
    let mut any = [0u64; W];
    if w.split {
        let a = nk / 2;
        let (ta, tb) = tab.split_at_mut(1 << (WIDE_MAX / 2));
        minterms(ta, &w.key[..a], val);
        minterms(tb, &w.key[a..], val);
        let low = (1u16 << a) - 1;
        for &(kb, vb) in &w.rows {
            let (x, y) = (ta[(kb & low) as usize], tb[(kb >> a) as usize]);
            let mut m = [0u64; W];
            for i in 0..W {
                m[i] = x[i] & y[i];
                any[i] |= m[i];
            }
            let mut bits = vb;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                for i in 0..W {
                    out[b][i] |= m[i];
                }
            }
        }
    } else {
        for &(kb, vb) in &w.rows {
            let mut m = [u64::MAX; W];
            for (j, &v) in w.key.iter().enumerate() {
                let x = val[v as usize];
                let flip = if kb >> j & 1 == 1 { 0 } else { u64::MAX };
                for i in 0..W {
                    m[i] &= x[i] ^ flip;
                }
            }
            for i in 0..W {
                any[i] |= m[i];
            }
            let mut bits = vb;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                for i in 0..W {
                    out[b][i] |= m[i];
                }
            }
        }
    }
    let mut bad = [0u64; W];
    for (j, &v) in w.outs.iter().enumerate() {
        if j < w.computed {
            val[v as usize] = out[j];
        } else {
            let x = val[v as usize];
            for i in 0..W {
                bad[i] |= out[j][i] ^ x[i];
            }
        }
    }
    let mut left = 0u64;
    for i in 0..W {
        ok[i] &= any[i] & !bad[i];
        left |= ok[i];
    }
    left != 0
}

/// One pass over the operations for one batch. `ok` holds the surviving
/// input values and is narrowed by every check; the pass ends early when
/// none is left. Returns the operations done. (`wides` and `tab`: the
/// groups of 7 to 16 variables and the room for their minterms; both
/// empty without the option structenumwide.)
#[inline(always)]
fn eval_body(ops: &[Op], lits: &[i32], wides: &[WideOp], val: &mut [V], tab: &mut [V], batch: u64, ok: &mut V) -> u64 {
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
            Op::Wide { id } => {
                let w = &wides[id as usize];
                count += w.cost;
                if !eval_wide(w, val, tab, ok) {
                    break;
                }
            }
        }
    }
    count
}

fn eval_generic(ops: &[Op], lits: &[i32], wides: &[WideOp], val: &mut [V], tab: &mut [V], batch: u64, ok: &mut V) -> u64 {
    eval_body(ops, lits, wides, val, tab, batch, ok)
}

/// The same pass compiled for AVX2 (four words to a register), used when
/// the processor has it. The solver as a whole is built for generic x86-64
/// on purpose (README, "Build"): this one loop is all bit operations on
/// whole words, where the wider registers only help.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn eval_avx2(ops: &[Op], lits: &[i32], wides: &[WideOp], val: &mut [V], tab: &mut [V], batch: u64, ok: &mut V) -> u64 {
    eval_body(ops, lits, wides, val, tab, batch, ok)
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
        // (with a group of 7 to 16 variables, the room for its minterms too)
        let tab_len = if self.wides.is_empty() { 0 } else { 2usize << (WIDE_MAX / 2) };
        let table_ops = (W * (self.vars + 1 + tab_len)) as u64;
        if table_ops > max_ops {
            return None;
        }
        ops_done += table_ops;
        let mut val: Vec<V> = vec![[0u64; W]; self.vars + 1];
        let mut tab: Vec<V> = vec![[0u64; W]; tab_len];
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
                    eval_avx2(&self.ops, &self.lits, &self.wides, &mut val, &mut tab, batch, &mut ok)
                }
                #[cfg(not(target_arch = "x86_64"))]
                0
            } else {
                eval_generic(&self.ops, &self.lits, &self.wides, &mut val, &mut tab, batch, &mut ok)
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

/// In the structure pass, before the reading (option structenumwide): the
/// look for gates over more than six variables, within `limit`. Its line
/// says what it found and what it cost; the work is on the solver's clock.
pub fn look_wide(solver: &mut crate::internal::Solver, f: &Formula, limit: u64) -> WideRead {
    let before = solver.statistics.ticks;
    let res = look_within(f, limit, &mut solver.statistics.ticks, &solver.termination.flagged);
    let work = solver.statistics.ticks - before;
    let res = match res {
        Err(_) if solver.termination.flagged.load(std::sync::atomic::Ordering::Relaxed) => Err("stopped"),
        other => other,
    };
    match res {
        Ok(w) => {
            println!("c structenumwide status={} groups={} clauses={} work={}", if w.is_empty() { "none" } else { "read" }, w.groups(), w.clauses, work);
            w
        }
        Err(why) => {
            println!("c structenumwide status={} work={}", why, work);
            WideRead::default()
        }
    }
}

/// In the structure pass: read the formula and keep a plan when it is a
/// circuit with at most `structenumbits` inputs. `original` is the input
/// as parsed, every clause ended by 0. `wide`: what the look for gates
/// over more than six variables found (empty without the option).
pub fn prepare(solver: &mut crate::internal::Solver, f: &Formula, original: &[i32], limit: u64, wide: WideRead) {
    let bits = solver.options.structenumbits as u32;
    // the work goes straight onto the solver's clock, piece by piece, so
    // that a signal during the reading reports it
    let before = solver.statistics.ticks;
    let res = plan_with(f, original, bits, limit, &mut solver.statistics.ticks, &solver.termination.flagged, wide);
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
    // (and the minterms of a group of 7 to 16 variables)
    let tab_len = if plan.wides.is_empty() { 0 } else { 2u64 << (WIDE_MAX / 2) };
    if crate::room::ask(8 * W as u64 * (plan.vars as u64 + 1 + tab_len)).is_err() {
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

    // ---- gates over more than six variables (option structenumwide) ----

    /// A gate written as a relation: over its inputs and outputs, one
    /// clause of all of them for every value combination that is no row of
    /// its table (`table[x]`: the outputs' bits for the inputs' bits x).
    fn relation(ins: &[i32], outs: &[i32], table: &[u32]) -> Vec<Vec<i32>> {
        let k = ins.len() + outs.len();
        let mut cl = Vec::new();
        for a in 0..(1u32 << k) {
            let x = a & ((1 << ins.len()) - 1);
            if table[x as usize] == a >> ins.len() {
                continue;
            }
            // the clause that forbids a: a variable that is true in a is negated
            cl.push(ins.iter().chain(outs.iter()).enumerate().map(|(j, &v)| if a >> j & 1 == 1 { -v } else { v }).collect());
        }
        cl
    }

    /// A table of `1 << n_in` rows of `n_out` bits from a private generator.
    fn random_table(n_in: usize, n_out: usize, seed: u64) -> Vec<u32> {
        let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        (0..1u32 << n_in)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                (x >> 20) as u32 & ((1 << n_out) - 1)
            })
            .collect()
    }

    /// A circuit of `layers` layers of `width` gates with `n` inputs and
    /// `n` outputs each over `width * n` primary inputs (a gate's inputs:
    /// one output of each of n gates of the layer before), its last layer
    /// fixed by unit clauses to the outputs for `secret`. With `wrong`, one
    /// unit clause is flipped. Returns the clauses and the primary inputs.
    fn circuit(n: usize, width: usize, layers: usize, secret: u64, seed: u64, wrong: bool) -> (Vec<Vec<i32>>, usize) {
        let bits = width * n;
        let mut wires: Vec<i32> = (1..=bits as i32).collect();
        let mut value: Vec<bool> = (0..bits).map(|i| secret >> i & 1 == 1).collect();
        let mut next = bits as i32;
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for layer in 0..layers {
            let (mut new_wires, mut new_value) = (Vec::new(), Vec::new());
            for g in 0..width {
                // input j of gate g: wire j of gate (g + j) of the layer before
                let ins: Vec<usize> = (0..n).map(|j| ((g + j) % width) * n + j).collect();
                let table = random_table(n, n, seed.wrapping_add((layer * width + g) as u64 * 7919 + 1));
                let x: u32 = ins.iter().enumerate().map(|(j, &w)| (value[w] as u32) << j).sum();
                let outs: Vec<i32> = (0..n).map(|_| {
                    next += 1;
                    next
                }).collect();
                let in_vars: Vec<i32> = ins.iter().map(|&w| wires[w]).collect();
                cl.extend(relation(&in_vars, &outs, &table));
                for j in 0..n {
                    new_wires.push(outs[j]);
                    new_value.push(table[x as usize] >> j & 1 == 1);
                }
            }
            wires = new_wires;
            value = new_value;
        }
        for (i, &w) in wires.iter().enumerate() {
            let bit = value[i] ^ (wrong && i == 0);
            cl.push(vec![if bit { w } else { -w }]);
        }
        (cl, bits)
    }

    fn run_wide(f: &Formula, lits: &[i32], bits: u32) -> (Result<Option<Vec<bool>>, &'static str>, usize, usize) {
        let mut work = 0u64;
        let stop = AtomicBool::new(false);
        let wide = look_within(f, u64::MAX, &mut work, &stop).expect("the look");
        let groups = wide.groups();
        match plan_with(f, lits, bits, u64::MAX, &mut work, &stop, wide) {
            Err(why) => (Err(why), 0, groups),
            Ok(mut p) => {
                let (mut spent, mut words, mut ticks) = (0u64, 0u64, 0u64);
                let k = p.inputs.len();
                let res = p.run(u64::MAX, &stop, &mut ticks, &mut spent, &mut words);
                assert_eq!(ticks, spent / OPS_PER_TICK, "the work on the clock is the work done");
                (Ok(res), k, groups)
            }
        }
    }

    #[test]
    fn a_gate_with_several_outputs_written_as_a_relation_is_read() {
        // the toy of the README: inputs x1 x2 x3, outputs y1..y4 (variables
        // 4..7) with y1 = x1 AND x2, y2 = x2 XOR x3, y3 = NOT x1, y4 = x3,
        // as 120 clauses of seven literals; unit clauses y1, not y2, not y3
        let table: Vec<u32> = (0..8u32)
            .map(|x| {
                let (a, b, c) = (x & 1, x >> 1 & 1, x >> 2 & 1);
                (a & b) | (b ^ c) << 1 | (1 - a) << 2 | c << 3
            })
            .collect();
        let mut cl = relation(&[1, 2, 3], &[4, 5, 6, 7], &table);
        assert_eq!(cl.len(), 120);
        cl.push(vec![4]);
        cl.push(vec![-5]);
        cl.push(vec![-6]);
        let (f, lits) = formula(&cl);
        // without the look there is no gate to read: every clause has seven
        // literals
        assert!(matches!(run_all(&f, &lits, 20).0, Err("no-gates") | Err("no-circuit")));
        // with it: the three unit clauses leave one row of the table (x1 = x2
        // = x3 = 1), so every variable is a constant and nothing is an input
        let (res, k, groups) = run_wide(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert_eq!((groups, k), (1, 0));
        assert!(model[1] && model[2] && model[3] && model[4] && !model[5] && !model[6] && model[7]);
        assert!(crate::freewalk::satisfies(&model, &lits));
        // with y1 alone fixed two rows are left, x3 = 0 and x3 = 1: x3 is
        // the one input (x1, x2, y1 and y3 are constants, y2 and y4 follow x3)
        let mut cl = relation(&[1, 2, 3], &[4, 5, 6, 7], &table);
        cl.push(vec![4]);
        let (f, lits) = formula(&cl);
        let (res, k, _) = run_wide(&f, &lits, 20);
        let model = res.unwrap().expect("a model");
        assert_eq!(k, 1);
        assert!(crate::freewalk::satisfies(&model, &lits));
        // and with no unit clause the gate's inputs are the cut
        let cl = relation(&[1, 2, 3], &[4, 5, 6, 7], &table);
        let (f, lits) = formula(&cl);
        let (res, k, _) = run_wide(&f, &lits, 20);
        assert_eq!(k, 3);
        assert!(crate::freewalk::satisfies(&res.unwrap().expect("a model"), &lits));
    }

    #[test]
    fn a_circuit_of_such_gates_is_inverted() {
        // 4-input 4-output gates (240 clauses of 8 literals each) and
        // 6-input 6-output ones (4,032 of 12), two and three layers
        for (n, width, layers, secret) in [(4usize, 2usize, 2usize, 0xa5u64), (4, 3, 3, 0x9c3), (6, 2, 2, 0xb2d), (4, 4, 3, 0x5a71)] {
            let (cl, bits) = circuit(n, width, layers, secret, 11, false);
            let (f, lits) = formula(&cl);
            assert!(matches!(run_all(&f, &lits, 20).0, Err("no-gates") | Err("no-circuit")), "{}x{}x{}", n, width, layers);
            let (res, k, groups) = run_wide(&f, &lits, 20);
            let model = res.unwrap().unwrap_or_else(|| panic!("{}x{}x{}: no model", n, width, layers));
            assert_eq!(groups, width * layers);
            assert!(k <= bits, "{}x{}x{}: {} inputs", n, width, layers, k);
            assert!(crate::freewalk::satisfies(&model, &lits));
        }
    }

    #[test]
    fn a_circuit_no_input_fits_gives_no_answer() {
        // one output bit flipped: either the constants leave some gate no
        // row, or every input value is tried and none survives
        let mut none = 0;
        for seed in 1..=6u64 {
            let (cl, _) = circuit(4, 2, 2, 0x3c, seed, true);
            let (f, lits) = formula(&cl);
            match run_wide(&f, &lits, 20).0 {
                Err("no-rows") | Ok(None) => none += 1,
                // (a flipped output can be the output of another input)
                Ok(Some(model)) => assert!(crate::freewalk::satisfies(&model, &lits)),
                Err(why) => panic!("seed {}: {}", seed, why),
            }
        }
        assert!(none >= 1);
    }

    #[test]
    fn the_literals_of_a_group_in_any_order_and_a_clause_twice() {
        let (mut cl, _) = circuit(4, 2, 2, 0x6b, 5, false);
        // every clause rotated by its number, and every tenth one twice
        let mut twice = Vec::new();
        for (i, c) in cl.iter_mut().enumerate() {
            let r = i % c.len();
            c.rotate_left(r);
            if i % 10 == 0 {
                twice.push(c.clone());
            }
        }
        cl.extend(twice);
        let (f, lits) = formula(&cl);
        let (res, _, groups) = run_wide(&f, &lits, 20);
        assert_eq!(groups, 4);
        assert!(crate::freewalk::satisfies(&res.unwrap().expect("a model"), &lits));
    }

    #[test]
    fn a_group_with_too_few_clauses_is_no_gate_and_the_reading_is_the_old_one() {
        // a relation with one clause of every gate taken out: fewer than
        // the 2^(k-1) different clauses a determined variable needs is not
        // the case here (239 of 240), so the gate is still read; with half
        // of them taken out it is not
        let (cl, _) = circuit(4, 2, 2, 0x6b, 5, false);
        let thinned: Vec<Vec<i32>> = cl.iter().enumerate().filter(|(i, c)| c.len() == 1 || i % 2 == 0).map(|(_, c)| c.clone()).collect();
        let (f, lits) = formula(&thinned);
        let mut work = 0u64;
        let stop = AtomicBool::new(false);
        let wide = look_within(&f, u64::MAX, &mut work, &stop).unwrap();
        assert!(wide.is_empty());
        assert!(work > 0);
        // the plan with an empty look is the plan without one, to the tick
        let (mut a, mut b) = (0u64, 0u64);
        let with = plan_with(&f, &lits, 20, u64::MAX, &mut a, &stop, wide).err();
        let without = plan(&f, &lits, 20, u64::MAX, &mut b, &stop).err();
        assert_eq!((with, a), (without, b));
        // a formula with gates of at most six variables only: the look ends
        // at its count of the clause lengths
        let mut cl = and(5, 1, 2);
        cl.extend(xor(6, 5, 3));
        cl.push(vec![6]);
        let (f, _) = formula(&cl);
        let mut work = 0u64;
        assert!(look_within(&f, u64::MAX, &mut work, &stop).unwrap().is_empty());
        assert_eq!(work, f.len() as u64 / 32 + 1);
    }

    #[test]
    fn a_parity_constraint_of_eight_variables_written_out_is_a_group() {
        // x1 xor ... xor x8 = 0 as 128 clauses of eight literals; x1..x6
        // fixed by unit clauses: four rows are left, x7 is the input and x8
        // follows it
        let mut cl: Vec<Vec<i32>> = Vec::new();
        for a in 0..256u32 {
            if a.count_ones() % 2 == 1 {
                cl.push((0..8).map(|j| if a >> j & 1 == 1 { -(j + 1) } else { j + 1 }).collect());
            }
        }
        for v in 1..=6 {
            cl.push(vec![if v % 2 == 0 { v } else { -v }]);
        }
        let (f, lits) = formula(&cl);
        let (res, k, groups) = run_wide(&f, &lits, 20);
        assert_eq!((groups, k), (1, 1));
        assert!(crate::freewalk::satisfies(&res.unwrap().expect("a model"), &lits));
    }

    #[test]
    fn gates_of_both_kinds_in_one_circuit() {
        // a layer of 4-input 4-output relations, then AND and XOR gates of
        // three variables over their outputs, the last of them fixed
        let (mut cl, bits) = circuit(4, 2, 1, 0xd2, 3, false);
        // (drop the unit clauses of the relations' outputs: 9..16)
        cl.retain(|c| c.len() > 1);
        let value: Vec<bool> = {
            // evaluate the layer for the secret by brute force over the relation
            let (f, lits) = formula(&{
                let mut c = cl.clone();
                for i in 0..bits {
                    c.push(vec![if 0xd2u64 >> i & 1 == 1 { i as i32 + 1 } else { -(i as i32 + 1) }]);
                }
                c
            });
            run_wide(&f, &lits, 20).0.unwrap().expect("the layer's value")
        };
        let mut next = 16;
        let mut outs = Vec::new();
        for i in 0..4 {
            let (a, b, c) = (9 + i, 13 + i, 9 + (i + 1) % 4);
            next += 1;
            cl.extend(and(next, a, b));
            next += 1;
            cl.extend(xor(next, next - 1, c));
            outs.push((next, (value[a as usize] && value[b as usize]) ^ value[c as usize]));
        }
        for (o, bit) in outs {
            cl.push(vec![if bit { o } else { -o }]);
        }
        let (f, lits) = formula(&cl);
        // without the look the relations' variables are all inputs (the
        // clauses of eight literals are only checked): too many for a cut
        // of eight
        assert!(matches!(run_all(&f, &lits, 8).0, Err("no-circuit") | Err("too-many-inputs")));
        let (res, k, groups) = run_wide(&f, &lits, 8);
        assert_eq!(groups, 2);
        assert!(k <= bits);
        assert!(crate::freewalk::satisfies(&res.unwrap().expect("a model"), &lits));
    }

    #[test]
    fn the_look_stops_at_its_work_limit_and_at_a_termination_request() {
        let (cl, _) = circuit(4, 2, 2, 0x6b, 5, false);
        let (f, lits) = formula(&cl);
        let go = AtomicBool::new(false);
        let mut whole = 0u64;
        assert!(!look_within(&f, u64::MAX, &mut whole, &go).unwrap().is_empty());
        let mut read = 0;
        for limit in 0..whole + 3 {
            let mut work = 0u64;
            match look_within(&f, limit, &mut work, &go) {
                Err("limit") => assert!(work <= limit && limit < whole, "limit {}: {} ticks of work", limit, work),
                Err(why) => panic!("limit {}: {}", limit, why),
                Ok(w) => {
                    assert!(!w.is_empty() && work == whole && limit >= whole, "limit {}", limit);
                    read += 1;
                }
            }
        }
        assert_eq!(read, 3);
        // the look and the plan under one limit: never past it
        let mut total = whole;
        plan_with(&f, &lits, 20, u64::MAX, &mut total, &go, look_within(&f, u64::MAX, &mut 0, &go).unwrap()).unwrap();
        for limit in (0..total + 3).step_by(7) {
            let mut work = 0u64;
            let Ok(wide) = look_within(&f, limit, &mut work, &go) else { continue };
            match plan_with(&f, &lits, 20, limit, &mut work, &go, wide) {
                Err("limit") => assert!(work <= limit, "limit {}: {} ticks of work", limit, work),
                Err(why) => panic!("limit {}: {}", limit, why),
                Ok(_) => assert!(work == total && limit >= total, "limit {}: {} ticks of work", limit, work),
            }
        }
        // a termination request: no work at all
        let stop = AtomicBool::new(true);
        let mut work = 0u64;
        assert!(matches!(look_within(&f, u64::MAX, &mut work, &stop), Err("limit")));
        assert_eq!(work, 0);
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
