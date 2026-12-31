//! Not in kissat. The Karatsuba step of the structure pass (bead
//! SAT-playground-skz.28, 2026-11-30; `structkara`, off by default).
//!
//! The `lec_mult` formulas of the 2024 track ask whether two multiplier
//! circuits give the same product. The arithmetic pass (`structarith.rs`)
//! settles that when both circuits only add up the same small products
//! (one and gate for every pair of input bits). One of the generator's four
//! designs is Karatsuba's: split both numbers in a high and a low half,
//! x = a|b and y = c|d, and make three products instead of four,
//!
//!     x*y = ac * 2^(2h) + ((a+b)*(c+d) - ac - bd) * 2^h + bd,
//!
//! again inside each of the three until the pieces have three bits or
//! fewer. The arithmetic pass gives every signal one weight and one sign,
//! and here ac and bd are each read at two weights, once negated; and the
//! middle product multiplies sums, which no chain of additions reaches.
//!
//! This step runs when the arithmetic pass has declined. It knows the
//! circuit the generator builds (Transalg, `SemanticLibrary.cpp`:
//! `KaratsubaMultiply`, `SimpleSum`, `sub`, and the plain designs
//! `ColumnMultiply`, `WallaceMultiply`, `DaddaMultiply`) and does four things:
//!
//! 1. *Reads the file* as an and-inverter graph with one xor a compared bit
//!    and one long clause, and finds the two input words by simulation (two
//!    input bits at a time: a product lights exactly one output bit).
//! 2. *Builds the expected circuit* for the two word lengths, every adder
//!    cell named, and *lays it over the file*: a cell's output is a signal
//!    of the file only if that signal is built from the file's signals of
//!    the cell's inputs and is exactly the cell's function of them (a truth
//!    table over the cut; simulation only narrows the search). Any miss, or
//!    two signals for one, and the step declines.
//! 3. *Checks the argument in integers* (checked 128-bit arithmetic), with
//!    nothing written yet:
//!    - every adder cell says "inputs = sum + 2 carry";
//!    - for every split, the product fact: the bits of (a+b) times the bits
//!      of (c+d), added up with their weights, are the four products ac,
//!      ad, bc, bd. It is "word(a+b) = word(a) + word(b)" multiplied by one
//!      bit of the other factor at a time;
//!    - the generator subtracts by adding a complement and dropping the
//!      carry, so a subtraction leaves "result = difference + 2^m (two
//!      dropped carries - 1)"; the difference is a sum of products with a
//!      total under 2^m, so the bracket is zero (and the same for the carry
//!      out of a result's top bit);
//!    - then each side's result is the same weighted sum of products of
//!      input bits, and the two results are equal bit by bit.
//! 4. *Writes the same steps to the proof* (VeriPB: `red` for the names of
//!    dropped carries and of products no gate computes, `pbc` with a case
//!    split for a cell, three lines for a multiplication by a bit, `pol` to
//!    add, weaken and divide) and hands the solver one unit clause a
//!    compared bit: "this pair does not differ".
//!
//! The reading is a guess from the generator's source; what is derived
//! rests on the cells' exact truth tables and on the integer check, and
//! with a proof file on VeriPB. `tools/karatsuba_toy.py` is the step's
//! mirror (the same circuit, the same proof, in Python) and makes the
//! tests' formulas.
//!
//! Work: one clock (`Clock`), the arithmetic pass's own limit; a piece is
//! paid before it is done and refused without room for it. The proof's
//! lines are paid for in the check, the same with a proof file or without.
//! Nothing is paid inside a loop over a hash table.

use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::collections::BTreeMap;
use crate::fixedhash::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};

const F: u32 = 0; // template literals: 2 * node + sign; node 0 is the constant false
const T: u32 = 1;
const WORDS: usize = 8; // 512 simulation patterns a pass
const MAX_INPUTS: usize = 40;
const MAX_GATES: usize = 200_000;
const CONE: usize = 64; // gates of the file under one cell's output
const PAT: [u8; 3] = [0xAA, 0xCC, 0xF0];

type Sim = [u64; WORDS];

fn debug() -> bool {
    std::env::var_os("SAT_STRUCT_DEBUG").is_some()
}

struct Clock<'a> {
    work: &'a mut u64,
    budget: u64,
    stop: &'a AtomicBool,
}

impl<'a> Clock<'a> {
    /// Pay before the work. False: the limit does not cover it, or the
    /// solver was told to stop; the caller ends with nothing derived.
    fn pay(&mut self, n: u64) -> bool {
        if self.stop.load(Ordering::Relaxed) || self.work.saturating_add(n) > self.budget {
            return false;
        }
        *self.work += n;
        true
    }
}

// ---- the file as an and-inverter graph ----------------------------------

struct File {
    vars: usize,
    /// a gate's two inputs as written, (0, 0) for a variable with no gate
    gate: Vec<(i32, i32)>,
    /// gate outputs, inputs before readers
    order: Vec<i32>,
    /// the literal a variable equals once repeated gates are merged
    rep: Vec<i32>,
    /// a kept gate's inputs through `rep`, smaller first
    rgate: Vec<(i32, i32)>,
    table: HashMap<(i32, i32), i32>,
    /// (gate, the literal it repeats), in `order`
    dups: Vec<(i32, i32)>,
    inputs: Vec<i32>,
    /// (literal of the long clause, p, q): the literal is true iff p != q
    compares: Vec<(i32, i32, i32)>,
}

impl File {
    fn rl(&self, l: i32) -> i32 {
        if l > 0 {
            self.rep[l as usize]
        } else {
            -self.rep[(-l) as usize]
        }
    }
}

fn read_file(f: &Formula, ck: &mut Clock) -> Option<File> {
    let m = f.len();
    let vars = f.vars as usize;
    // three clauses a gate, four a compared pair, one long clause: with n
    // inputs, g gates and k pairs, 3 * vars - clauses = 3 n - k - 1
    if vars > MAX_GATES + 2 * MAX_INPUTS || m > 3 * vars || 3 * vars - m > 3 * MAX_INPUTS || 3 * vars - m < 7 {
        return None;
    }
    if !ck.pay(m as u64) {
        return None;
    }
    let mut top: Option<usize> = None;
    let mut nbin = 0usize;
    for i in 0..m {
        if f.taut[i] || f.dup[i] {
            return None;
        }
        match f.clause(i).len() {
            2 => nbin += 1,
            3 => {}
            0 | 1 => return None,
            _ => {
                if top.is_some() {
                    return None;
                }
                top = Some(i);
            }
        }
    }
    let top = top?;
    // tables a variable and a clause: asked of the memory guard and paid
    // before they are made
    let bytes = 400 * vars as u64 + 48 * m as u64;
    if crate::room::ask(bytes).is_err() || !ck.pay(3 * m as u64 + 4 * vars as u64) {
        return None;
    }
    let mut bins: HashSet<(i32, i32)> = HashSet::with_capacity_and_hasher(nbin, Default::default());
    for i in 0..m {
        let c = f.clause(i);
        if c.len() == 2 {
            let p = if c[0] < c[1] { (c[0], c[1]) } else { (c[1], c[0]) };
            if !bins.insert(p) {
                return None;
            }
        }
    }
    let mut gate = vec![(0i32, 0i32); vars + 1];
    let mut ngates = 0usize;
    let mut rest: Vec<([i32; 3], [i32; 3])> = Vec::new();
    for i in 0..m {
        let c = f.clause(i);
        if c.len() != 3 {
            continue;
        }
        let mut found = false;
        for k in 0..3 {
            let o = c[k];
            if o <= 0 {
                continue;
            }
            let (a, b) = (-c[(k + 1) % 3], -c[(k + 2) % 3]);
            let has = |x: i32| bins.contains(&if -o < x { (-o, x) } else { (x, -o) });
            if a.abs() != o && b.abs() != o && has(a) && has(b) {
                if gate[o as usize] != (0, 0) {
                    return None;
                }
                gate[o as usize] = (a, b);
                ngates += 1;
                found = true;
                break;
            }
        }
        if !found {
            let mut v = [c[0].abs(), c[1].abs(), c[2].abs()];
            v.sort_unstable();
            rest.push((v, [c[0], c[1], c[2]]));
        }
    }
    if nbin != 2 * ngates || rest.len() % 4 != 0 || ngates == 0 || ngates > MAX_GATES {
        return None;
    }
    // what is left are the compares: four clauses over the same three
    // variables that say "one is the xor of the other two", or its
    // complement
    rest.sort_unstable();
    let mut group_of = vec![u32::MAX; vars + 1];
    let mut groups: Vec<([i32; 3], bool)> = Vec::new();
    for g in rest.chunks(4) {
        let v = g[0].0;
        if v[0] == v[1] || v[1] == v[2] || g.iter().any(|c| c.0 != v) {
            return None;
        }
        let odd = |c: &[i32; 3]| c.iter().filter(|&&l| l < 0).count() % 2 == 1;
        let par = odd(&g[0].1);
        if g.iter().any(|c| odd(&c.1) != par) || (1..4).any(|i| g[i].1 == g[i - 1].1) {
            return None;
        }
        for &x in &v {
            if group_of[x as usize] != u32::MAX {
                group_of[x as usize] = u32::MAX - 1; // in two compares: no compare variable
            } else {
                group_of[x as usize] = groups.len() as u32;
            }
        }
        // an odd number of negations in every clause: v0 xor v1 xor v2 = 0
        groups.push((v, !par));
    }
    let mut used = vec![false; vars + 1];
    for o in 1..=vars {
        let (a, b) = gate[o];
        if a != 0 {
            used[a.unsigned_abs() as usize] = true;
            used[b.unsigned_abs() as usize] = true;
        }
    }
    let long = f.clause(top);
    if long.len() != groups.len() {
        return None;
    }
    let mut compares = Vec::with_capacity(long.len());
    let mut taken = vec![false; groups.len()];
    for &xl in long {
        let xv = xl.unsigned_abs() as usize;
        let gi = group_of[xv];
        if gi >= u32::MAX - 1 || taken[gi as usize] || gate[xv] != (0, 0) || used[xv] {
            return None;
        }
        taken[gi as usize] = true;
        let (v, even) = groups[gi as usize];
        let others: Vec<i32> = v.iter().copied().filter(|&u| u as usize != xv).collect();
        // the variable is p xor q xor even; the literal is true iff P != Q
        let (p, q) = (others[0], others[1]);
        compares.push((xl, p, if even != (xl < 0) { -q } else { q }));
        used[p as usize] = true;
        used[q as usize] = true;
    }
    let mut inputs = Vec::new();
    for v in 1..=vars {
        if used[v] && gate[v] == (0, 0) {
            if group_of[v] != u32::MAX && taken.get(group_of[v] as usize).copied().unwrap_or(false) && long.iter().any(|&l| l.unsigned_abs() as usize == v) {
                return None;
            }
            inputs.push(v as i32);
        }
    }
    if inputs.len() > MAX_INPUTS || inputs.len() < 6 || compares.len() != inputs.len() {
        return None;
    }
    // an order in which every gate comes after its inputs
    if !ck.pay(4 * ngates as u64) {
        return None;
    }
    let mut state = vec![0u8; vars + 1];
    let mut order: Vec<i32> = Vec::with_capacity(ngates);
    let mut stack: Vec<(i32, bool)> = Vec::new();
    for v in 1..=vars {
        if gate[v] == (0, 0) || state[v] != 0 {
            continue;
        }
        stack.push((v as i32, false));
        while let Some((u, done)) = stack.pop() {
            let ui = u as usize;
            if done {
                state[ui] = 2;
                order.push(u);
                continue;
            }
            if state[ui] != 0 {
                continue;
            }
            state[ui] = 1;
            stack.push((u, true));
            let (a, b) = gate[ui];
            for w in [a.abs(), b.abs()] {
                let wi = w as usize;
                if gate[wi] == (0, 0) || state[wi] == 2 {
                    continue;
                }
                if state[wi] == 1 {
                    return None; // a loop: no circuit
                }
                stack.push((w, false));
            }
        }
    }
    // repeated gates merged (the two sides both make the small products)
    let mut file = File { vars, gate, order, rep: (0..=vars as i32).collect(), rgate: vec![(0, 0); vars + 1], table: HashMap::with_capacity_and_hasher(ngates, Default::default()), dups: Vec::new(), inputs, compares };
    for i in 0..file.order.len() {
        let o = file.order[i];
        let (a, b) = file.gate[o as usize];
        let (ra, rb) = (file.rl(a), file.rl(b));
        if ra == -rb {
            return None;
        }
        if ra == rb {
            file.rep[o as usize] = ra;
            file.dups.push((o, ra));
            continue;
        }
        let key = if ra < rb { (ra, rb) } else { (rb, ra) };
        match file.table.get(&key) {
            Some(&r) => {
                file.rep[o as usize] = r;
                file.dups.push((o, r));
            }
            None => {
                file.table.insert(key, o);
                file.rgate[o as usize] = key;
            }
        }
    }
    Some(file)
}

fn simulate(file: &File, invals: &[Sim]) -> Vec<Sim> {
    let mut val = vec![[0u64; WORDS]; file.vars + 1];
    for (i, &v) in file.inputs.iter().enumerate() {
        val[v as usize] = invals[i];
    }
    for &o in &file.order {
        let (a, b) = file.gate[o as usize];
        let (va, vb) = (val[a.unsigned_abs() as usize], val[b.unsigned_abs() as usize]);
        let mut r = [0u64; WORDS];
        for w in 0..WORDS {
            r[w] = (if a < 0 { !va[w] } else { va[w] }) & (if b < 0 { !vb[w] } else { vb[w] });
        }
        val[o as usize] = r;
    }
    val
}

fn bit(s: &Sim, p: usize) -> bool {
    (s[p / 64] >> (p % 64)) & 1 == 1
}

/// The first side of every compared pair, turned so that it is 0 when
/// every input is 0 (pattern 0 of every pass).
fn outputs(file: &File, val: &[Sim]) -> Vec<Sim> {
    file.compares
        .iter()
        .map(|&(_, p, _)| {
            let mut s = val[p.unsigned_abs() as usize];
            if bit(&s, 0) {
                for w in s.iter_mut() {
                    *w = !*w;
                }
            }
            s
        })
        .collect()
}

struct Words {
    xs: Vec<i32>,
    ys: Vec<i32>,
}

/// The two input words, low bit first, by simulation: two input bits at a
/// time light one output bit when they are of different words and none
/// when of the same. A guess; the laying-over that follows is the test.
fn read_words(file: &File, ck: &mut Clock) -> Option<Words> {
    let n = file.inputs.len();
    let k = file.compares.len();
    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(n * (n - 1) / 2);
    for i in 0..n {
        for j in i + 1..n {
            pairs.push((i, j));
        }
    }
    let per = WORDS * 64 - 1;
    let pass_cost = (file.order.len() * WORDS + k * WORDS * 64) as u64;
    // lit[i][j]: the output a pair lights (k: none)
    let mut lit = vec![vec![k; n]; n];
    for chunk in pairs.chunks(per) {
        if !ck.pay(pass_cost) {
            return None;
        }
        let mut invals = vec![[0u64; WORDS]; n];
        for (b, &(i, j)) in chunk.iter().enumerate() {
            let p = b + 1;
            invals[i][p / 64] |= 1 << (p % 64);
            invals[j][p / 64] |= 1 << (p % 64);
        }
        let val = simulate(file, &invals);
        let outs = outputs(file, &val);
        for (b, &(i, j)) in chunk.iter().enumerate() {
            let mut found = k;
            for (o, s) in outs.iter().enumerate() {
                if bit(s, b + 1) {
                    if found != k {
                        return None;
                    }
                    found = o;
                }
            }
            lit[i][j] = found;
            lit[j][i] = found;
        }
    }
    // two words: bits of one light nothing together
    let side: Vec<bool> = (0..n).map(|j| j != 0 && lit[0][j] != k).collect();
    for i in 0..n {
        for j in i + 1..n {
            if (lit[i][j] != k) != (side[i] != side[j]) {
                return None;
            }
        }
    }
    let xa: Vec<usize> = (0..n).filter(|&i| !side[i]).collect();
    let ya: Vec<usize> = (0..n).filter(|&i| side[i]).collect();
    if xa.len() < 3 || ya.len() < 3 {
        return None;
    }
    let mut count = vec![0usize; k + 1];
    for &u in &xa {
        for &v in &ya {
            count[lit[u][v]] += 1;
        }
    }
    // a corner: the one pair that lights an output alone (the two low bits,
    // or the two high ones; told apart below)
    let mut corner = None;
    'find: for &u in &xa {
        for &v in &ya {
            if count[lit[u][v]] == 1 {
                corner = Some((u, v));
                break 'find;
            }
        }
    }
    let (u0, v0) = corner?;
    let second = |own: &[usize], first: usize, other: usize| -> Option<usize> {
        let mut found = None;
        for &u in own {
            if u != first && count[lit[u][other]] == 2 {
                if found.is_some() {
                    return None;
                }
                found = Some(u);
            }
        }
        found
    };
    let u1 = second(&xa, u0, v0)?;
    let v1 = second(&ya, v0, u0)?;
    let chain = |own: &[usize], first: usize, other0: usize, other1: usize| -> Option<Vec<usize>> {
        let mut out = vec![first];
        while out.len() < own.len() {
            let want = lit[*out.last().unwrap()][other1];
            let mut nx = None;
            for &u in own {
                if lit[u][other0] == want {
                    nx = Some(u);
                }
            }
            let nx = nx?;
            if out.contains(&nx) {
                return None;
            }
            out.push(nx);
        }
        Some(out)
    };
    let mut xo = chain(&xa, u0, v0, v1)?;
    let mut yo = chain(&ya, v0, u0, u1)?;
    let (nx, ny) = (xo.len(), yo.len());
    if k != nx + ny {
        return None;
    }
    // the output of each weight, as numbered from this corner
    let mut wout = vec![k; nx + ny];
    for i in 0..nx {
        wout[i] = lit[xo[i]][yo[0]];
    }
    for j in 1..ny {
        wout[nx - 1 + j] = lit[xo[nx - 1]][yo[j]];
    }
    let mut seen = vec![false; k];
    for &o in &wout[..nx + ny - 1] {
        if o >= k || seen[o] {
            return None;
        }
        seen[o] = true;
    }
    wout[nx + ny - 1] = (0..k).find(|&o| !seen[o])?;
    // one pass more: pattern 1 sets the corner's four bits (3 times 3 is 9:
    // weights 0 and 3 from the low corner, the top two from the high one),
    // the rest are random and must give the product
    if !ck.pay(pass_cost + (WORDS * 64 * (nx + ny)) as u64) {
        return None;
    }
    let mut invals = vec![[0u64; WORDS]; n];
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for iv in invals.iter_mut() {
        for w in iv.iter_mut() {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *w = state & !3;
        }
    }
    for &i in &[xo[0], xo[1], yo[0], yo[1]] {
        invals[i][0] |= 2;
    }
    let val = simulate(file, &invals);
    let outs = outputs(file, &val);
    let lit1: Vec<usize> = (0..k).filter(|&o| bit(&outs[o], 1)).collect();
    let mut low = vec![wout[0], wout[3]];
    low.sort_unstable();
    // (from the high corner the numbering runs down: 9 * 2^(n+m-4) lights the top output and number 2)
    let mut high = vec![wout[2], wout[nx + ny - 1]];
    high.sort_unstable();
    if lit1 == high && lit1 != low {
        xo.reverse();
        yo.reverse();
        wout[..nx + ny - 1].reverse();
    } else if lit1 != low {
        return None;
    }
    for p in 2..WORDS * 64 {
        let word = |o: &[usize]| -> u128 { o.iter().enumerate().fold(0u128, |a, (i, &u)| a | ((bit(&invals[u], p) as u128) << i)) };
        let prod = word(&xo) * word(&yo);
        for (w, &o) in wout.iter().enumerate() {
            if bit(&outs[o], p) != ((prod >> w) & 1 == 1) {
                return None;
            }
        }
    }
    let xs: Vec<i32> = xo.iter().map(|&i| file.inputs[i]).collect();
    let ys: Vec<i32> = yo.iter().map(|&i| file.inputs[i]).collect();
    Some(Words { xs, ys })
}

// ---- the expected circuit -------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Carry {
    Lit(u32),
    Fresh(u32),
}

#[derive(Clone)]
struct TCell {
    ins: Vec<u32>,
    s: u32,
    c: Carry,
    block: u32,
    col: u32,
}

/// And-inverter graph with constant folding and one node a function of two
/// literals, with its adder cells named.
#[derive(Clone)]
struct Net {
    ands: Vec<(u32, u32)>,
    table: HashMap<(u32, u32), u32>,
    cells: Vec<TCell>,
    /// a carry no gate computes: the inputs of its cell
    fresh: Vec<Vec<u32>>,
    blocks: u32,
    bad: bool,
}

impl Net {
    fn new() -> Net {
        Net { ands: vec![(0, 0)], table: HashMap::default(), cells: Vec::new(), fresh: Vec::new(), blocks: 0, bad: false }
    }
    fn inp(&mut self) -> u32 {
        self.ands.push((0, 0));
        2 * (self.ands.len() as u32 - 1)
    }
    fn is_and(&self, node: u32) -> bool {
        self.ands[node as usize] != (0, 0)
    }
    fn block(&mut self) -> u32 {
        self.blocks += 1;
        self.blocks - 1
    }
    fn and(&mut self, a: u32, b: u32) -> u32 {
        if a == F || b == F || a == b ^ 1 {
            return F;
        }
        if a == T || a == b {
            return b;
        }
        if b == T {
            return a;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&l) = self.table.get(&key) {
            return l;
        }
        self.ands.push(key);
        let l = 2 * (self.ands.len() as u32 - 1);
        self.table.insert(key, l);
        l
    }
    fn or(&mut self, a: u32, b: u32) -> u32 {
        self.and(a ^ 1, b ^ 1) ^ 1
    }
    fn xor(&mut self, a: u32, b: u32) -> u32 {
        if a == F {
            return b;
        }
        if a == T {
            return b ^ 1;
        }
        if b == F {
            return a;
        }
        if b == T {
            return a ^ 1;
        }
        if a == b {
            return F;
        }
        if a == b ^ 1 {
            return T;
        }
        let p = self.and(a, b ^ 1);
        let q = self.and(a ^ 1, b);
        self.and(p ^ 1, q ^ 1) ^ 1
    }
    fn xor3(&mut self, a: u32, b: u32, c: u32) -> u32 {
        let t = self.xor(a, b);
        self.xor(t, c)
    }
    fn maj(&mut self, a: u32, b: u32, c: u32) -> u32 {
        let mut ins = [a, b, c];
        ins.sort_unstable();
        if ins[0] == F {
            return self.and(ins[1], ins[2]);
        }
        if ins[0] == T {
            return self.or(ins[1], ins[2]);
        }
        if ins[1] == T {
            return self.or(ins[0], ins[2]);
        }
        let ab = self.and(a, b);
        let aob = self.or(a, b);
        let c2 = self.and(c, aob);
        self.or(ab, c2)
    }
    fn sum_of(&mut self, ins: &[u32]) -> u32 {
        if ins.len() == 3 {
            self.xor3(ins[0], ins[1], ins[2])
        } else {
            self.xor(ins[0], ins[1])
        }
    }
    fn carry_of(&mut self, ins: &[u32]) -> u32 {
        if ins.len() == 3 {
            self.maj(ins[0], ins[1], ins[2])
        } else {
            self.and(ins[0], ins[1])
        }
    }
    /// The carry of a cell whose carry no gate computes: a literal when it
    /// folds, a name of its own otherwise.
    fn dropped(&mut self, ins: &[u32]) -> Carry {
        let ones = ins.iter().filter(|&&l| l == T).count();
        let rest: Vec<u32> = ins.iter().copied().filter(|&l| l > T).collect();
        if ones + rest.len() <= 1 {
            return Carry::Lit(F);
        }
        if ones >= 2 {
            return Carry::Lit(T);
        }
        if ones == 1 && rest.len() == 1 {
            return Carry::Lit(rest[0]);
        }
        self.fresh.push(ins.iter().copied().filter(|&l| l != F).collect());
        Carry::Fresh(self.fresh.len() as u32 - 1)
    }
    fn cell(&mut self, ins: &[u32], s: u32, c: Carry, block: u32, col: usize) {
        self.cells.push(TCell { ins: ins.to_vec(), s, c, block, col: col as u32 });
    }
}

fn strip(mut bits: Vec<u32>) -> Vec<u32> {
    while bits.len() > 1 && *bits.last().unwrap() == F {
        bits.pop();
    }
    if bits.is_empty() {
        bits.push(F);
    }
    bits
}

/// `SimpleSum`: a ripple adder, the longer word first; one bit more than
/// the longer word unless `cut` shortens it. The second value is the carry
/// out of the last cell when the result is cut.
fn simple_sum(net: &mut Net, x: &[u32], y: &[u32], cut: Option<usize>, block: u32) -> (Vec<u32>, Option<Carry>) {
    let (x, y) = if x.len() < y.len() { (y, x) } else { (x, y) };
    let (xs, ys) = (x.len(), y.len());
    let rs = cut.map_or(xs + 1, |b| b.min(xs + 1));
    let mut res = vec![F; rs];
    let mut carry = vec![F; rs.saturating_sub(1)];
    let mut top = None;
    for i in 0..rs.min(xs) {
        let ins: Vec<u32> = if i == 0 {
            vec![x[0], y[0]]
        } else if i < ys {
            vec![x[i], y[i], carry[i - 1]]
        } else {
            vec![x[i], carry[i - 1]]
        };
        let s = net.sum_of(&ins);
        res[i] = s;
        if i + 1 < rs {
            let c = net.carry_of(&ins);
            carry[i] = c;
            net.cell(&ins, s, Carry::Lit(c), block, i);
        } else {
            let c = net.dropped(&ins);
            top = Some(c);
            net.cell(&ins, s, c, block, i);
        }
    }
    if rs > xs {
        res[xs] = carry[xs - 1];
    }
    (strip(res), top)
}

#[derive(Clone)]
struct SubInfo {
    r: Vec<u32>,
    k_neg: Carry,
    k_add: Carry,
    m: u32,
    neg_block: u32,
    add_block: u32,
}

/// `sub`: x - y as x + (not y + 1), every sum cut to the width of x.
fn sub(net: &mut Net, x: &[u32], y: &[u32]) -> SubInfo {
    let (xs, ys) = (x.len(), y.len());
    if xs < ys {
        net.bad = true;
    }
    let y_inv: Vec<u32> = (0..xs).map(|i| if i < ys { y[i] ^ 1 } else { T }).collect();
    let (nb, ab) = (net.block(), net.block());
    let (t, k2) = simple_sum(net, &y_inv, &[T], Some(xs), nb);
    let (r, k1) = simple_sum(net, x, &t, Some(xs), ab);
    SubInfo { r, k_neg: k2.unwrap_or(Carry::Lit(F)), k_add: k1.unwrap_or(Carry::Lit(F)), m: xs as u32, neg_block: nb, add_block: ab }
}

fn column(net: &mut Net, x: &[u32], y: &[u32], block: u32) -> Vec<u32> {
    let (xs, ys) = (x.len(), y.len());
    let mut mm = vec![vec![F; xs]; ys];
    for i in 0..ys {
        for j in 0..xs {
            mm[i][j] = net.and(x[j], y[i]);
        }
    }
    let mut mult = vec![F; xs + ys];
    mult[..xs].copy_from_slice(&mm[0]);
    for i in 1..ys {
        let ins = [mult[i], mm[i][0]];
        let mut c = net.and(ins[0], ins[1]);
        let s = net.xor(ins[0], ins[1]);
        net.cell(&ins, s, Carry::Lit(c), block, i);
        mult[i] = s;
        for j in i + 1..xs + i {
            let ins = [mult[j], mm[i][j - i], c];
            let nc = net.maj(ins[0], ins[1], ins[2]);
            let s = net.xor3(ins[0], ins[1], ins[2]);
            net.cell(&ins, s, Carry::Lit(nc), block, j);
            mult[j] = s;
            c = nc;
        }
        mult[xs + i] = c;
    }
    strip(mult)
}

fn wallace(net: &mut Net, x: &[u32], y: &[u32], block: u32) -> Vec<u32> {
    let (xs, ys) = (x.len(), y.len());
    let size = xs + ys;
    let mut rows: Vec<Vec<u32>> = Vec::with_capacity(ys);
    for i in 0..ys {
        let mut row = vec![F; size];
        for j in 0..xs {
            row[i + j] = net.and(x[j], y[i]);
        }
        rows.push(row);
    }
    while rows.len() > 2 {
        let mut new: Vec<Vec<u32>> = Vec::new();
        let mut i = 0;
        while i + 2 < rows.len() {
            let mut r1 = vec![F; size];
            let mut r2 = vec![F; size];
            for j in 0..size {
                let ins = [rows[i][j], rows[i + 1][j], rows[i + 2][j]];
                let cur = net.xor3(ins[0], ins[1], ins[2]);
                r1[j] = cur;
                let nxt = if j != size - 1 {
                    let c = net.maj(ins[0], ins[1], ins[2]);
                    r2[j + 1] = c;
                    Carry::Lit(c)
                } else {
                    net.dropped(&ins)
                };
                net.cell(&ins, cur, nxt, block, j);
            }
            new.push(r1);
            new.push(r2);
            i += 3;
        }
        for k in 0..rows.len() % 3 {
            new.push(rows[rows.len() - k - 1].clone());
        }
        rows = new;
    }
    if rows.len() == 2 {
        let mut out = vec![F; size];
        let mut c = F;
        for i in 0..size {
            let ins = [c, rows[0][i], rows[1][i]];
            out[i] = net.xor3(ins[0], ins[1], ins[2]);
            if i != size - 1 {
                let nc = net.maj(ins[0], ins[1], ins[2]);
                net.cell(&ins, out[i], Carry::Lit(nc), block, i);
                c = nc;
            } else {
                let nc = net.dropped(&ins);
                net.cell(&ins, out[i], nc, block, i);
            }
        }
        rows = vec![out];
    }
    strip(rows.swap_remove(0))
}

fn dadda(net: &mut Net, x: &[u32], y: &[u32], block: u32) -> Vec<u32> {
    let (xs, ys) = (x.len(), y.len());
    let size = xs + ys;
    let mut cols: Vec<Vec<u32>> = vec![Vec::new(); size];
    for i in 0..ys {
        for j in 0..xs {
            let p = net.and(x[j], y[i]);
            cols[i + j].push(p);
        }
    }
    let mut ds = vec![2usize];
    while (ds[ds.len() - 1] * 3) / 2 < xs.min(ys) {
        let d = (ds[ds.len() - 1] * 3) / 2;
        ds.push(d);
    }
    while let Some(lim) = ds.pop() {
        for i in 0..size {
            while cols[i].len() > lim {
                let k = if cols[i].len() == lim + 1 { 2 } else { 3 };
                let mut ins = Vec::with_capacity(3);
                for _ in 0..k {
                    ins.push(cols[i].pop().unwrap());
                }
                let s = net.sum_of(&ins);
                let c = if i + 1 < size {
                    let c = net.carry_of(&ins);
                    cols[i + 1].push(c);
                    Carry::Lit(c)
                } else {
                    net.dropped(&ins)
                };
                net.cell(&ins, s, c, block, i);
                cols[i].push(s);
            }
        }
    }
    let mut out = vec![F; size];
    let mut cy = F;
    for i in 0..size {
        if cols[i].len() > 2 {
            net.bad = true;
            return out;
        }
        if cols[i].is_empty() {
            out[i] = cy;
            cy = F;
            continue;
        }
        let mut ins = vec![cy];
        ins.extend(cols[i].iter().copied());
        out[i] = net.sum_of(&ins);
        if i + 1 < size {
            let nc = net.carry_of(&ins);
            net.cell(&ins, out[i], Carry::Lit(nc), block, i);
            cy = nc;
        } else {
            let nc = net.dropped(&ins);
            net.cell(&ins, out[i], nc, block, i);
        }
    }
    strip(out)
}

#[derive(Clone)]
struct KNode {
    inner: bool,
    x: Vec<u32>,
    y: Vec<u32>,
    r: Vec<u32>,
    /// the small multiplier's cells, or a split's last adder
    block: u32,
    h: usize,
    a: Vec<u32>,
    b: Vec<u32>,
    c: Vec<u32>,
    d: Vec<u32>,
    sab: Vec<u32>,
    scd: Vec<u32>,
    sab_block: u32,
    scd_block: u32,
    ac: usize,
    bd: usize,
    mid: usize,
    sub1: Option<SubInfo>,
    sub2: Option<SubInfo>,
    k_top: Carry,
    size: usize,
    /// bits of the three terms above the result's width: (weight above it, bit)
    unread: Vec<(u32, u32)>,
}

/// `KaratsubaMultiply`. Children come before their parent in `nodes`; the
/// index of the node made is returned.
fn karatsuba(net: &mut Net, nodes: &mut Vec<KNode>, x: &[u32], y: &[u32], out_bits: Option<usize>) -> usize {
    let empty = Vec::new;
    if x.len() <= 3 && y.len() <= 3 {
        let block = net.block();
        let r = wallace(net, x, y, block);
        nodes.push(KNode { inner: false, x: x.to_vec(), y: y.to_vec(), r, block, h: 0, a: empty(), b: empty(), c: empty(), d: empty(), sab: empty(), scd: empty(), sab_block: 0, scd_block: 0, ac: 0, bd: 0, mid: 0, sub1: None, sub2: None, k_top: Carry::Lit(F), size: 0, unread: Vec::new() });
        return nodes.len() - 1;
    }
    let n = x.len().max(y.len());
    let size = out_bits.map_or(2 * n, |o| o.min(2 * n));
    let h = n / 2;
    let at = |w: &[u32], i: usize| if i < w.len() { w[i] } else { F };
    let a: Vec<u32> = (h..n).map(|i| at(x, i)).collect();
    let b: Vec<u32> = (0..h).map(|i| at(x, i)).collect();
    let c: Vec<u32> = (h..n).map(|i| at(y, i)).collect();
    let d: Vec<u32> = (0..h).map(|i| at(y, i)).collect();
    let ac = karatsuba(net, nodes, &a, &c, None);
    let bd = karatsuba(net, nodes, &b, &d, None);
    let (sab_block, scd_block) = (net.block(), net.block());
    let (sab, _) = simple_sum(net, &a, &b, None, sab_block);
    let (scd, _) = simple_sum(net, &c, &d, None, scd_block);
    let mid = karatsuba(net, nodes, &sab, &scd, None);
    let (rmid, rac, rbd) = (nodes[mid].r.clone(), nodes[ac].r.clone(), nodes[bd].r.clone());
    let sub1 = sub(net, &rmid, &rac);
    let sub2 = sub(net, &sub1.r, &rbd);
    let pt = sub2.r.clone();
    let block = net.block();
    let mut mult = vec![F; size];
    let mut cy = F;
    let mut k_top = Carry::Lit(F);
    for i in 0..size {
        let b1 = at(&rbd, i);
        let b2 = if i >= h { at(&pt, i - h) } else { F };
        let b3 = if i >= 2 * h { at(&rac, i - 2 * h) } else { F };
        // (one chain adds the three terms: below 2h the high product has
        // no bit, from 2h on the low product has none)
        if i >= 2 * h && b1 != F {
            net.bad = true;
        }
        let ins = if i < 2 * h { [b1, b2, cy] } else { [b2, b3, cy] };
        mult[i] = net.xor3(ins[0], ins[1], ins[2]);
        if i != size - 1 {
            let nc = net.maj(ins[0], ins[1], ins[2]);
            net.cell(&ins, mult[i], Carry::Lit(nc), block, i);
            cy = nc;
        } else {
            k_top = net.dropped(&ins);
            net.cell(&ins, mult[i], k_top, block, i);
        }
    }
    let mut unread: Vec<(u32, u32)> = Vec::new();
    for (i, &l) in rbd.iter().enumerate() {
        if i >= size && l != F {
            unread.push(((i - size) as u32, l));
        }
    }
    for (i, &l) in pt.iter().enumerate() {
        if i + h >= size && l != F {
            unread.push(((i + h - size) as u32, l));
        }
    }
    for (i, &l) in rac.iter().enumerate() {
        if i + 2 * h >= size && l != F {
            unread.push(((i + 2 * h - size) as u32, l));
        }
    }
    nodes.push(KNode { inner: true, x: x.to_vec(), y: y.to_vec(), r: strip(mult), block, h, a, b, c, d, sab, scd, sab_block, scd_block, ac, bd, mid, sub1: Some(sub1), sub2: Some(sub2), k_top, size, unread });
    nodes.len() - 1
}

// ---- laying the circuit over the file --------------------------------------

/// The tables of one look at a cone: the gates met so far as (node, truth
/// table, done), and the gates on the way down. Neither ever holds more
/// than `CONE` entries.
struct Look<N> {
    met: Vec<(N, u8, bool)>,
    path: Vec<N>,
}

impl<N: Copy + PartialEq> Look<N> {
    fn new() -> Look<N> {
        Look { met: Vec::with_capacity(CONE), path: Vec::with_capacity(CONE) }
    }
}

/// A node as a function of the given leaves (truth-table bits), or None when
/// its cone reads anything else or holds more than `CONE` gates. `gate`
/// gives a node's two inputs, each as (node, negated), or None for a node
/// that is no gate.
///
/// No function calls itself here. The gates on the way down wait in
/// `look.path`, and a gate is counted when it is first met, before anything
/// below it is looked at: a look meets at most `CONE` gates and takes no
/// stack, however deep the cone is. (It was a function that called itself
/// and counted a gate on the way back up. A chain of 180,000 gates then ran
/// to its end before the first one was counted, and the stack with it.)
fn cone_table<N: Copy + PartialEq>(top: N, leaves: &[(N, u8)], look: &mut Look<N>, gate: impl Fn(N) -> Option<[(N, bool); 2]>) -> Option<u8> {
    if let Some(&(_, t)) = leaves.iter().find(|&&(u, _)| u == top) {
        return Some(t);
    }
    gate(top)?;
    look.met.clear();
    look.path.clear();
    look.met.push((top, 0, false));
    look.path.push(top);
    while let Some(&node) = look.path.last() {
        let ins = gate(node)?;
        let mut table = 0xFFu8;
        let mut below: Option<N> = None;
        for (input, negated) in ins {
            let known = match leaves.iter().find(|&&(u, _)| u == input) {
                Some(&(_, t)) => t,
                None => match look.met.iter().find(|&&(u, _, _)| u == input) {
                    Some(&(_, t, true)) => t,
                    // (met and not done: a gate above this one, which no
                    // circuit has)
                    Some(_) => return None,
                    None => {
                        if look.met.len() >= CONE {
                            return None;
                        }
                        gate(input)?;
                        below = Some(input);
                        break;
                    }
                },
            };
            table &= known ^ if negated { 0xFF } else { 0 };
        }
        match below {
            Some(input) => {
                look.met.push((input, 0, false));
                look.path.push(input);
            }
            None => {
                look.path.pop();
                let at = look.met.iter().position(|&(u, _, _)| u == node)?;
                look.met[at] = (node, table, true);
            }
        }
    }
    look.met.first().map(|&(_, t, _)| t)
}

/// A template node as a function of the given nodes (truth-table bits), or
/// None when it reads anything else. (A cell's output is a handful of gates
/// over the cell's inputs, by how the template is made; the cell's own
/// charge in `lay` covers the look, and `CONE` bounds it.)
fn tmpl_table(net: &Net, node: u32, leaves: &[(u32, u8)], look: &mut Look<u32>) -> Option<u8> {
    cone_table(node, leaves, look, |n| {
        if !net.is_and(n) {
            return None;
        }
        let (a, b) = net.ands[n as usize];
        Some([(a >> 1, a & 1 == 1), (b >> 1, b & 1 == 1)])
    })
}

/// A kept gate of the file as a function of the given variables, or None
/// when its cone leaves them or is larger than `CONE` gates. The caller
/// pays `CONE` for a look before it starts.
fn file_table(file: &File, v: i32, leaves: &[(i32, u8)], look: &mut Look<i32>) -> Option<u8> {
    cone_table(v, leaves, look, |u| {
        let (a, b) = file.rgate[u as usize];
        if a == 0 {
            return None;
        }
        Some([(a.abs(), a < 0), (b.abs(), b < 0)])
    })
}

fn tlit(cand: &[i32], l: u32) -> i32 {
    let r = cand[(l >> 1) as usize];
    if l & 1 == 1 {
        -r
    } else {
        r
    }
}

/// A product node whose two factors have signals: the file's gate over them.
fn map_prod(net: &Net, node: u32, file: &File, cand: &mut [i32]) {
    if cand[node as usize] != 0 || !net.is_and(node) {
        return;
    }
    let (a, b) = net.ands[node as usize];
    let (ra, rb) = (tlit(cand, a), tlit(cand, b));
    if ra == 0 || rb == 0 {
        return;
    }
    if let Some(&g) = file.table.get(&if ra < rb { (ra, rb) } else { (rb, ra) }) {
        cand[node as usize] = g;
    }
}

fn simulate_net(net: &Net, upto: usize, val: &mut Vec<Sim>) {
    for nd in val.len()..upto {
        let (a, b) = net.ands[nd];
        let (va, vb) = (val[(a >> 1) as usize], val[(b >> 1) as usize]);
        let mut r = [0u64; WORDS];
        for w in 0..WORDS {
            r[w] = (if a & 1 == 1 { !va[w] } else { va[w] }) & (if b & 1 == 1 { !vb[w] } else { vb[w] });
        }
        val.push(r);
    }
}

/// Signals for the cells from `from` on, in the order they were made.
/// False: a cell's output has no signal in the file, or two, or the work
/// ran out.
fn lay(net: &Net, from: usize, file: &File, sig: &HashMap<Sim, Vec<i32>>, tsim: &[Sim], cand: &mut [i32], ck: &mut Clock) -> bool {
    let mut look_t: Look<u32> = Look::new();
    let mut look_f: Look<i32> = Look::new();
    for c in &net.cells[from..] {
        if !ck.pay(16) {
            return false;
        }
        for &l in &c.ins {
            if l > T {
                map_prod(net, l >> 1, file, cand);
            }
        }
        let mut nodes: Vec<u32> = c.ins.iter().filter(|&&l| l > T).map(|&l| l >> 1).collect();
        nodes.sort_unstable();
        nodes.dedup();
        if nodes.iter().any(|&n| cand[n as usize] == 0) {
            return false;
        }
        let leaves_t: Vec<(u32, u8)> = nodes.iter().enumerate().map(|(i, &n)| (n, PAT[i])).collect();
        let leaves_f: Vec<(i32, u8)> = nodes.iter().enumerate().map(|(i, &n)| (cand[n as usize].abs(), PAT[i] ^ if cand[n as usize] < 0 { 0xFF } else { 0 })).collect();
        let outs = [c.s, if let Carry::Lit(l) = c.c { l } else { F }];
        for &o in &outs {
            let nd = o >> 1;
            if o <= T || cand[nd as usize] != 0 {
                continue;
            }
            let Some(want) = tmpl_table(net, nd, &leaves_t, &mut look_t) else { return false };
            let Some(list) = sig.get(&tsim[nd as usize]) else { return false };
            let mut hit = 0i32;
            for &r in list {
                if leaves_f.iter().any(|&(u, _)| u == r.abs()) {
                    continue;
                }
                if !ck.pay(CONE as u64) {
                    return false;
                }
                if let Some(t) = file_table(file, r.abs(), &leaves_f, &mut look_f) {
                    if t ^ (if r < 0 { 0xFF } else { 0 }) == want {
                        if hit != 0 {
                            return false; // two signals for one: not read
                        }
                        hit = r;
                    }
                }
            }
            if hit == 0 {
                return false;
            }
            cand[nd as usize] = hit;
        }
    }
    true
}

// ---- the argument, in integers and as a proof --------------------------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Key {
    Const,
    /// the product of two literals no gate computes
    Prod(u32, u32),
    Node(u32),
    Fresh(u32),
}

type Form = BTreeMap<Key, i128>;

struct Ident {
    form: Form,
    ge: u64,
    le: u64,
}

#[derive(Clone)]
struct Pdef {
    key: Key,
    lits: [(u32, u64); 2],
    dand: u64,
    /// the file's gate for this product: (the gate's template literal, id of "z >= g", id of "g >= z")
    link: Option<(u32, u64, u64)>,
}

struct Deriver<'a, 'b> {
    net: &'a Net,
    tr: &'a [i32],
    w: Option<&'a mut Writer>,
    ck: Option<&'a mut Clock<'b>>,
    next_var: i32,
    names: BTreeMap<Key, i32>,
    pdefs: HashMap<(u32, u32), Pdef>,
    units: u64,
    bad: bool,
}

fn fadd(form: &mut Form, key: Key, c: i128, bad: &mut bool) {
    if c == 0 {
        return;
    }
    let old = form.get(&key).copied().unwrap_or(0);
    match old.checked_add(c) {
        Some(0) => {
            form.remove(&key);
        }
        Some(v) => {
            form.insert(key, v);
        }
        None => *bad = true,
    }
}

fn mul(a: i128, b: i128, bad: &mut bool) -> i128 {
    a.checked_mul(b).unwrap_or_else(|| {
        *bad = true;
        0
    })
}

fn pow2(e: usize, bad: &mut bool) -> i128 {
    if e >= 100 {
        *bad = true;
        return 1;
    }
    1i128 << e
}

fn lit_form(l: u32, c: i128, form: &mut Form, bad: &mut bool) {
    if l == F {
    } else if l == T {
        fadd(form, Key::Const, c, bad);
    } else if l & 1 == 1 {
        fadd(form, Key::Const, c, bad);
        fadd(form, Key::Node(l >> 1), -c, bad);
    } else {
        fadd(form, Key::Node(l >> 1), c, bad);
    }
}

fn carry_form(k: Carry, c: i128, form: &mut Form, bad: &mut bool) {
    match k {
        Carry::Lit(l) => lit_form(l, c, form, bad),
        Carry::Fresh(i) => fadd(form, Key::Fresh(i), c, bad),
    }
}

/// c times the product of two literals: a constant, a literal, the gate
/// that computes it, or the name of a product no gate computes.
fn prod_form(net: &Net, lu: u32, lw: u32, c: i128, form: &mut Form, bad: &mut bool) {
    if lu == F || lw == F || lu == lw ^ 1 {
        return;
    }
    if lu == T {
        return lit_form(lw, c, form, bad);
    }
    if lw == T || lu == lw {
        return lit_form(lu, c, form, bad);
    }
    let key = if lu < lw { (lu, lw) } else { (lw, lu) };
    match net.table.get(&key) {
        Some(&g) => lit_form(g, c, form, bad),
        None => fadd(form, Key::Prod(key.0, key.1), c, bad),
    }
}

fn word_form(bits: &[u32], c: i128, form: &mut Form, bad: &mut bool) {
    for (i, &l) in bits.iter().enumerate() {
        let w = mul(c, pow2(i, bad), bad);
        lit_form(l, w, form, bad);
    }
}

fn product_word(net: &Net, xb: &[u32], yb: &[u32], c: i128, form: &mut Form, bad: &mut bool) {
    for (i, &lu) in xb.iter().enumerate() {
        for (j, &lw) in yb.iter().enumerate() {
            let w = mul(c, pow2(i + j, bad), bad);
            prod_form(net, lu, lw, w, form, bad);
        }
    }
}

fn add_form(to: &mut Form, from: &Form, c: i128, bad: &mut bool) {
    for (&k, &v) in from {
        let w = mul(v, c, bad);
        fadd(to, k, w, bad);
    }
}

fn case_split(split: &[i32]) -> Vec<Vec<i32>> {
    let k = split.len();
    let mut out = Vec::with_capacity((2usize << k) - 1);
    for depth in (0..=k).rev() {
        for assign in 0..(1usize << depth) {
            out.push((0..depth).map(|i| if (assign >> i) & 1 == 1 { -split[i] } else { split[i] }).collect());
        }
    }
    out
}

impl<'a, 'b> Deriver<'a, 'b> {
    /// Count the terms of a proof step, and in the check pay for them.
    fn count(&mut self, n: u64) {
        self.units += n;
        if let Some(ck) = self.ck.as_mut() {
            if !ck.pay(n) {
                self.bad = true;
            }
        }
    }
    fn var_of(&mut self, key: Key) -> (i32, bool) {
        match key {
            Key::Node(n) => {
                let r = self.tr[n as usize];
                if r == 0 {
                    self.bad = true;
                    return (1, true);
                }
                (r.abs(), r > 0)
            }
            Key::Const => {
                self.bad = true;
                (1, true)
            }
            _ => {
                if let Some(&v) = self.names.get(&key) {
                    return (v, true);
                }
                self.next_var += 1;
                self.names.insert(key, self.next_var);
                (self.next_var, true)
            }
        }
    }
    fn flit(&mut self, l: u32) -> i32 {
        let (v, pos) = self.var_of(Key::Node(l >> 1));
        if pos != (l & 1 == 1) {
            v
        } else {
            -v
        }
    }
    /// form >= 0 over the file's variables: terms with positive
    /// coefficients on literals, and the right-hand side.
    fn cons(&mut self, form: &Form, sign: i128) -> (Vec<(i128, i32)>, i128) {
        let mut bad = false;
        let mut konst = 0i128;
        let mut acc: BTreeMap<i32, i128> = BTreeMap::new();
        for (&k, &c0) in form {
            let c = mul(c0, sign, &mut bad);
            if k == Key::Const {
                konst = konst.checked_add(c).unwrap_or_else(|| {
                    bad = true;
                    0
                });
                continue;
            }
            let (v, pos) = self.var_of(k);
            let e = acc.entry(v).or_insert(0);
            if pos {
                *e = e.checked_add(c).unwrap_or(0);
            } else {
                konst = konst.checked_add(c).unwrap_or_else(|| {
                    bad = true;
                    0
                });
                *e = e.checked_sub(c).unwrap_or(0);
            }
        }
        let mut rhs = -konst;
        let mut terms = Vec::with_capacity(acc.len());
        for (&v, &c) in &acc {
            if c > 0 {
                terms.push((c, v));
            } else if c < 0 {
                terms.push((-c, -v));
                rhs = rhs.checked_add(-c).unwrap_or_else(|| {
                    bad = true;
                    0
                });
            }
        }
        self.bad |= bad;
        (terms, rhs)
    }
    fn rup(&mut self, clause: &[i32]) -> u64 {
        self.count(clause.len() as u64 + 1);
        match self.w.as_mut() {
            Some(w) if !self.bad => w.rup(clause).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }
    fn red_terms(&mut self, terms: &[(i64, i32)], rhs: i64, var: i32, value: bool) -> u64 {
        self.count(terms.len() as u64 + 2);
        match self.w.as_mut() {
            Some(w) if !self.bad => w.red_terms(terms, rhs, var, value).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }
    fn red_const(&mut self, clause: &[i32], var: i32, value: bool) -> u64 {
        self.count(clause.len() as u64 + 2);
        match self.w.as_mut() {
            Some(w) if !self.bad => w.red_const(clause, var, value).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }
    fn pol(&mut self, tokens: &[String]) -> u64 {
        self.count(tokens.len() as u64 + 1);
        match self.w.as_mut() {
            Some(w) if !self.bad => w.pol(&tokens.join(" ")).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }
    fn pbc_split(&mut self, terms: &[(i128, i32)], rhs: i128, split: &[i32]) -> u64 {
        let sub = case_split(split);
        self.count(terms.len() as u64 + 1 + sub.iter().map(|c| c.len() as u64 + 1).sum::<u64>());
        let small: Option<Vec<(i64, i32)>> = terms.iter().map(|&(c, l)| i64::try_from(c).ok().map(|c| (c, l))).collect();
        let (Some(small), Ok(rhs)) = (small, i64::try_from(rhs)) else {
            self.bad = true;
            return 0;
        };
        match self.w.as_mut() {
            Some(w) if !self.bad => w.pbc(&small, rhs, &sub).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }
    fn next_id(&self) -> u64 {
        self.w.as_ref().map_or(0, |w| w.next_id())
    }
    fn pbc_lines(&mut self, terms: &[(i128, i32)], rhs: i128, lines: &[String], tokens: u64) -> u64 {
        self.count(terms.len() as u64 + 1 + tokens);
        match self.w.as_mut() {
            Some(w) if !self.bad => w.pbc_raw(terms, rhs, lines).unwrap_or_else(|_| {
                self.bad = true;
                0
            }),
            _ => 0,
        }
    }

    /// The name of a carry no gate computes: it is "at least `need` of the
    /// cell's inputs are true".
    fn define_carry(&mut self, k: u32, ins: &[u32]) {
        let ones = ins.iter().filter(|&&l| l == T).count() as i64;
        let lits: Vec<i32> = ins.iter().filter(|&&l| l > T).map(|&l| self.flit(l)).collect();
        let (need, cnt) = (2 - ones, lits.len() as i64);
        let (v, _) = self.var_of(Key::Fresh(k));
        let mut t1 = vec![(need, -v)];
        t1.extend(lits.iter().map(|&l| (1, l)));
        self.red_terms(&t1, need, v, false);
        let mut t2 = vec![(cnt - need + 1, v)];
        t2.extend(lits.iter().map(|&l| (1, -l)));
        self.red_terms(&t2, cnt - need + 1, v, true);
    }

    /// One adder cell: inputs = sum + 2 carry, both ways, each by a case
    /// split over the cell's inputs (under a full assignment of them every
    /// gate of the cell propagates forward, whatever its shape).
    fn cell(&mut self, c: &TCell) -> Option<Ident> {
        let mut form = Form::new();
        let mut bad = false;
        for &l in &c.ins {
            lit_form(l, 1, &mut form, &mut bad);
        }
        lit_form(c.s, -1, &mut form, &mut bad);
        carry_form(c.c, -2, &mut form, &mut bad);
        self.bad |= bad;
        if form.is_empty() {
            return None;
        }
        let mut split: Vec<i32> = c.ins.iter().filter(|&&l| l > T).map(|&l| self.flit(l).abs()).collect();
        split.sort_unstable();
        split.dedup();
        let (t, r) = self.cons(&form, 1);
        let ge = self.pbc_split(&t, r, &split);
        let (t, r) = self.cons(&form, -1);
        let le = self.pbc_split(&t, r, &split);
        Some(Ident { form, ge, le })
    }

    /// The product of two literals as a variable with its three clauses,
    /// and, where the file has a gate for it, "the name equals the gate"
    /// (by a case split over the two factors).
    fn product(&mut self, lu: u32, lw: u32) -> Pdef {
        let key = if lu < lw { (lu, lw) } else { (lw, lu) };
        if let Some(d) = self.pdefs.get(&key) {
            return d.clone();
        }
        if lu <= T || lw <= T || lu >> 1 == lw >> 1 {
            self.bad = true;
        }
        let pk = Key::Prod(key.0, key.1);
        let (v, _) = self.var_of(pk);
        let (f0, f1) = (self.flit(key.0), self.flit(key.1));
        let d0 = self.red_const(&[-v, f0], v, false);
        let d1 = self.red_const(&[-v, f1], v, false);
        let dand = self.red_const(&[v, -f0, -f1], v, true);
        let mut link = None;
        if let Some(&g) = self.net.table.get(&key) {
            let gl = self.flit(g);
            let mut split = vec![f0.abs(), f1.abs()];
            split.sort_unstable();
            let ge = self.pbc_split(&[(1, v), (1, -gl)], 1, &split);
            let le = self.pbc_split(&[(1, -v), (1, gl)], 1, &split);
            link = Some((g, ge, le));
        }
        let d = Pdef { key: pk, lits: [(key.0, d0), (key.1, d1)], dand, link };
        self.pdefs.insert(key, d.clone());
        d
    }

    /// The sum of whole multiples of proven identities.
    fn lincomb(&mut self, parts: &[(&Ident, i128)]) -> Ident {
        let mut form = Form::new();
        let mut bad = false;
        let parts: Vec<(&Ident, i128)> = parts.iter().copied().filter(|&(i, m)| m != 0 && !i.form.is_empty()).collect();
        for &(i, m) in &parts {
            add_form(&mut form, &i.form, m, &mut bad);
        }
        self.bad |= bad;
        if parts.is_empty() {
            return Ident { form, ge: 0, le: 0 };
        }
        let mut ids = [0u64; 2];
        for (side, id) in ids.iter_mut().enumerate() {
            let mut tokens: Vec<String> = Vec::with_capacity(3 * parts.len());
            for (n, &(i, m)) in parts.iter().enumerate() {
                tokens.push((if (m > 0) == (side == 0) { i.ge } else { i.le }).to_string());
                if m.abs() != 1 {
                    tokens.push(m.abs().to_string());
                    tokens.push("*".to_string());
                }
                if n > 0 {
                    tokens.push("+".to_string());
                }
            }
            *id = self.pol(&tokens);
        }
        Ident { form, ge: ids[0], le: ids[1] }
    }

    /// `ident` says sum c * l = 0 over literals l, no constant. The result
    /// says sum c * (l and t) = 0: with t false every product is false,
    /// with t true each is its literal.
    fn mulbit(&mut self, terms: &[(i128, u32)], ident: &Ident, t: u32) -> Ident {
        let mut merged: BTreeMap<u32, i128> = BTreeMap::new();
        let mut bad = false;
        for &(c, l) in terms {
            let e = merged.entry(l).or_insert(0);
            *e = e.checked_add(c).unwrap_or_else(|| {
                bad = true;
                0
            });
        }
        let defs: Vec<(i128, u32, Pdef)> = merged.iter().filter(|&(_, &c)| c != 0).map(|(&l, &c)| (c, l, self.product(l, t))).collect();
        let mut form = Form::new();
        for (c, _, d) in &defs {
            fadd(&mut form, d.key, *c, &mut bad);
        }
        self.bad |= bad;
        if defs.is_empty() {
            // (a sum with nothing to add, x + 0: its identity is 0 = 0 and so is this one)
            return Ident { form, ge: 0, le: 0 };
        }
        let mut ids = [0u64; 2];
        for (side, id) in ids.iter_mut().enumerate() {
            let sign: i128 = if side == 0 { 1 } else { -1 };
            let src = if side == 0 { ident.ge } else { ident.le };
            let of = |d: &Pdef, l: u32| if d.lits[0].0 == l { d.lits[0].1 } else { d.lits[1].1 };
            let mut tok = vec![src.to_string()];
            let mut tok2: Vec<String> = Vec::new();
            for (c, l, d) in &defs {
                let cs = c * sign;
                if cs > 0 {
                    tok.extend([d.dand.to_string(), cs.to_string(), "*".to_string(), "+".to_string()]);
                } else {
                    tok.extend([of(d, *l).to_string(), (-cs).to_string(), "*".to_string(), "+".to_string()]);
                    let first = tok2.is_empty();
                    tok2.extend([of(d, t).to_string(), (-cs).to_string(), "*".to_string()]);
                    if !first {
                        tok2.push("+".to_string());
                    }
                }
            }
            let d1 = self.pol(&tok);
            let d2 = if tok2.is_empty() { None } else { Some(self.pol(&tok2)) };
            let neg = self.next_id();
            let mut lines = vec![format!("pol {} {} + ;", neg, d1)];
            if let Some(d2) = d2 {
                lines.push(format!("pol {} {} + ;", neg, d2));
            }
            lines.push("rup >= 1 ;".to_string());
            let (t_, r_) = self.cons(&form, sign);
            *id = self.pbc_lines(&t_, r_, &lines, 4 * lines.len() as u64);
        }
        let res = Ident { form, ge: ids[0], le: ids[1] };
        // where the file has the product as a gate, the gate takes the name's place
        let links: Vec<(Ident, i128)> = defs
            .iter()
            .filter_map(|(c, _, d)| {
                d.link.map(|(g, ge, le)| {
                    let mut f = Form::new();
                    let mut b = false;
                    fadd(&mut f, d.key, 1, &mut b);
                    lit_form(g, -1, &mut f, &mut b);
                    (Ident { form: f, ge, le }, -*c)
                })
            })
            .collect();
        if links.is_empty() {
            return res;
        }
        let mut parts: Vec<(&Ident, i128)> = vec![(&res, 1)];
        parts.extend(links.iter().map(|(i, m)| (i, *m)));
        self.lincomb(&parts)
    }

    /// `phi` says 2^m * fact + rest = 0 with rest strictly between -2^m and
    /// 2^m whatever its variables are: so fact = 0 (weaken the rest away,
    /// divide by 2^m).
    fn range_fact(&mut self, phi: &Ident, fact: &Form, m: usize) -> Option<Ident> {
        let mut bad = false;
        let p = pow2(m, &mut bad);
        let mut rest = phi.form.clone();
        add_form(&mut rest, fact, -p, &mut bad);
        let (mut lo, mut hi) = (0i128, 0i128);
        for (&k, &c) in &rest {
            if k == Key::Const || c > 0 {
                hi = hi.checked_add(c).unwrap_or_else(|| {
                    bad = true;
                    0
                });
            }
            if k == Key::Const || c < 0 {
                lo = lo.checked_add(c).unwrap_or_else(|| {
                    bad = true;
                    0
                });
            }
        }
        if bad || !(-p < lo && lo <= 0 && 0 <= hi && hi < p) {
            return None;
        }
        let mut weak: Vec<i32> = Vec::new();
        for (&k, _) in &rest {
            if k != Key::Const {
                weak.push(self.var_of(k).0);
            }
        }
        weak.sort_unstable();
        weak.dedup();
        for (&k, _) in fact {
            if k != Key::Const && weak.binary_search(&self.var_of(k).0).is_ok() {
                return None;
            }
        }
        let mut ids = [0u64; 2];
        for (side, id) in ids.iter_mut().enumerate() {
            let mut tok = vec![(if side == 0 { phi.ge } else { phi.le }).to_string()];
            for &v in &weak {
                tok.push(format!("x{}", v));
                tok.push("w".to_string());
            }
            tok.push(p.to_string());
            tok.push("d".to_string());
            *id = self.pol(&tok);
        }
        Some(Ident { form: fact.clone(), ge: ids[0], le: ids[1] })
    }

    /// The whole argument. Returns the unit clauses for the solver, each
    /// with its proof id, or None when anything did not come out as
    /// expected (nothing is then handed over).
    #[allow(clippy::too_many_arguments)]
    fn derive(&mut self, file: &File, nodes: &[KNode], top: usize, ref_word: &[u32], ref_block: u32, x: &[u32], y: &[u32]) -> Option<Vec<(i32, u64)>> {
        let net = self.net;
        // the file's repeated gates equal the gates they repeat
        for &(o, r) in &file.dups {
            self.rup(&[-o, r]);
            self.rup(&[o, -r]);
        }
        for (k, ins) in net.fresh.iter().enumerate() {
            self.define_carry(k as u32, ins);
        }
        let mut blocks: Vec<Vec<(Ident, u32)>> = (0..net.blocks).map(|_| Vec::new()).collect();
        for c in &net.cells {
            if let Some(id) = self.cell(c) {
                blocks[c.block as usize].push((id, c.col));
            }
            if self.bad {
                return None;
            }
        }
        // minus the cells of a block, each times the weight of its column:
        // "what the block's outputs add up to, minus what it reads" = 0
        macro_rules! block {
            ($b:expr) => {{
                let mut bad = false;
                let parts: Vec<(&Ident, i128)> = blocks[$b as usize].iter().map(|(i, col)| (i, -pow2(*col as usize, &mut bad))).collect();
                self.bad |= bad;
                self.lincomb(&parts)
            }};
        }
        let mut facts: Vec<Ident> = Vec::with_capacity(nodes.len());
        for node in nodes {
            let mut bad = false;
            // what is to come out: result = sum of the products of the operands' bits
            let mut want = Form::new();
            word_form(&node.r, 1, &mut want, &mut bad);
            product_word(net, &node.x, &node.y, -1, &mut want, &mut bad);
            if !node.inner {
                let f = block!(node.block);
                if f.form != want {
                    return None;
                }
                facts.push(f);
                continue;
            }
            let (s1, s2) = (node.sub1.as_ref()?, node.sub2.as_ref()?);
            let (f_ac, f_bd, f_mid) = (&facts[node.ac], &facts[node.bd], &facts[node.mid]);
            let i_s = block!(node.sab_block);
            let i_t = block!(node.scd_block);
            let terms = |s: &[u32], p: &[u32], q: &[u32], bad: &mut bool| -> Vec<(i128, u32)> {
                let mut t = Vec::new();
                for (sign, w) in [(1i128, s), (-1, p), (-1, q)] {
                    for (i, &l) in w.iter().enumerate() {
                        if l != F {
                            t.push((sign * pow2(i, bad), l));
                        }
                    }
                }
                t
            };
            let (t_s, t_t) = (terms(&node.sab, &node.a, &node.b, &mut bad), terms(&node.scd, &node.c, &node.d, &mut bad));
            // the product fact, one bit of the other factor at a time
            let mut muls: Vec<(Ident, i128)> = Vec::new();
            for (l, &tl) in node.scd.iter().enumerate() {
                if tl > T {
                    let m = self.mulbit(&t_s, &i_s, tl);
                    muls.push((m, pow2(l, &mut bad)));
                } else if tl != F {
                    return None;
                }
            }
            for xb in [&node.a, &node.b] {
                for (i, &u) in xb.iter().enumerate() {
                    if u > T {
                        let m = self.mulbit(&t_t, &i_t, u);
                        muls.push((m, pow2(i, &mut bad)));
                    } else if u != F {
                        return None;
                    }
                }
            }
            if self.bad {
                return None;
            }
            let parts: Vec<(&Ident, i128)> = muls.iter().map(|(i, m)| (i, *m)).collect();
            let star = self.lincomb(&parts);
            let mut four = Form::new();
            for xb in [&node.a, &node.b] {
                for yb in [&node.c, &node.d] {
                    product_word(net, xb, yb, 1, &mut four, &mut bad);
                }
            }
            let mut star_want = Form::new();
            product_word(net, &node.sab, &node.scd, 1, &mut star_want, &mut bad);
            add_form(&mut star_want, &four, -1, &mut bad);
            if star.form != star_want {
                return None;
            }
            // the first subtraction: mid - ac
            let fact_of = |s: &SubInfo, bad: &mut bool| -> Form {
                let mut f = Form::new();
                carry_form(s.k_neg, 1, &mut f, bad);
                carry_form(s.k_add, 1, &mut f, bad);
                fadd(&mut f, Key::Const, -1, bad);
                f
            };
            let (bn1, ba1) = (block!(s1.neg_block), block!(s1.add_block));
            let phi1 = self.lincomb(&[(&ba1, 1), (&bn1, 1), (f_mid, 1), (f_ac, -1), (&star, 1)]);
            let f1 = fact_of(s1, &mut bad);
            let mut g1 = four.clone();
            product_word(net, &node.a, &node.c, -1, &mut g1, &mut bad);
            let mut want1 = Form::new();
            word_form(&s1.r, 1, &mut want1, &mut bad);
            add_form(&mut want1, &f1, pow2(s1.m as usize, &mut bad), &mut bad);
            add_form(&mut want1, &g1, -1, &mut bad);
            if bad || phi1.form != want1 {
                return None;
            }
            let fact1 = self.range_fact(&phi1, &f1, s1.m as usize)?;
            // the second: (mid - ac) - bd
            let (bn2, ba2) = (block!(s2.neg_block), block!(s2.add_block));
            let p1 = pow2(s1.m as usize, &mut bad);
            let phi2 = self.lincomb(&[(&ba2, 1), (&bn2, 1), (&phi1, 1), (&fact1, -p1), (f_bd, -1)]);
            let f2 = fact_of(s2, &mut bad);
            let mut g2 = g1.clone();
            product_word(net, &node.b, &node.d, -1, &mut g2, &mut bad);
            let mut want2 = Form::new();
            word_form(&s2.r, 1, &mut want2, &mut bad);
            add_form(&mut want2, &f2, pow2(s2.m as usize, &mut bad), &mut bad);
            add_form(&mut want2, &g2, -1, &mut bad);
            if bad || phi2.form != want2 {
                return None;
            }
            let fact2 = self.range_fact(&phi2, &f2, s2.m as usize)?;
            // the three terms added: what leaves the result at the top is zero
            let bf = block!(node.block);
            let p2 = pow2(s2.m as usize, &mut bad);
            let (ph, p2h) = (pow2(node.h, &mut bad), pow2(2 * node.h, &mut bad));
            let phi3 = self.lincomb(&[(&bf, 1), (f_bd, 1), (f_ac, p2h), (&phi2, ph), (&fact2, -mul(ph, p2, &mut bad))]);
            let mut f3 = Form::new();
            carry_form(node.k_top, 1, &mut f3, &mut bad);
            for &(e, l) in &node.unread {
                lit_form(l, pow2(e as usize, &mut bad), &mut f3, &mut bad);
            }
            let psize = pow2(node.size, &mut bad);
            let mut want3 = want.clone();
            add_form(&mut want3, &f3, psize, &mut bad);
            if bad || phi3.form != want3 {
                return None;
            }
            let f = if f3.is_empty() {
                phi3
            } else {
                let fact3 = self.range_fact(&phi3, &f3, node.size)?;
                self.lincomb(&[(&phi3, 1), (&fact3, -psize)])
            };
            if f.form != want || self.bad {
                return None;
            }
            facts.push(f);
        }
        // the plain side: its result is the sum of the products too
        let mut bad = false;
        let width = x.len() + y.len();
        let mut want_ref = Form::new();
        word_form(ref_word, 1, &mut want_ref, &mut bad);
        product_word(net, x, y, -1, &mut want_ref, &mut bad);
        let phi = block!(ref_block);
        let pw = pow2(width, &mut bad);
        let mut diff = phi.form.clone();
        add_form(&mut diff, &want_ref, -1, &mut bad);
        let f_ref = if diff.is_empty() {
            phi
        } else {
            // carries out of its top column that no gate computes: zero together
            let mut fk = Form::new();
            for (&k, &c) in &diff {
                if c % pw != 0 {
                    return None;
                }
                fk.insert(k, c / pw);
            }
            let fact = self.range_fact(&phi, &fk, width)?;
            self.lincomb(&[(&phi, 1), (&fact, -pw)])
        };
        if bad || f_ref.form != want_ref {
            return None;
        }
        let kr = &nodes[top].r;
        if kr.len() != ref_word.len() || kr.len() != file.compares.len() {
            return None;
        }
        let both = self.lincomb(&[(&facts[top], 1), (&f_ref, -1)]);
        let mut want_top = Form::new();
        word_form(kr, 1, &mut want_top, &mut bad);
        word_form(ref_word, -1, &mut want_top, &mut bad);
        if bad || both.form != want_top || self.bad {
            return None;
        }
        // bit by bit from the top: weaken the lower bits, divide by the weight
        let (mut cur_ge, mut cur_le) = (both.ge, both.le);
        let mut equal: Vec<(i32, i32)> = Vec::with_capacity(kr.len());
        for w in (0..kr.len()).rev() {
            let (p, q) = (kr[w], ref_word[w]);
            if p <= T || q <= T {
                return None;
            }
            let (fp, fq) = (self.flit(p), self.flit(q));
            equal.push((fp, fq));
            if fp == fq {
                continue;
            }
            let mut lower: Vec<i32> = Vec::new();
            for u in 0..w {
                let (a, b) = (self.flit(kr[u]), self.flit(ref_word[u]));
                if a != b {
                    lower.push(a.abs());
                    lower.push(b.abs());
                }
            }
            lower.sort_unstable();
            lower.dedup();
            let pw = pow2(w, &mut bad).to_string();
            let step = |src: u64| -> Vec<String> {
                let mut t = vec![src.to_string()];
                for &v in &lower {
                    t.push(format!("x{}", v));
                    t.push("w".to_string());
                }
                t.push(pw.clone());
                t.push("d".to_string());
                t
            };
            let c1 = self.pol(&step(cur_ge));
            let c2 = self.pol(&step(cur_le));
            cur_ge = self.pol(&[cur_ge.to_string(), c2.to_string(), pw.clone(), "*".to_string(), "+".to_string()]);
            cur_le = self.pol(&[cur_le.to_string(), c1.to_string(), pw.clone(), "*".to_string(), "+".to_string()]);
        }
        // the file's compares: each pair is one of the pairs shown equal
        let mut units = Vec::with_capacity(file.compares.len());
        for &(xl, p, q) in &file.compares {
            let (rp, rq) = (file.rl(p), file.rl(q));
            let ok = rp == rq || equal.iter().any(|&(a, b)| (rp == a && rq == b) || (rp == b && rq == a) || (rp == -a && rq == -b) || (rp == -b && rq == -a));
            if !ok {
                return None;
            }
            self.rup(&[-xl, p]);
            let id = self.rup(&[-xl]);
            units.push((-xl, id));
        }
        if bad || self.bad {
            return None;
        }
        Some(units)
    }
}

// ---- the step -----------------------------------------------------------------

const DESIGNS: [&str; 3] = ["column", "Wallace", "Dadda"];

/// Runs when the arithmetic pass has declined, within its limit.
pub fn run(f: &Formula, derived: &mut Derived, budget: u64, work: &mut u64, stop: &AtomicBool) {
    if *work >= budget || stop.load(Ordering::Relaxed) || derived.refuted {
        return;
    }
    let dbg = debug();
    let mut ck = Clock { work, budget, stop };
    let Some(file) = read_file(f, &mut ck) else {
        if dbg {
            eprintln!("structkara: no and-inverter graph with one compare a bit");
        }
        return;
    };
    let Some(words) = read_words(&file, &mut ck) else {
        if dbg {
            eprintln!("structkara: the compared outputs are not the product of two input words");
        }
        return;
    };
    let (n, m) = (words.xs.len().max(words.ys.len()), words.xs.len().min(words.ys.len()));
    if n < 4 {
        return; // (three bits or fewer: the generator's Karatsuba is a plain multiplier)
    }
    // signatures of the file's kept gates, both ways round, to narrow the search
    let gates = file.order.len();
    if !ck.pay((gates * WORDS * 4) as u64) {
        return;
    }
    let mut invals = vec![[0u64; WORDS]; file.inputs.len()];
    let mut state = 0xD1B5_4A32_D192_ED03u64;
    for iv in invals.iter_mut() {
        for (w, word) in iv.iter_mut().enumerate() {
            let mut r = [0u64; 3];
            for x in r.iter_mut() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                *x = state;
            }
            // half plain, a quarter leaning to ones, a quarter to zeros
            *word = match w % 4 {
                0 | 1 => r[0],
                2 => r[0] | r[1],
                _ => r[0] & r[1],
            };
        }
    }
    let fval = simulate(&file, &invals);
    let mut sig: HashMap<Sim, Vec<i32>> = HashMap::with_capacity_and_hasher(2 * gates + 2 * file.inputs.len(), Default::default());
    for v in 1..=file.vars as i32 {
        if file.rep[v as usize] != v || (file.gate[v as usize] == (0, 0) && !file.inputs.contains(&v)) {
            continue;
        }
        let s = fval[v as usize];
        let mut ns = s;
        for w in ns.iter_mut() {
            *w = !*w;
        }
        sig.entry(s).or_default().push(v);
        sig.entry(ns).or_default().push(-v);
    }
    let input_sim = |v: i32| fval[v as usize];
    let orders: Vec<(Vec<i32>, Vec<i32>)> = if words.xs.len() == words.ys.len() {
        vec![(words.xs.clone(), words.ys.clone()), (words.ys.clone(), words.xs.clone())]
    } else if words.xs.len() > words.ys.len() {
        vec![(words.xs.clone(), words.ys.clone())]
    } else {
        vec![(words.ys.clone(), words.xs.clone())]
    };
    for (fx, fy) in &orders {
        // the Karatsuba side first: it is the same whatever the other side is
        let mut net = Net::new();
        let x: Vec<u32> = fx.iter().map(|_| net.inp()).collect();
        let y: Vec<u32> = fy.iter().map(|_| net.inp()).collect();
        let mut nodes: Vec<KNode> = Vec::new();
        let top = karatsuba(&mut net, &mut nodes, &x, &y, Some(n + m));
        if net.bad || !ck.pay((net.ands.len() * (WORDS + 4)) as u64) {
            return;
        }
        let mut cand = vec![0i32; net.ands.len()];
        let mut tsim: Vec<Sim> = Vec::with_capacity(net.ands.len());
        tsim.push([0u64; WORDS]);
        for (i, &v) in fx.iter().chain(fy.iter()).enumerate() {
            cand[i + 1] = v;
            tsim.push(input_sim(v));
        }
        simulate_net(&net, net.ands.len(), &mut tsim);
        if !lay(&net, 0, &file, &sig, &tsim, &mut cand, &mut ck) {
            if dbg {
                eprintln!("structkara: no Karatsuba side of {} by {} bits in this order of the words", n, m);
            }
            continue;
        }
        for (di, name) in DESIGNS.iter().enumerate() {
            let mut net2 = net.clone();
            let cells = net2.cells.len();
            let ref_block = net2.block();
            let ref_word = match di {
                0 => column(&mut net2, &x, &y, ref_block),
                1 => wallace(&mut net2, &x, &y, ref_block),
                _ => dadda(&mut net2, &x, &y, ref_block),
            };
            if net2.bad || !ck.pay(((net2.ands.len() - net.ands.len()) * (WORDS + 4)) as u64 + net2.ands.len() as u64) {
                return;
            }
            let mut cand2 = cand.clone();
            cand2.resize(net2.ands.len(), 0);
            let mut tsim2 = tsim.clone();
            simulate_net(&net2, net2.ands.len(), &mut tsim2);
            if !lay(&net2, cells, &file, &sig, &tsim2, &mut cand2, &mut ck) {
                continue;
            }
            for nd in 1..net2.ands.len() as u32 {
                map_prod(&net2, nd, &file, &mut cand2);
            }
            // the check in integers: nothing is written, the proof's terms are paid for
            let base = derived.last_var.max(f.vars);
            let (units, cost) = {
                let mut dr = Deriver { net: &net2, tr: &cand2, w: None, ck: Some(&mut ck), next_var: base, names: BTreeMap::new(), pdefs: HashMap::default(), units: 0, bad: false };
                let u = dr.derive(&file, &nodes, top, &ref_word, ref_block, &x, &y);
                (if dr.bad { None } else { u }, dr.units)
            };
            let Some(units) = units else {
                if dbg {
                    eprintln!("structkara: laid over the file with a {} side, the check in integers did not close", name);
                }
                continue;
            };
            let inner = nodes.iter().filter(|nd| nd.inner).count();
            let mut ids: Vec<u64> = vec![0; units.len()];
            if let Some(w) = derived.proof.as_mut() {
                let mut dr = Deriver { net: &net2, tr: &cand2, w: Some(w), ck: None, next_var: base, names: BTreeMap::new(), pdefs: HashMap::default(), units: 0, bad: false };
                let u = dr.derive(&file, &nodes, top, &ref_word, ref_block, &x, &y);
                let (bad, last) = (dr.bad, dr.next_var);
                derived.last_var = last; // (the numbers are spent whatever comes of it)
                match u {
                    Some(u) if !bad && u.len() == units.len() => ids = u.iter().map(|&(_, id)| id).collect(),
                    _ => return, // a write failed: the proof is unusable and nothing is added
                }
            }
            for (i, &(l, _)) in units.iter().enumerate() {
                derived.add(&[l], ids[i]);
            }
            derived.notes.push(format!(
                "karatsuba: a Karatsuba multiplier of {} splits against a {} multiplier, {} by {} bits, the outputs equal bit by bit: {} clauses, work {}K",
                inner,
                name,
                n,
                m,
                units.len(),
                cost / 1000
            ));
            return;
        }
    }
}
