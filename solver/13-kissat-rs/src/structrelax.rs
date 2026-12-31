//! Not in kissat. Rows of relaxed constraints under a budget (beads
//! SAT-playground-d96.76 and d96.77; solver README, "Rows of relaxed
//! constraints under a budget"; `--structrelax`, off by default).
//!
//! The argument on a toy formula. Four pairs of variables (x1, y1) ..
//! (x4, y4). Each pair has a relaxation literal b_i with the two clauses
//! (b_i x_i y_i) and (b_i -x_i -y_i): x_i and y_i differ unless b_i is true.
//! At most one x_i is true, and at most one y_i. And a budget: at most one
//! b_i is true, written as a cardinality network whose output a unit clause
//! sets false. A pair whose b_i is false is "x true, y false" or "x false, y
//! true". Two pairs cannot both be of the first kind, nor both of the second.
//! So at most two pairs go without their relaxation, at least two b_i are
//! true, and the budget of one is broken: the formula has no model, and no
//! search was needed to see it.
//!
//! The pass knows nothing of what a formula is about. It is
//! `tools/relax_toy_proof.py` ported into the structure stage: the same
//! reading, the same checks by unit propagation, the same proof lines. What
//! is read, in the order it is read (each step is a test that ends the pass
//! with `status=none` when it fails; the cheap ones come first):
//!
//!   0. A unit clause and clauses of three literals exist (one look at every
//!      clause's length).
//!   1. Relaxation literals. A literal b is one when the clauses of three
//!      literals that hold b are exactly two, (b x y) and (b -x -y), and the
//!      same is not true of -b (then b is the output of an XOR gate, which x
//!      and y determine, and nothing is relaxed). A table by literal with a
//!      count and a sum finds the candidates in one pass over the clauses of
//!      three literals; fewer than two candidates end the pass here.
//!   2. A budget. For a unit clause (-o), the Horn cone of o: the rules of a
//!      head h are all the clauses that hold h, and the other literals of
//!      such a clause, negated, are the rule's antecedents ("a and c give
//!      h"). An antecedent is a relaxation literal (an input of the cone) or
//!      a head with rules of its own. No cycle. Such a cone computes a
//!      monotone function of its inputs, and the unit clause says that the
//!      function is false.
//!   3. The cone as a tree of mergers. The inputs are numbered in the order a
//!      depth-first walk from o first meets them; the inputs that a head
//!      depends on have to be a run of consecutive numbers, and two heads'
//!      runs are nested or apart. A node of the tree is one run; its parts
//!      are the nodes just below it and the single inputs of its own. Read
//!      are nodes of two parts and nodes of up to six single inputs. No rule
//!      may read past the node just below.
//!   4. For every output h of a node (a head that a larger node reads; o at
//!      the root), the least count j with: "j inputs of the node true" gives
//!      h by forward chaining through the node's own rules, for every way to
//!      share the j between the node's two parts (a part with p true inputs
//!      has every output true whose own count is at most p). The root
//!      output's count m is the budget: at most m - 1 inputs are true.
//!   5. Chains. The inputs' pairs (x, y) join variables into paths. A row is
//!      a segment of a path; the splits tried are the equal ones (the whole
//!      path, halves, thirds, quarters).
//!   6. Patterns. A row whose relaxation literals are all false has one of
//!      two patterns: its first variable true, or false (the other variables
//!      follow by unit propagation). Two patterns of different rows exclude
//!      each other when setting both runs into a conflict by unit
//!      propagation over the whole formula. The patterns are covered by sets
//!      whose members exclude each other two by two (greedy). With R rows and
//!      c sets, at least L = R - c relaxation literals of the rows are true.
//!      A cover of more sets than rows gives no bound (R - c is below zero,
//!      and the sum of the rows and the sets says nothing): such a budget is
//!      neither below a bound nor equal to one, whatever its number, and the
//!      pass says `loose where=sets`.
//!   7. L above the budget: no model.
//!   8. L equal to the budget (`tight`), with `structrelaxtight` 1 or 2:
//!      every sum of the argument holds with nothing to spare, and that is
//!      clauses for the search. With 1, over the formula's own variables: a
//!      relaxation literal of the budget that is in no row is false, and no
//!      two relaxation literals of one row are true. With 2 also the pattern
//!      variables, as variables of the formula the search gets: their
//!      definitions, "a row has a pattern or a relaxation", "two patterns of
//!      one set are not both true", and "one pattern of every set is true".
//!
//! What the pass may do to the run. Two things, each after its own check of
//! every fact the argument uses and after every line of the proof was
//! written and reached the file: hand over the empty clause (7), or the
//! clauses of 8, each one a kept line of the proof. In every other case it
//! derives nothing and writes nothing, and the run goes on as without it,
//! with the work clock higher by the pass's own work.
//!
//! The check before the claim (`recheck`). It uses the stage's propagator for
//! such checks (`structpair::Checker`: every clause of the formula, unit
//! propagation from the root), not the tables the reading made: every two
//! patterns of one set are set together and have to run into a conflict;
//! every case of every node's count is set (the parts' outputs true, the
//! node's output false) and has to run into a conflict; the rows' relaxation
//! literals are distinct inputs of the budget; every pattern is in one set.
//!
//! The proof (VeriPB, `pol` is cutting planes: add, multiply, divide and
//! round up, saturate). z is a fresh variable for a pattern, t(S,j) a fresh
//! variable for "at least j inputs of node S are true":
//!
//!     pattern     (|B|+1) ~z + v + sum ~b >= |B|+1      red, witness z -> 0
//!                 z + ~v + sum b >= 1                    red, witness z -> 1
//!     row         zH + zA + sum b >= 1                   rup
//!     exclusion   ~z + ~z' >= 1                          rup
//!     set         sum of ~z over the set >= size - 1     pol, one member at a time
//!     lower       sum of the rows' b >= R - c            pol: rows + sets
//!     D1(S,j)     j ~t + sum of S >= j                   red, witness t -> 0
//!     D2(S,j)     (|S|-j+1) t + sum of ~S >= |S|-j+1     red, witness t -> 1
//!     sorted      ~t(S,j+1) + t(S,j) >= 1                pol D1(S,j+1) + D2(S,j)
//!     split       ~t(S,j) + t(A,x) + t(B,y) >= 1         pol, for x + y = j + 1
//!     case        ~t(S,j) + h + ~t(A,p) >= 1             rup, from the largest p down
//!     lemma       ~t(S,j) + h >= 1                       rup
//!     budget      ~t(root,m) >= 1                        rup (the lemma, the unit clause)
//!                 sum of ~S >= |S| - m + 1               pol
//!     refutation  pol lower + budget, the inputs outside the rows weakened
//!                 away: 0 >= L - (m - 1)
//!
//! and in place of the last line, for a budget equal to the bound (R rows, c
//! sets, L = R - c = m - 1; B_r the relaxation literals of row r):
//!
//!     outside     pol lower + budget: the sum of ~b over the inputs in no
//!                 row >= their number; then (-b) for each of them     rup
//!     one row     pol the other rows + the sets + budget, the outside
//!                 inputs weakened away:
//!                 ~zH_r + ~zA_r + sum of ~b over B_r >= |B_r| + 1;
//!                 then (-b -b') for every two of B_r                  rup
//!     all         pol all rows + budget, outside weakened away:
//!                 the sum of all z >= c
//!     one set     pol all + the other sets: the sum of the set's z >= 1,
//!                 the clause "one pattern of the set"                 rup
//!
//! Work. One `Clock` (the pairing pass's, src/structpair.rs) holds all of
//! it: `pay` comes before the work it pays, a charge the limit does not
//! cover is refused whole, and the limit is `structrelaxticks`, counted from
//! where the stage stands. The proof's terms are counted by a run of the
//! proof writer that writes nothing, and paid in one piece before the first
//! line, `WRITE` units a term. The run that writes looks at the stop flag as
//! it goes. Nothing here reads a wall clock or walks a hash table.
//!
//! Memory (src/room.rs). Every table is made through `table`, `table_of` or
//! `grow` of the pairing pass, which ask the memory guard first; a "no" ends
//! the pass as `no-room`.
//!
//! Limits of the reading, each one a formula this pass says `none` to: a
//! budget that does not end in a unit clause; a relaxation literal that is
//! also determined the other way; a node of three or more parts of which one
//! is a node; rows that are not equal segments of a chain.

use crate::structpair::{grow, table, table_of, Checker, Clock, End, Table, Why};
use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::fmt::Write as _;
use std::sync::atomic::AtomicBool;

/// A literal as a number: 2 * variable + (1 when negative).
type Lit = u32;

/// The equal splits of a chain that are tried: the whole chain, halves,
/// thirds, quarters.
const SPLITS: [usize; 4] = [1, 2, 3, 4];
/// A node of more single inputs than this, with no node below it, is not read.
const LEAF_NODE: usize = 6;
/// Fewer rows than this are no reading.
const MIN_ROWS: usize = 2;
/// What one term of the proof costs the run that writes it, in the clock's
/// units: the number is formatted and goes to the file. Measured on
/// `Break_unsat_18_31` (2026-12-23, one loaded core): 113 ms for the 600,000
/// terms of its proof, where a unit of the pass's other work took 7.8 ns.
/// The charge is the same when there is no proof file, so that a run's work
/// does not depend on whether a proof is written.
const WRITE: u64 = 24;

/// What a clause handed to the search costs in memory from the hand-over on,
/// in bytes: so much for the clause and so much for each of its literals. The
/// pass asks the memory guard for all of it in one piece before the first
/// line of the proof is written, because none of the lists that hold the
/// clause afterwards asks for it: the stage's list (24 bytes and an
/// allocation of its own for every clause), the proof's list of kept lines,
/// the copy for the control split, and in the solver the watch lists or the
/// clause store, each a list that doubling leaves partly unused. Measured
/// (2026-12-23, four rows of 300 relaxation literals, 179,400 two-literal
/// clauses, the pass alone in the stage): the run needs 16 MB more with the
/// clauses than without, 89 bytes a clause. The constants ask for about
/// three times that.
const HAND_CLAUSE: u64 = 192;
const HAND_LITERAL: u64 = 32;
/// A split into more rows than this is not probed: the probing is the square
/// of the rows.
const MAX_ROWS: usize = 1024;

// the marks of a walk, by literal: not met, on the walk's stack, known to
// lead to no budget; from DONE on, a head (DONE + 2 k) or an input
// (DONE + 2 i + 1)
const OPEN: u32 = 1;
const BAD: u32 = 2;
const DONE: u32 = 4;

#[inline]
fn code(l: i32) -> Lit {
    2 * l.unsigned_abs() + (l < 0) as u32
}

#[inline]
fn dimacs(l: Lit) -> i32 {
    let v = (l >> 1) as i32;
    if l & 1 == 1 {
        -v
    } else {
        v
    }
}

#[inline]
fn push<T>(clock: &mut Clock, list: &mut Vec<T>, x: T) -> Result<(), End> {
    grow(clock, list, 1)?;
    list.push(x);
    Ok(())
}

/// Why a unit clause has no budget behind it.
type Miss = &'static str;

// ---------------------------------------------------------------------------
// what the pass reports
// ---------------------------------------------------------------------------

/// What the pass found. A field that is None is not printed: it says how far
/// the pass came.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Res {
    pub status: &'static str,
    /// the test the pass ended at, or the step it was cut in
    pub place: &'static str,
    /// why the last unit clause that was turned down has no budget behind it
    pub miss: &'static str,
    pub units: Option<usize>,
    pub ternary: Option<usize>,
    pub candidates: Option<usize>,
    pub walked: Option<usize>,
    pub budgets: Option<usize>,
    pub inputs: Option<usize>,
    pub heads: Option<usize>,
    pub nodes: Option<usize>,
    pub chains: Option<usize>,
    /// the budget is at least this (from one evaluation of the cone)
    pub floor: Option<u32>,
    pub budget: Option<u32>,
    pub split: Option<usize>,
    pub rows: Option<usize>,
    pub sets: Option<usize>,
    pub bound: Option<usize>,
    pub probes: Option<u64>,
    pub cases: Option<u64>,
    pub proof_lines: Option<u64>,
    /// the clauses handed to the search (a budget equal to the bound)
    pub derived: Option<usize>,
    /// the pass's own work in ticks: what it added to the solver's work clock
    pub work: u64,
    /// the same in the clock's units
    pub done: u64,
    /// how good the reported budget is: 0 no rows, 1 loose, 2 tight, 3 refuted
    rank: u8,
}

impl Res {
    pub fn line(&self) -> String {
        let mut s = format!("c structrelax status={}", self.status);
        let mut add = |k: &str, v: Option<String>| {
            if let Some(v) = v {
                s.push_str(&format!(" {}={}", k, v));
            }
        };
        add("where", (!self.place.is_empty()).then(|| self.place.to_string()));
        add("why", (!self.miss.is_empty() && self.budgets.is_none()).then(|| self.miss.to_string()));
        add("units", self.units.map(|v| v.to_string()));
        add("ternary", self.ternary.map(|v| v.to_string()));
        add("candidates", self.candidates.map(|v| v.to_string()));
        add("walked", self.walked.map(|v| v.to_string()));
        add("budgets", self.budgets.map(|v| v.to_string()));
        add("inputs", self.inputs.map(|v| v.to_string()));
        add("heads", self.heads.map(|v| v.to_string()));
        add("nodes", self.nodes.map(|v| v.to_string()));
        add("chains", self.chains.map(|v| v.to_string()));
        add("floor", self.floor.map(|v| v.to_string()));
        add("budget", self.budget.map(|v| v.to_string()));
        add("split", self.split.map(|v| v.to_string()));
        add("rows", self.rows.map(|v| v.to_string()));
        add("sets", self.sets.map(|v| v.to_string()));
        add("bound", self.bound.map(|v| v.to_string()));
        add("probes", self.probes.map(|v| v.to_string()));
        add("cases", self.cases.map(|v| v.to_string()));
        add("proof_lines", self.proof_lines.map(|v| v.to_string()));
        add("derived", self.derived.map(|v| v.to_string()));
        add("work", Some(self.work.to_string()));
        s
    }

    /// The numbers of one budget, kept when it is the first or better than
    /// the one kept.
    fn offer(&mut self, rank: u8, place: &'static str, fd: &Found, sp: Option<&Split>) {
        if self.inputs.is_some() && rank <= self.rank {
            return;
        }
        self.rank = rank;
        self.status = match rank {
            0 => "none",
            1 => "loose",
            _ => "tight",
        };
        self.place = place;
        self.inputs = Some(fd.cone.inputs.len());
        self.heads = Some(fd.cone.heads.len());
        self.nodes = Some(fd.cone.nodes.len());
        self.chains = Some(fd.chains.len());
        self.floor = Some(fd.floor - 1);
        self.budget = (fd.m > 0).then(|| fd.m - 1);
        self.rows = Some(sp.map_or(fd.rows.iter().copied().max().unwrap_or(0), |s| s.rows.len()));
        self.split = sp.map(|s| s.p);
        self.sets = sp.map(|s| s.set_at.len() - 1);
        self.bound = sp.and_then(|s| s.bound);
    }
}

// ---------------------------------------------------------------------------
// the reading: relaxation literals and the cone of a unit clause
// ---------------------------------------------------------------------------

/// The entry of the candidate table for one more clause of three literals
/// that holds the entry's literal, with the other two literals `a` and `b`.
/// The low two bits count the clauses (3: three or more); the rest is the sum
/// of a number for each of the other literals, a literal's number the
/// negative of its opposite's. Two clauses (l a b) and (l -a -b) leave the
/// entry at exactly 2.
#[inline]
fn sketch(entry: &mut u32, a: i32, b: i32) {
    let g = |l: i32| -> u32 {
        let h = (((l.unsigned_abs() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 34) as u32) | 1;
        if l > 0 {
            h
        } else {
            h.wrapping_neg()
        }
    };
    let n = (*entry & 3).min(2) + 1;
    let sum = (*entry >> 2).wrapping_add(g(a)).wrapping_add(g(b)) & 0x3FFF_FFFF;
    *entry = (sum << 2) | n;
}

/// By literal, the clauses that hold it: literal x's are
/// `occ[start[x]..start[x + 1]]`, in the order of the file.
fn index(f: &Formula, nl: usize, clock: &mut Clock) -> Result<(Table<u32>, Table<u32>), End> {
    let lits = f.lits.len();
    let mut start: Table<u32> = table_of(clock, nl + 1, 0u32)?;
    clock.pay(lits as u64 / 2 + nl as u64 / 8 + 1)?;
    for &l in f.lits[f.start[0] as usize..f.start[f.len()] as usize].iter() {
        start[code(l) as usize + 1] += 1;
    }
    for x in 0..nl {
        start[x + 1] += start[x];
    }
    let mut occ: Table<u32> = table_of(clock, lits, 0u32)?;
    clock.pay(lits as u64 + f.len() as u64 / 4 + nl as u64 / 8 + 1)?;
    for i in 0..f.len() {
        for &l in f.clause(i) {
            let x = code(l) as usize;
            occ[start[x] as usize] = i as u32;
            start[x] += 1;
        }
    }
    // (every start now stands at its list's end, which is the next list's start)
    for x in (1..=nl).rev() {
        start[x] = start[x - 1];
    }
    start[0] = 0;
    Ok((start, occ))
}

struct Reader<'f> {
    f: &'f Formula,
    start: Table<u32>,
    occ: Table<u32>,
    sketch: Table<u32>,
    /// by literal: 0 not looked at, 1 no relaxation literal, k + 2: one, its
    /// pair is `pairs[k]`
    relax: Table<u32>,
    pairs: Table<(Lit, Lit)>,
    /// by literal, for the walk at hand
    mark: Table<u32>,
    touched: Table<Lit>,
    stack: Table<Lit>,
    pieces: Table<(u32, u32)>,
}

impl<'f> Reader<'f> {
    #[inline]
    fn occ(&self, x: Lit) -> &[u32] {
        &self.occ[self.start[x as usize] as usize..self.start[x as usize + 1] as usize]
    }

    /// The clauses of three literals that hold `a` are exactly two, (a x y)
    /// and (a -x -y): the pair (x, y).
    fn exact(&self, a: Lit) -> Option<(Lit, Lit)> {
        let mut found = [0u32; 2];
        let mut n = 0;
        for &ci in self.occ(a) {
            if self.f.clause(ci as usize).len() == 3 {
                if n == 2 {
                    return None;
                }
                found[n] = ci;
                n += 1;
            }
        }
        if n != 2 {
            return None;
        }
        let others = |ci: u32| -> (Lit, Lit) {
            let mut o = [0u32; 2];
            let mut k = 0;
            for &l in self.f.clause(ci as usize) {
                let x = code(l);
                if x != a && k < 2 {
                    o[k] = x;
                    k += 1;
                }
            }
            (o[0], o[1])
        };
        let (x, y) = others(found[0]);
        let (p, q) = others(found[1]);
        if (p == x ^ 1 && q == y ^ 1) || (p == y ^ 1 && q == x ^ 1) {
            Some((x, y))
        } else {
            None
        }
    }

    /// Whether `a` is a relaxation literal: its place in `pairs`.
    fn relaxed(&mut self, a: Lit, clock: &mut Clock) -> Result<Option<u32>, End> {
        match self.relax[a as usize] {
            0 => {}
            1 => return Ok(None),
            k => return Ok(Some(k - 2)),
        }
        let mut got = None;
        if self.sketch[a as usize] == 2 {
            clock.pay(self.occ(a).len() as u64 + 8)?;
            got = self.exact(a);
            if got.is_some() && self.sketch[(a ^ 1) as usize] == 2 {
                // the output of an XOR gate, when the same holds of -a
                clock.pay(self.occ(a ^ 1).len() as u64 + 8)?;
                if self.exact(a ^ 1).is_some() {
                    got = None;
                }
            }
        }
        match got {
            None => {
                self.relax[a as usize] = 1;
                Ok(None)
            }
            Some(pair) => {
                push(clock, &mut self.pairs, pair)?;
                let k = self.pairs.len() as u32 - 1;
                self.relax[a as usize] = k + 2;
                Ok(Some(k))
            }
        }
    }

    /// The cone of `o`, depth first: its heads in the order they are done
    /// with (a head after every head its rules read; `o` last) and its
    /// inputs in the order they are met. Some(why) when it is no budget's
    /// cone; the marks are left for `resolve` and `reset`.
    fn walk(&mut self, o: Lit, cone: &mut Cone, clock: &mut Clock) -> Result<Option<Miss>, End> {
        let f = self.f;
        self.stack.clear();
        if self.mark[o as usize] == BAD {
            return Ok(Some("known"));
        }
        if self.relaxed(o, clock)?.is_some() {
            return Ok(Some("input"));
        }
        push(clock, &mut self.stack, o)?;
        while let Some(&v) = self.stack.last() {
            let m = self.mark[v as usize];
            if m >= DONE {
                self.stack.pop();
                continue;
            }
            if m == OPEN {
                // every head its rules read is done
                self.mark[v as usize] = DONE + 2 * cone.heads.len() as u32;
                push(clock, &mut cone.heads, v)?;
                self.stack.pop();
                continue;
            }
            self.mark[v as usize] = OPEN;
            push(clock, &mut self.touched, v)?;
            let (s, e) = (self.start[v as usize] as usize, self.start[v as usize + 1] as usize);
            if s == e {
                return Ok(Some("no-rule"));
            }
            clock.pay((e - s) as u64 + 1)?;
            for at in s..e {
                let c = f.clause(self.occ[at] as usize);
                if c.len() == 1 {
                    return Ok(Some("unit-head"));
                }
                clock.pay(c.len() as u64)?;
                for &l in c {
                    let x = code(l);
                    if x == v {
                        continue;
                    }
                    let a = x ^ 1;
                    match self.mark[a as usize] {
                        0 => {
                            if let Some(k) = self.relaxed(a, clock)? {
                                self.mark[a as usize] = DONE + 2 * cone.inputs.len() as u32 + 1;
                                push(clock, &mut self.touched, a)?;
                                push(clock, &mut cone.inputs, a)?;
                                let pair = self.pairs[k as usize];
                                push(clock, &mut cone.pair, pair)?;
                            } else {
                                push(clock, &mut self.stack, a)?;
                            }
                        }
                        OPEN => return Ok(Some("cycle")),
                        BAD => return Ok(Some("known")),
                        _ => {}
                    }
                }
            }
        }
        Ok(None)
    }

    /// The rules of every head with their antecedents as places in the cone
    /// (2 k: head k; 2 i + 1: input i), and the run of inputs every head
    /// depends on. Some(why) when a head's inputs are no run.
    fn resolve(&mut self, cone: &mut Cone, clock: &mut Clock) -> Result<Option<Miss>, End> {
        let f = self.f;
        let nh = cone.heads.len();
        cone.span = table(clock, nh)?;
        push(clock, &mut cone.rule_start, 0)?;
        push(clock, &mut cone.rule_at, 0)?;
        for k in 0..nh {
            let v = cone.heads[k];
            let (s, e) = (self.start[v as usize] as usize, self.start[v as usize + 1] as usize);
            self.pieces.clear();
            for at in s..e {
                let c = f.clause(self.occ[at] as usize);
                clock.pay(2 * c.len() as u64 + 1)?;
                grow(clock, &mut cone.ants, c.len())?;
                grow(clock, &mut self.pieces, c.len())?;
                for &l in c {
                    let x = code(l);
                    if x == v {
                        continue;
                    }
                    let tag = self.mark[(x ^ 1) as usize] - DONE;
                    cone.ants.push(tag);
                    self.pieces.push(if tag & 1 == 1 { (tag >> 1, tag >> 1) } else { cone.span[(tag >> 1) as usize] });
                }
                push(clock, &mut cone.rule_at, cone.ants.len() as u32)?;
            }
            push(clock, &mut cone.rule_start, cone.rule_at.len() as u32 - 1)?;
            // the pieces have to join into one run
            clock.pay(2 * self.pieces.len() as u64 + 1)?;
            self.pieces.sort_unstable();
            let (lo, mut hi) = self.pieces[0];
            for &(a, b) in self.pieces[1..].iter() {
                if a > hi + 1 {
                    return Ok(Some("gap"));
                }
                hi = hi.max(b);
            }
            cone.span.push((lo, hi));
        }
        Ok(None)
    }

    /// The marks of the walk at hand are taken back. After a walk that
    /// failed, the heads still on its stack are known to lead to no budget:
    /// each of them reaches what the walk failed on.
    fn reset(&mut self, failed: bool, clock: &mut Clock) -> Result<(), End> {
        clock.pay(self.touched.len() as u64 + 1)?;
        for &l in self.touched.iter() {
            let m = &mut self.mark[l as usize];
            *m = if failed && *m == OPEN { BAD } else { 0 };
        }
        self.touched.clear();
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// a budget's cone as a tree of mergers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// one input
    One,
    /// two parts, each a node below or a single input
    Two,
    /// three to `LEAF_NODE` single inputs
    Leaves,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Part {
    Node(u32),
    Input(u32),
}

#[derive(Clone, Copy, Debug)]
struct Node {
    /// its inputs, by number: lo ..= hi
    lo: u32,
    hi: u32,
    parent: u32,
    kind: Kind,
    a: Part,
    b: Part,
    kids: u32,
    kid: [u32; 2],
    /// the inputs of the nodes just below it
    covered: u32,
    /// its heads, in `node_heads`, and those of them that are outputs, in
    /// `node_outs`
    heads: (u32, u32),
    outs: (u32, u32),
    /// what one forward chaining through its rules looks at
    cost: u32,
}

impl Node {
    fn size(&self) -> u32 {
        self.hi - self.lo + 1
    }
}

struct Cone {
    /// the heads, a head after every head its rules read; the last is the
    /// literal that the unit clause sets false
    heads: Table<Lit>,
    inputs: Table<Lit>,
    /// by input: the two literals that differ unless the input is true
    pair: Table<(Lit, Lit)>,
    /// by head: the run of inputs it depends on
    span: Table<(u32, u32)>,
    /// by head (and one more): its rules, as places in `rule_at`
    rule_start: Table<u32>,
    /// by rule (and one more): its antecedents, as places in `ants`
    rule_at: Table<u32>,
    /// 2 k: head k; 2 i + 1: input i
    ants: Table<u32>,
    node_of: Table<u32>,
    /// the smaller first: a node after every node below it; the last is the root
    nodes: Table<Node>,
    is_out: Table<bool>,
    node_heads: Table<u32>,
    node_outs: Table<u32>,
    /// by head: its count, 0 when it has none (or none within the cap)
    thr: Table<u32>,
}

/// Marks for forward chaining: a head or an input is true when its entry is
/// the stamp of the evaluation at hand.
struct Scratch {
    on_head: Table<u32>,
    on_input: Table<u32>,
    stamp: u32,
    /// by output of the node at hand
    ok: Table<bool>,
    miss: Table<u8>,
}

impl Scratch {
    fn new(cone: &Cone, clock: &mut Clock) -> Result<Scratch, End> {
        let most = cone.nodes.iter().map(|n| (n.outs.1 - n.outs.0) as usize).max().unwrap_or(0);
        Ok(Scratch {
            on_head: table_of(clock, cone.heads.len(), 0u32)?,
            on_input: table_of(clock, cone.inputs.len(), 0u32)?,
            stamp: 0,
            ok: table_of(clock, most, false)?,
            miss: table_of(clock, most, 0u8)?,
        })
    }

    fn next(&mut self) {
        if self.stamp == u32::MAX {
            self.on_head.iter_mut().for_each(|s| *s = 0);
            self.on_input.iter_mut().for_each(|s| *s = 0);
            self.stamp = 0;
        }
        self.stamp += 1;
    }
}

impl Cone {
    fn new() -> Cone {
        Cone {
            heads: Table::new(),
            inputs: Table::new(),
            pair: Table::new(),
            span: Table::new(),
            rule_start: Table::new(),
            rule_at: Table::new(),
            ants: Table::new(),
            node_of: Table::new(),
            nodes: Table::new(),
            is_out: Table::new(),
            node_heads: Table::new(),
            node_outs: Table::new(),
            thr: Table::new(),
        }
    }

    #[inline]
    fn fires(&self, sc: &Scratch, k: usize) -> bool {
        for r in self.rule_start[k] as usize..self.rule_start[k + 1] as usize {
            let ants = &self.ants[self.rule_at[r] as usize..self.rule_at[r + 1] as usize];
            if ants.iter().all(|&t| if t & 1 == 1 { sc.on_input[(t >> 1) as usize] == sc.stamp } else { sc.on_head[(t >> 1) as usize] == sc.stamp }) {
                return true;
            }
        }
        false
    }

    /// Forward chaining through the rules of node `n` alone, from what is
    /// marked true.
    fn derive(&self, sc: &mut Scratch, n: usize) {
        let (h0, h1) = self.nodes[n].heads;
        for s in h0..h1 {
            let k = self.node_heads[s as usize] as usize;
            if self.fires(sc, k) {
                sc.on_head[k] = sc.stamp;
            }
        }
    }

    fn part_size(&self, part: Part) -> u32 {
        match part {
            Part::Input(_) => 1,
            Part::Node(c) => self.nodes[c as usize].size(),
        }
    }

    fn part_outs(&self, part: Part) -> u64 {
        match part {
            Part::Input(_) => 1,
            Part::Node(c) => (self.nodes[c as usize].outs.1 - self.nodes[c as usize].outs.0) as u64,
        }
    }

    /// The inputs of a part, by number.
    fn part_inputs(&self, part: Part) -> std::ops::RangeInclusive<u32> {
        match part {
            Part::Input(i) => i..=i,
            Part::Node(c) => self.nodes[c as usize].lo..=self.nodes[c as usize].hi,
        }
    }

    /// What a part with `p` true inputs is known to have true: its outputs
    /// whose count is at most `p`.
    fn give(&self, sc: &mut Scratch, part: Part, p: u32) {
        match part {
            Part::Input(i) => {
                if p >= 1 {
                    sc.on_input[i as usize] = sc.stamp;
                }
            }
            Part::Node(c) => {
                let (o0, o1) = self.nodes[c as usize].outs;
                for s in o0..o1 {
                    let j = self.node_outs[s as usize] as usize;
                    let t = self.thr[j];
                    if t != 0 && t <= p {
                        sc.on_head[j] = sc.stamp;
                    }
                }
            }
        }
    }

    /// `give`, as literals: appended to `out`.
    fn given(&self, part: Part, p: u32, out: &mut Vec<Lit>) {
        match part {
            Part::Input(i) => {
                if p >= 1 {
                    out.push(self.inputs[i as usize]);
                }
            }
            Part::Node(c) => {
                let (o0, o1) = self.nodes[c as usize].outs;
                for s in o0..o1 {
                    let j = self.node_outs[s as usize] as usize;
                    let t = self.thr[j];
                    if t != 0 && t <= p {
                        out.push(self.heads[j]);
                    }
                }
            }
        }
    }

    /// Forward chaining through the whole cone with the inputs `pick` says
    /// true: whether the last head comes out true.
    fn forces(&self, sc: &mut Scratch, pick: &dyn Fn(usize) -> bool, clock: &mut Clock) -> Result<bool, End> {
        clock.pay((self.ants.len() + self.rule_at.len() + self.inputs.len()) as u64 + 1)?;
        sc.next();
        for i in 0..self.inputs.len() {
            if pick(i) {
                sc.on_input[i] = sc.stamp;
            }
        }
        for k in 0..self.heads.len() {
            if self.fires(sc, k) {
                sc.on_head[k] = sc.stamp;
            }
        }
        Ok(sc.on_head[self.heads.len() - 1] == sc.stamp)
    }

    /// The least g for which the first g inputs, all true, give the last
    /// head; 0 when all the inputs together do not. A set of fewer than g
    /// inputs that does not give it exists, so the budget is at least g - 1.
    fn floor(&self, sc: &mut Scratch, clock: &mut Clock) -> Result<u32, End> {
        let ni = self.inputs.len();
        if !self.forces(sc, &|_| true, clock)? {
            return Ok(0);
        }
        let (mut lo, mut hi) = (0usize, ni);
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if self.forces(sc, &|i| i < mid, clock)? {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        Ok(hi as u32)
    }

    /// Step 4: the count of every output of every node, the nodes from the
    /// leaves up. A count above `cap` is not looked for.
    fn counts(&mut self, sc: &mut Scratch, cap: u32, clock: &mut Clock) -> Result<(), End> {
        for n in 0..self.nodes.len() {
            let node = self.nodes[n];
            let (o0, o1) = (node.outs.0 as usize, node.outs.1 as usize);
            if o0 == o1 {
                continue;
            }
            match node.kind {
                Kind::One => {
                    clock.pay(node.cost as u64 + 2)?;
                    sc.next();
                    sc.on_input[node.lo as usize] = sc.stamp;
                    self.derive(sc, n);
                    for s in o0..o1 {
                        let j = self.node_outs[s] as usize;
                        if sc.on_head[j] == sc.stamp {
                            self.thr[j] = 1;
                        }
                    }
                }
                Kind::Two => {
                    let (ca, cb) = (self.part_size(node.a), self.part_size(node.b));
                    let each = node.cost as u64 + self.part_outs(node.a) + self.part_outs(node.b) + (o1 - o0) as u64 + 2;
                    let mut left = o1 - o0;
                    for cand in 1..=node.size().min(cap) {
                        if left == 0 {
                            break;
                        }
                        for s in o0..o1 {
                            sc.ok[s - o0] = self.thr[self.node_outs[s] as usize] == 0;
                        }
                        for p in cand.saturating_sub(cb)..=cand.min(ca) {
                            clock.pay(each)?;
                            sc.next();
                            self.give(sc, node.a, p);
                            self.give(sc, node.b, cand - p);
                            self.derive(sc, n);
                            for s in o0..o1 {
                                if sc.on_head[self.node_outs[s] as usize] != sc.stamp {
                                    sc.ok[s - o0] = false;
                                }
                            }
                        }
                        for s in o0..o1 {
                            if sc.ok[s - o0] {
                                self.thr[self.node_outs[s] as usize] = cand;
                                left -= 1;
                            }
                        }
                    }
                }
                Kind::Leaves => {
                    // every set of its inputs; bit c of an output's entry:
                    // some set of c inputs does not give it
                    let sz = node.size() as usize;
                    for s in o0..o1 {
                        sc.miss[s - o0] = 0;
                    }
                    for mask in 1u32..(1 << sz) {
                        clock.pay(node.cost as u64 + (sz + o1 - o0) as u64 + 2)?;
                        sc.next();
                        for i in 0..sz {
                            if mask >> i & 1 == 1 {
                                sc.on_input[node.lo as usize + i] = sc.stamp;
                            }
                        }
                        self.derive(sc, n);
                        for s in o0..o1 {
                            if sc.on_head[self.node_outs[s] as usize] != sc.stamp {
                                sc.miss[s - o0] |= 1 << mask.count_ones();
                            }
                        }
                    }
                    for s in o0..o1 {
                        for c in 1..=sz as u32 {
                            if sc.miss[s - o0] >> c & 1 == 0 {
                                if c <= cap {
                                    self.thr[self.node_outs[s] as usize] = c;
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether node `n` (single inputs only) gives head `h` from the inputs
    /// `pick` says true (by their place in the node).
    fn leaf_gives(&self, sc: &mut Scratch, n: usize, h: usize, pick: &dyn Fn(usize) -> bool) -> bool {
        let node = &self.nodes[n];
        sc.next();
        for i in 0..node.size() as usize {
            if pick(i) {
                sc.on_input[node.lo as usize + i] = sc.stamp;
            }
        }
        self.derive(sc, n);
        sc.on_head[h] == sc.stamp
    }
}

/// Step 3: the nodes, their parts and outputs. Some(why) when the cone is no
/// tree of mergers of the kinds that are read.
fn shape(cone: &mut Cone, clock: &mut Clock) -> Result<Option<Miss>, End> {
    let nh = cone.heads.len();
    let ni = cone.inputs.len() as u32;
    // the distinct runs, the smaller first
    let mut runs: Table<(u32, u32, u32)> = table(clock, nh)?;
    clock.pay(6 * nh as u64 + 1)?;
    for k in 0..nh {
        let (lo, hi) = cone.span[k];
        runs.push((hi - lo, lo, hi));
    }
    runs.sort_unstable();
    runs.dedup();
    let nn = runs.len();
    cone.nodes = table(clock, nn)?;
    for &(_, lo, hi) in runs.iter() {
        cone.nodes.push(Node { lo, hi, parent: u32::MAX, kind: Kind::One, a: Part::Input(lo), b: Part::Input(lo), kids: 0, kid: [0; 2], covered: 0, heads: (0, 0), outs: (0, 0), cost: 0 });
    }
    cone.node_of = table(clock, nh)?;
    for k in 0..nh {
        let (lo, hi) = cone.span[k];
        let at = runs.binary_search(&(hi - lo, lo, hi)).expect("a run of the list");
        cone.node_of.push(at as u32);
    }
    drop(runs);
    // the last head depends on every input
    if cone.nodes[nn - 1].lo != 0 || cone.nodes[nn - 1].hi != ni - 1 || cone.node_of[nh - 1] as usize != nn - 1 {
        return Ok(Some("root"));
    }
    // two runs are nested or apart: by where they start, the longer first
    let mut order: Table<u32> = table(clock, nn)?;
    order.extend(0..nn as u32);
    clock.pay(4 * nn as u64 + 1)?;
    {
        let nodes = &cone.nodes;
        order.sort_unstable_by_key(|&n| (nodes[n as usize].lo, std::cmp::Reverse(nodes[n as usize].hi)));
    }
    let mut up: Table<u32> = table(clock, nn)?;
    for &n in order.iter() {
        let (lo, hi) = (cone.nodes[n as usize].lo, cone.nodes[n as usize].hi);
        while let Some(&t) = up.last() {
            if cone.nodes[t as usize].hi < lo {
                up.pop();
            } else {
                break;
            }
        }
        if let Some(&t) = up.last() {
            if hi > cone.nodes[t as usize].hi {
                return Ok(Some("overlap"));
            }
            cone.nodes[n as usize].parent = t;
            let size = hi - lo + 1;
            let above = &mut cone.nodes[t as usize];
            if (above.kids as usize) < 2 {
                above.kid[above.kids as usize] = n;
            }
            above.kids += 1;
            above.covered += size;
        }
        up.push(n);
    }
    drop(up);
    drop(order);
    // the parts of every node
    for n in 0..nn {
        let node = cone.nodes[n];
        let size = node.size();
        let own = size - node.covered;
        let (kind, a, b) = match (node.kids, own) {
            (0, 1) => (Kind::One, Part::Input(node.lo), Part::Input(node.lo)),
            (0, 2) => (Kind::Two, Part::Input(node.lo), Part::Input(node.hi)),
            (0, _) if size as usize <= LEAF_NODE => (Kind::Leaves, Part::Input(node.lo), Part::Input(node.hi)),
            (1, 1) => {
                // the node below is all but the first input, or all but the last
                let below = cone.nodes[node.kid[0] as usize];
                (Kind::Two, Part::Node(node.kid[0]), Part::Input(if below.lo == node.lo { node.hi } else { node.lo }))
            }
            (2, 0) => {
                let (x, y) = (node.kid[0], node.kid[1]);
                if cone.nodes[x as usize].lo < cone.nodes[y as usize].lo {
                    (Kind::Two, Part::Node(x), Part::Node(y))
                } else {
                    (Kind::Two, Part::Node(y), Part::Node(x))
                }
            }
            _ => return Ok(Some("parts")),
        };
        let node = &mut cone.nodes[n];
        node.kind = kind;
        node.a = a;
        node.b = b;
    }
    // what the rules read: a head of the node itself or an output of a node
    // just below it, or a single input of the node's own
    cone.is_out = table_of(clock, nh, false)?;
    clock.pay((cone.ants.len() + cone.rule_at.len() + nh) as u64 + 1)?;
    for k in 0..nh {
        let n = cone.node_of[k];
        let node = cone.nodes[n as usize];
        let mut cost = 1u32;
        for r in cone.rule_start[k] as usize..cone.rule_start[k + 1] as usize {
            cost += 1;
            for at in cone.rule_at[r] as usize..cone.rule_at[r + 1] as usize {
                cost += 1;
                let tag = cone.ants[at];
                if tag & 1 == 1 {
                    let own = match node.kind {
                        Kind::One | Kind::Leaves => true,
                        Kind::Two => node.a == Part::Input(tag >> 1) || node.b == Part::Input(tag >> 1),
                    };
                    if !own {
                        return Ok(Some("covered"));
                    }
                } else {
                    let j = (tag >> 1) as usize;
                    let below = cone.node_of[j];
                    if below != n {
                        if cone.nodes[below as usize].parent != n {
                            return Ok(Some("skip"));
                        }
                        cone.is_out[j] = true;
                    }
                }
            }
        }
        let node = &mut cone.nodes[n as usize];
        node.cost = node.cost.saturating_add(cost);
    }
    cone.is_out[nh - 1] = true;
    // the heads of every node and its outputs, in the order of the walk
    let mut at: Table<u32> = table_of(clock, nn + 1, 0u32)?;
    let mut out_at: Table<u32> = table_of(clock, nn + 1, 0u32)?;
    clock.pay(4 * nh as u64 + 2 * nn as u64 + 1)?;
    let mut n_outs = 0usize;
    for k in 0..nh {
        at[cone.node_of[k] as usize + 1] += 1;
        if cone.is_out[k] {
            out_at[cone.node_of[k] as usize + 1] += 1;
            n_outs += 1;
        }
    }
    for n in 0..nn {
        at[n + 1] += at[n];
        out_at[n + 1] += out_at[n];
        cone.nodes[n].heads = (at[n], at[n + 1]);
        cone.nodes[n].outs = (out_at[n], out_at[n + 1]);
    }
    cone.node_heads = table_of(clock, nh, 0u32)?;
    cone.node_outs = table_of(clock, n_outs, 0u32)?;
    for k in 0..nh {
        let n = cone.node_of[k] as usize;
        cone.node_heads[at[n] as usize] = k as u32;
        at[n] += 1;
        if cone.is_out[k] {
            cone.node_outs[out_at[n] as usize] = k as u32;
            out_at[n] += 1;
        }
    }
    cone.thr = table_of(clock, nh, 0u32)?;
    Ok(None)
}

// ---------------------------------------------------------------------------
// chains, rows and patterns
// ---------------------------------------------------------------------------

/// The paths of variables that the inputs' pairs make. Chain c is
/// `vars[at[c]..at[c + 1]]`; `edges[e]` is the input between `vars[e]` and
/// `vars[e + 1]` (the entry at a chain's last variable is not used).
struct Chains {
    vars: Table<u32>,
    edges: Table<u32>,
    at: Table<u32>,
}

/// A row: its first variable, and its relaxation literals `edges[e0..e1]`.
#[derive(Clone, Copy, Debug)]
struct Row {
    var: u32,
    e0: u32,
    e1: u32,
}

impl Chains {
    fn len(&self) -> usize {
        self.at.len() - 1
    }

    /// How many rows the split of every chain into `p` equal segments has.
    fn rows(&self, p: usize) -> usize {
        let mut rows = 0;
        for c in 0..self.len() {
            let n = (self.at[c + 1] - self.at[c]) as usize;
            if n % p == 0 && n / p >= 2 {
                rows += p;
            }
        }
        rows
    }

    /// Those rows, appended to `rows` (which has room for them).
    fn rows_of(&self, p: usize, rows: &mut Vec<Row>) {
        for c in 0..self.len() {
            let (s, n) = (self.at[c] as usize, (self.at[c + 1] - self.at[c]) as usize);
            if n % p != 0 || n / p < 2 {
                continue;
            }
            let q = n / p;
            for i in 0..p {
                rows.push(Row { var: self.vars[s + i * q], e0: (s + i * q) as u32, e1: (s + (i + 1) * q - 1) as u32 });
            }
        }
    }
}

/// Step 5: a variable with one pair is where a chain starts; it runs on while
/// every variable it comes to has two pairs, and it is dropped when it comes
/// to a variable with more, or to one that a chain has been to.
fn chains(cone: &Cone, clock: &mut Clock) -> Result<Chains, End> {
    let ni = cone.inputs.len();
    // (variable, input) for both variables of every input's pair, by variable
    let mut ends: Table<(u32, u32)> = table(clock, 2 * ni)?;
    clock.pay(16 * ni as u64 + 1)?;
    for i in 0..ni {
        let (x, y) = cone.pair[i];
        ends.push((x >> 1, i as u32));
        ends.push((y >> 1, i as u32));
    }
    ends.sort_unstable();
    // where each variable's entries start
    let mut first: Table<u32> = table(clock, 2 * ni + 1)?;
    for e in 0..ends.len() {
        if e == 0 || ends[e].0 != ends[e - 1].0 {
            first.push(e as u32);
        }
    }
    let nvert = first.len();
    first.push(ends.len() as u32);
    let mut seen: Table<bool> = table_of(clock, nvert, false)?;
    let mut ch = Chains { vars: table(clock, nvert)?, edges: table(clock, nvert)?, at: table(clock, nvert + 1)? };
    ch.at.push(0);
    for u in 0..nvert {
        if seen[u] || first[u + 1] - first[u] != 1 {
            continue;
        }
        let begin = ch.vars.len();
        let mut ok = true;
        let (mut cur, mut prev) = (u, u32::MAX);
        ch.vars.push(ends[first[u] as usize].0);
        loop {
            clock.pay(32)?;
            seen[cur] = true;
            let (s, e) = (first[cur] as usize, first[cur + 1] as usize);
            if e - s > 2 {
                ok = false;
                break;
            }
            let Some(&(here, edge)) = ends[s..e].iter().find(|&&(_, i)| i != prev) else { break };
            let (x, y) = cone.pair[edge as usize];
            let other = if x >> 1 == here { y >> 1 } else { x >> 1 };
            // the other variable's place among the variables
            let (mut lo, mut hi) = (0usize, nvert);
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                if ends[first[mid] as usize].0 <= other {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            if seen[lo] {
                ok = false;
                break;
            }
            ch.edges.push(edge);
            ch.vars.push(other);
            prev = edge;
            cur = lo;
        }
        if ok && ch.vars.len() - begin >= 2 {
            ch.edges.push(u32::MAX);
            ch.at.push(ch.vars.len() as u32);
        } else {
            ch.vars.truncate(begin);
            ch.edges.truncate(begin);
        }
    }
    Ok(ch)
}

/// A budget that has rows: what the later steps need of it.
struct Found {
    cone: Cone,
    chains: Chains,
    /// the first `floor` inputs, all true, give the output, and fewer of them do not
    floor: u32,
    /// the root output's count, 0 when it was not looked for or is above the cap
    m: u32,
    /// by split: its rows, and whether it is to be probed
    rows: [usize; 4],
    probe: [bool; 4],
}

/// A split that was probed.
struct Split {
    p: usize,
    rows: Table<Row>,
    /// the patterns of every set (pattern 2 r: row r's first variable true;
    /// 2 r + 1: false), set s is `sets[set_at[s]..set_at[s + 1]]`
    sets: Table<u32>,
    set_at: Table<u32>,
    /// rows less sets: at least so many of the rows' relaxation literals are
    /// true. None when the cover has more sets than rows: there is no bound
    /// then, and nothing to compare a budget with (a budget of 0 is not
    /// "equal to the bound": with R rows and no relaxation exactly R patterns
    /// are true, so one of more than R sets has none, and the clause "one
    /// pattern of every set is true" would be false).
    bound: Option<usize>,
}

/// The literals of pattern `a`, appended to `out`: the row's first variable
/// true or false, and every relaxation literal of the row false.
fn pattern(fd: &Found, rows: &[Row], a: usize, out: &mut Vec<Lit>) {
    let row = rows[a / 2];
    out.push(2 * row.var + (a & 1) as u32);
    for e in row.e0..row.e1 {
        out.push(fd.cone.inputs[fd.chains.edges[e as usize] as usize] ^ 1);
    }
}

#[inline]
fn set_bit(adj: &mut [u64], words: usize, a: usize, b: usize) {
    adj[a * words + b / 64] |= 1 << (b % 64);
}

/// Step 6, the probing: which two patterns of different rows run into a
/// conflict when both are set. `adj` gets a bit for every such two, for the
/// two patterns of a row, and for a pattern that fails alone with every other.
fn probe(chk: &mut Checker, fd: &Found, rows: &[Row], adj: &mut [u64], words: usize, probes: &mut u64) -> Result<(), End> {
    let n = 2 * rows.len();
    let total: usize = rows.iter().map(|r| 2 * (1 + (r.e1 - r.e0) as usize)).sum();
    let mut pat: Table<Lit> = table(chk.clock(), total)?;
    let mut at: Table<u32> = table(chk.clock(), n + 1)?;
    at.push(0);
    for a in 0..n {
        pattern(fd, rows, a, &mut pat);
        at.push(pat.len() as u32);
    }
    let mut failed: Table<bool> = table_of(chk.clock(), n, false)?;
    let base = chk.mark();
    for a in 0..n {
        *probes += 1;
        if chk.assume(&pat[at[a] as usize..at[a + 1] as usize])? {
            failed[a] = true;
            chk.back_to(base);
            continue;
        }
        let mark = chk.mark();
        for b in a + 1..n {
            if b / 2 == a / 2 {
                continue;
            }
            *probes += 1;
            let hit = chk.assume(&pat[at[b] as usize..at[b + 1] as usize])?;
            chk.back_to(mark);
            if hit {
                set_bit(adj, words, a, b);
                set_bit(adj, words, b, a);
            }
        }
        chk.back_to(base);
    }
    chk.clock().pay((n * words) as u64 + 1)?;
    for a in 0..n {
        set_bit(adj, words, a, a ^ 1);
        if failed[a] {
            for b in 0..n {
                if b != a {
                    set_bit(adj, words, a, b);
                    set_bit(adj, words, b, a);
                }
            }
        }
    }
    Ok(())
}

/// Step 6, the cover: sets of patterns that exclude each other two by two,
/// every pattern in one set. Greedy: the open pattern with the most open
/// neighbours starts a set, and the set takes, one at a time, the candidate
/// with the most neighbours among the candidates (the lowest number among
/// equals).
fn cover(clock: &mut Clock, adj: &[u64], n: usize, words: usize, sets: &mut Vec<u32>, set_at: &mut Vec<u32>) -> Result<(), End> {
    let mut free: Table<u64> = table_of(clock, words, 0u64)?;
    let mut cand: Table<u64> = table_of(clock, words, 0u64)?;
    for a in 0..n {
        free[a / 64] |= 1 << (a % 64);
    }
    let common = |x: usize, with: &[u64]| -> u32 { (0..words).map(|w| (adj[x * words + w] & with[w]).count_ones()).sum() };
    let most = |within: &[u64]| -> usize {
        let mut best = (0u32, usize::MAX);
        for x in 0..n {
            if within[x / 64] >> (x % 64) & 1 == 1 {
                let c = common(x, within);
                if best.1 == usize::MAX || c > best.0 {
                    best = (c, x);
                }
            }
        }
        best.1
    };
    set_at.push(0);
    let mut left = n;
    while left > 0 {
        clock.pay((left * words) as u64 + n as u64 / 8 + 1)?;
        let v = most(&free);
        let begin = sets.len();
        sets.push(v as u32);
        for w in 0..words {
            cand[w] = adj[v * words + w] & free[w];
        }
        loop {
            let open: u32 = cand.iter().map(|w| w.count_ones()).sum();
            if open == 0 {
                break;
            }
            clock.pay((open as usize * words) as u64 + n as u64 / 8 + 1)?;
            let x = most(&cand);
            sets.push(x as u32);
            for w in 0..words {
                cand[w] &= adj[x * words + w];
            }
        }
        for &x in sets[begin..].iter() {
            free[x as usize / 64] &= !(1 << (x % 64));
        }
        left -= sets.len() - begin;
        sets[begin..].sort_unstable();
        set_at.push(sets.len() as u32);
    }
    Ok(())
}

/// One split, probed and covered.
fn split(chk: &mut Checker, fd: &Found, p: usize, n_rows: usize, probes: &mut u64) -> Result<Split, End> {
    chk.clock().step("exclusions");
    let mut rows: Table<Row> = table(chk.clock(), n_rows)?;
    fd.chains.rows_of(p, &mut rows);
    let n = 2 * rows.len();
    let words = n.div_ceil(64);
    let mut adj: Table<u64> = table_of(chk.clock(), n * words, 0u64)?;
    probe(chk, fd, &rows, &mut adj, words, probes)?;
    chk.clock().step("cover");
    let mut sets: Table<u32> = table(chk.clock(), n)?;
    let mut set_at: Table<u32> = table(chk.clock(), n + 1)?;
    cover(chk.clock(), &adj, n, words, &mut sets, &mut set_at)?;
    let bound = rows.len().checked_sub(set_at.len() - 1);
    Ok(Split { p, rows, sets, set_at, bound })
}

// ---------------------------------------------------------------------------
// the pass's own check of what it is about to claim
// ---------------------------------------------------------------------------

/// Every fact the argument uses, tried again from the formula's clauses by
/// the stage's propagator for such checks. Some(what) names the first that
/// does not hold: it never should.
fn recheck(chk: &mut Checker, fd: &Found, sp: &Split, goal: Goal, sc: &mut Scratch, cases: &mut u64) -> Result<Option<&'static str>, End> {
    let cone = &fd.cone;
    let (ni, nrows, nsets) = (cone.inputs.len(), sp.rows.len(), sp.set_at.len() - 1);
    let m = fd.m;
    // the adding up: every relaxation literal of a row is an input of the
    // budget and is in one row only; every pattern is in one set
    let mut used: Table<bool> = table_of(chk.clock(), ni, false)?;
    chk.clock().pay((ni + 2 * nrows) as u64 + 1)?;
    let mut longest = 0usize;
    for row in sp.rows.iter() {
        longest = longest.max((row.e1 - row.e0) as usize + 1);
        for e in row.e0..row.e1 {
            let i = fd.chains.edges[e as usize] as usize;
            if i >= ni || used[i] {
                return Ok(Some("rows"));
            }
            used[i] = true;
        }
    }
    let mut placed: Table<bool> = table_of(chk.clock(), 2 * nrows, false)?;
    for &a in sp.sets.iter() {
        if a as usize >= 2 * nrows || placed[a as usize] {
            return Ok(Some("sets"));
        }
        placed[a as usize] = true;
    }
    // (the budget is m - 1: below the bound for a refutation, equal to it otherwise)
    let fits = match sp.bound {
        Some(bound) if goal == Goal::Refute => bound >= m as usize,
        Some(bound) => bound + 1 == m as usize,
        None => false,
    };
    if placed.iter().any(|&p| !p) || nrows < nsets || Some(nrows - nsets) != sp.bound || m == 0 || !fits {
        return Ok(Some("sum"));
    }
    // the literals of one trial
    let most_outs = cone.nodes.iter().map(|n| (n.outs.1 - n.outs.0) as usize).max().unwrap_or(0);
    let mut lits: Table<Lit> = table(chk.clock(), (2 * longest).max(2 * most_outs + 2).max(LEAF_NODE + 2))?;
    let base = chk.mark();
    // the budget's output is false: the unit clause the reading began at
    let hit = chk.assume(&[cone.heads[cone.heads.len() - 1]])?;
    chk.back_to(base);
    if !hit {
        return Ok(Some("unit"));
    }
    // two patterns of one set exclude each other
    for s in 0..nsets {
        let q = &sp.sets[sp.set_at[s] as usize..sp.set_at[s + 1] as usize];
        for i in 1..q.len() {
            for j in 0..i {
                lits.clear();
                pattern(fd, &sp.rows, q[j] as usize, &mut lits);
                pattern(fd, &sp.rows, q[i] as usize, &mut lits);
                let hit = chk.assume(&lits)?;
                chk.back_to(base);
                if !hit {
                    return Ok(Some("not-both"));
                }
            }
        }
    }
    // the budget: every case of every count that the proof uses
    for n in 0..cone.nodes.len() {
        let node = cone.nodes[n];
        for s in node.outs.0..node.outs.1 {
            let h = cone.node_outs[s as usize] as usize;
            let j = cone.thr[h];
            if j == 0 || j > m {
                continue;
            }
            match node.kind {
                Kind::One => {
                    *cases += 1;
                    let hit = chk.assume(&[cone.inputs[node.lo as usize], cone.heads[h] ^ 1])?;
                    chk.back_to(base);
                    if !hit {
                        return Ok(Some("budget"));
                    }
                }
                Kind::Two => {
                    let (ca, cb) = (cone.part_size(node.a), cone.part_size(node.b));
                    for p in j.saturating_sub(cb)..=j.min(ca) {
                        lits.clear();
                        cone.given(node.a, p, &mut lits);
                        cone.given(node.b, j - p, &mut lits);
                        lits.push(cone.heads[h] ^ 1);
                        *cases += 1;
                        let hit = chk.assume(&lits)?;
                        chk.back_to(base);
                        if !hit {
                            return Ok(Some("budget"));
                        }
                    }
                }
                Kind::Leaves => {
                    let sz = node.size() as usize;
                    for mask in 1u32..(1 << sz) {
                        if mask.count_ones() != j {
                            continue;
                        }
                        lits.clear();
                        for i in 0..sz {
                            if mask >> i & 1 == 1 {
                                lits.push(cone.inputs[node.lo as usize + i]);
                            }
                        }
                        lits.push(cone.heads[h] ^ 1);
                        *cases += 1;
                        let hit = chk.assume(&lits)?;
                        chk.back_to(base);
                        if !hit {
                            return Ok(Some("budget"));
                        }
                    }
                }
            }
        }
    }
    // and the whole cone on three sets of m inputs: the first, the last, and
    // m spread over all of them
    let m = m as usize;
    for which in 0..3 {
        let pick = |i: usize| match which {
            0 => i < m,
            1 => i >= ni - m,
            _ => (i * m) / ni != ((i + 1) * m) / ni,
        };
        if !cone.forces(sc, &pick, chk.clock())? {
            return Ok(Some("cone"));
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// the proof
// ---------------------------------------------------------------------------

/// The proof's lines, counted, and written when there is a writer. The same
/// code runs twice: once with no writer, to count every line and term before
/// the first is written, and once to write.
struct Out<'w, 'c, 'a, 'k> {
    w: Option<&'w mut Writer>,
    /// the counting run pays for its own work, a line at a time
    clock: Option<&'c mut Clock<'a>>,
    /// the second run: its work is paid for, and all it asks of the clock is
    /// whether the stop flag is up, once every `STEP` units
    paid: bool,
    since: u64,
    /// the clauses for the search are listed here (not by the counting run)
    keep: Option<&'k mut Kept>,
    /// how many they are, and their literals
    kept: (u64, u64),
    /// the number of the last constraint
    id: u64,
    lines: u64,
    terms: u64,
    /// work that is no line's own and that the run that writes does again
    /// (the cases of a node of single inputs)
    scans: u64,
    /// the most tokens of a `pol` line
    longest: usize,
    toks: usize,
    line: String,
}

/// What a proof is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Goal {
    /// the budget is below the bound: the empty clause
    Refute,
    /// the budget equals the bound: unit clauses and two-literal clauses
    /// over the formula's own variables
    Units,
    /// the same, and the pattern variables with their clauses
    Patterns,
}

/// The clauses a proof hands to the search, in one list, each ended by a 0,
/// and the proof line of each.
struct Kept {
    lits: Table<i32>,
    ids: Table<u64>,
}

impl Out<'_, '_, '_, '_> {
    /// A clause for the search: line `id` of the proof.
    fn keep(&mut self, clause: &[i32], id: u64) {
        self.kept.0 += 1;
        self.kept.1 += clause.len() as u64;
        if let Some(k) = self.keep.as_mut() {
            k.lits.extend_from_slice(clause);
            k.lits.push(0);
            k.ids.push(id);
        }
    }

    /// Work of the counting run that is no line's own.
    fn charge(&mut self, units: u64) -> std::io::Result<()> {
        if let Some(clock) = self.clock.as_mut() {
            let over = if self.paid {
                self.since += units;
                if self.since < crate::structpair::STEP {
                    return Ok(());
                }
                self.since = 0;
                clock.poll().is_err()
            } else {
                clock.pay(units).is_err()
            };
            if over {
                return Err(std::io::Error::other("the pass's work limit, or the stop flag"));
            }
        }
        Ok(())
    }

    /// Work that both runs do: counted, so that the run that writes is paid
    /// for before its first line.
    fn scan(&mut self, units: u64) -> std::io::Result<()> {
        self.scans += units;
        self.charge(units)
    }

    fn took(&mut self, got: Option<u64>, terms: usize) -> std::io::Result<u64> {
        self.charge(terms as u64 + 1)?;
        self.id += 1;
        self.lines += 1;
        self.terms += terms as u64 + 1;
        match got {
            Some(id) if id != self.id => Err(std::io::Error::other("the proof's line numbers do not run on")),
            _ => Ok(self.id),
        }
    }

    fn red(&mut self, terms: &[(i64, i32)], rhs: i64, var: i32, value: bool) -> std::io::Result<u64> {
        let got = match self.w.as_mut() {
            Some(w) => Some(w.red_terms(terms, rhs, var, value)?),
            None => None,
        };
        self.took(got, terms.len() + 2)
    }

    fn rup(&mut self, clause: &[i32]) -> std::io::Result<u64> {
        let got = match self.w.as_mut() {
            Some(w) => Some(w.rup(clause)?),
            None => None,
        };
        self.took(got, clause.len())
    }

    /// A `pol` line begins; its tokens follow, then `end`.
    fn pol(&mut self) {
        self.toks = 0;
        self.line.clear();
    }

    fn num(&mut self, n: u64) {
        self.toks += 1;
        if self.w.is_some() {
            let _ = write!(self.line, "{}{}", if self.line.is_empty() { "" } else { " " }, n);
        }
    }

    /// A literal as a term of a `pol` line: the axiom "this literal is at least 0".
    fn lit(&mut self, l: i32) {
        self.toks += 1;
        if self.w.is_some() {
            let _ = write!(self.line, "{}{}x{}", if self.line.is_empty() { "" } else { " " }, if l < 0 { "~" } else { "" }, l.unsigned_abs());
        }
    }

    fn op(&mut self, op: &str) {
        self.toks += 1;
        if self.w.is_some() {
            self.line.push(' ');
            self.line.push_str(op);
        }
    }

    fn end(&mut self) -> std::io::Result<u64> {
        self.longest = self.longest.max(self.toks);
        let got = match self.w.as_mut() {
            Some(w) => Some(w.pol(&self.line)?),
            None => None,
        };
        self.took(got, self.toks)
    }
}

/// The lists the proof writer fills, made before the first line.
struct Bufs {
    terms: Table<(i64, i32)>,
    clause: Table<i32>,
    /// by node: its first fresh variable t(S,1), and the line of D1(S,1)
    node_var: Table<i32>,
    node_id: Table<u64>,
    set_id: Table<u64>,
    counts: Table<u32>,
    in_row: Table<bool>,
    prefix: Vec<bool>,
}

/// The lines of D1(S,j) and D2(S,j): they are written one after the other,
/// j rising.
#[inline]
fn d1(node_id: &[u64], n: usize, j: u32) -> u64 {
    node_id[n] + 2 * (j as u64 - 1)
}

#[inline]
fn d2(node_id: &[u64], n: usize, j: u32) -> u64 {
    node_id[n] + 2 * (j as u64 - 1) + 1
}

/// The literal for "at least j inputs of node n are true": the node's fresh
/// variable, or for a node of one input that input (j is 1).
fn t_node(cone: &Cone, node_var: &[i32], n: usize, j: u32) -> i32 {
    let node = &cone.nodes[n];
    if node.lo == node.hi {
        dimacs(cone.inputs[node.lo as usize])
    } else {
        node_var[n] + (j as i32 - 1)
    }
}

fn t_part(cone: &Cone, node_var: &[i32], part: Part, j: u32) -> i32 {
    match part {
        Part::Input(i) => dimacs(cone.inputs[i as usize]),
        Part::Node(c) => t_node(cone, node_var, c as usize, j),
    }
}

/// The clauses for one output of a node of single inputs: the output follows
/// from "at least j inputs", shown by cases over a prefix of the inputs. A
/// case is closed when unit propagation closes it: more inputs false than j
/// leaves, or as many (then the others are true), or enough true already.
#[allow(clippy::too_many_arguments)]
fn leaf(out: &mut Out, cone: &Cone, sc: &mut Scratch, n: usize, h: usize, j: u32, tj: i32, prefix: &mut Vec<bool>, clause: &mut Vec<i32>) -> std::io::Result<()> {
    let node = cone.nodes[n];
    let sz = node.size() as usize;
    let len = prefix.len();
    let falses = prefix.iter().filter(|&&v| !v).count();
    let spare = sz - j as usize;
    out.scan(2 * node.cost as u64 + sz as u64 + 2)?;
    let mut closed = falses > spare;
    if !closed && falses == spare {
        closed = cone.leaf_gives(sc, n, h, &|i| i >= len || prefix[i]);
    }
    if !closed {
        closed = cone.leaf_gives(sc, n, h, &|i| i < len && prefix[i]);
    }
    if !closed {
        for value in [true, false] {
            prefix.push(value);
            leaf(out, cone, sc, n, h, j, tj, prefix, clause)?;
            prefix.pop();
        }
    }
    clause.clear();
    for (i, &v) in prefix.iter().enumerate() {
        let l = dimacs(cone.inputs[node.lo as usize + i]);
        clause.push(if v { -l } else { l });
    }
    clause.push(-tj);
    clause.push(dimacs(cone.heads[h]));
    out.rup(clause)?;
    Ok(())
}

/// Every line of the proof, in the order of the module's heading. Returns the
/// last line: for `Goal::Refute` the empty clause.
fn emit(out: &mut Out, fd: &Found, sp: &Split, goal: Goal, first_var: i32, sc: &mut Scratch, bufs: &mut Bufs) -> std::io::Result<u64> {
    let (cone, ch) = (&fd.cone, &fd.chains);
    let m = fd.m;
    let ni = cone.inputs.len();
    let nrows = sp.rows.len();
    let nsets = sp.set_at.len() - 1;
    let input = |i: u32| dimacs(cone.inputs[i as usize]);
    let z = |a: u32| first_var + a as i32;
    let Bufs { terms, clause, node_var, node_id, set_id, counts, in_row, prefix } = bufs;
    // the pattern variables
    for (r, row) in sp.rows.iter().enumerate() {
        let bs = &ch.edges[row.e0 as usize..row.e1 as usize];
        let nb = bs.len() as i64;
        for away in 0..2u32 {
            let zv = z(2 * r as u32 + away);
            let first = if away == 0 { row.var as i32 } else { -(row.var as i32) };
            terms.clear();
            terms.push((nb + 1, -zv));
            terms.push((1, first));
            terms.extend(bs.iter().map(|&e| (1, -input(e))));
            out.red(terms, nb + 1, zv, false)?;
            terms.clear();
            terms.push((1, zv));
            terms.push((1, -first));
            terms.extend(bs.iter().map(|&e| (1, input(e))));
            let all = out.red(terms, 1, zv, true)?;
            if goal == Goal::Patterns {
                // the definition as clauses, for the search
                clause.clear();
                clause.push(zv);
                clause.push(-first);
                clause.extend(bs.iter().map(|&e| input(e)));
                out.keep(clause, all);
                let id = out.rup(&[-zv, first])?;
                out.keep(&[-zv, first], id);
                for &e in bs {
                    let id = out.rup(&[-zv, -input(e)])?;
                    out.keep(&[-zv, -input(e)], id);
                }
            }
        }
    }
    // a row has one of its two patterns, or a relaxation
    let row0 = out.id + 1;
    for (r, row) in sp.rows.iter().enumerate() {
        clause.clear();
        clause.push(z(2 * r as u32));
        clause.push(z(2 * r as u32 + 1));
        clause.extend(ch.edges[row.e0 as usize..row.e1 as usize].iter().map(|&e| input(e)));
        let id = out.rup(clause)?;
        if goal == Goal::Patterns {
            out.keep(clause, id);
        }
    }
    // at most one pattern of every set
    set_id.clear();
    for s in 0..nsets {
        let q = &sp.sets[sp.set_at[s] as usize..sp.set_at[s + 1] as usize];
        if q.len() == 1 {
            set_id.push(0);
            continue;
        }
        // "not both" for members j < i, in the order (0,1) (0,2) (1,2) (0,3) ..
        let first = out.id + 1;
        let pair = |j: u64, i: u64| first + i * (i - 1) / 2 + j;
        for i in 1..q.len() {
            for j in 0..i {
                let id = out.rup(&[-z(q[j]), -z(q[i])])?;
                if goal == Goal::Patterns {
                    out.keep(&[-z(q[j]), -z(q[i])], id);
                }
            }
        }
        // at most one of the first i + 1, from the first i: times i - 1,
        // plus the i pairs with the next member, divided by i
        let mut amo = pair(0, 1);
        for i in 2..q.len() as u64 {
            out.pol();
            out.num(amo);
            out.num(i - 1);
            out.op("*");
            for j in 0..i {
                out.num(pair(j, i));
                out.op("+");
            }
            out.num(i);
            out.op("d");
            amo = out.end()?;
        }
        set_id.push(amo);
    }
    // the rows added up, and the sets: the patterns cancel
    out.pol();
    for r in 0..nrows as u64 {
        out.num(row0 + r);
        if r > 0 {
            out.op("+");
        }
    }
    for s in 0..nsets {
        if set_id[s] == 0 {
            // a set of one: its pattern weakened away
            out.lit(-z(sp.sets[sp.set_at[s] as usize]));
        } else {
            out.num(set_id[s]);
        }
        out.op("+");
    }
    let lower = out.end()?;
    // the budget: "at least j of node S", j up to the root's count
    let mut var = first_var + 2 * nrows as i32;
    for n in 0..cone.nodes.len() {
        let node = cone.nodes[n];
        let size = node.size();
        if size == 1 {
            continue;
        }
        let top = size.min(m);
        node_var[n] = var;
        node_id[n] = out.id + 1;
        for j in 1..=top {
            let t = var + (j as i32 - 1);
            terms.clear();
            terms.push((j as i64, -t));
            terms.extend((node.lo..=node.hi).map(|i| (1, input(i))));
            out.red(terms, j as i64, t, false)?;
            let need = (size - j + 1) as i64;
            terms.clear();
            terms.push((need, t));
            terms.extend((node.lo..=node.hi).map(|i| (1, -input(i))));
            out.red(terms, need, t, true)?;
        }
        var += top as i32;
        for j in 1..top {
            out.pol();
            out.num(d1(node_id, n, j + 1));
            out.num(d2(node_id, n, j));
            out.op("+");
            out.op("s");
            out.end()?;
        }
    }
    // every output's lemma, the nodes from the leaves up
    for n in 0..cone.nodes.len() {
        let node = cone.nodes[n];
        let (o0, o1) = (node.outs.0 as usize, node.outs.1 as usize);
        match node.kind {
            Kind::One => {
                let b = input(node.lo);
                for s in o0..o1 {
                    let h = cone.node_outs[s] as usize;
                    if cone.thr[h] == 1 {
                        out.rup(&[-b, dimacs(cone.heads[h])])?;
                    }
                }
            }
            Kind::Two => {
                let (ca, cb) = (cone.part_size(node.a), cone.part_size(node.b));
                counts.clear();
                counts.extend((o0..o1).map(|s| cone.thr[cone.node_outs[s] as usize]).filter(|&j| j != 0 && j <= m));
                counts.sort_unstable();
                counts.dedup();
                // at least j of the node: at least x of one part or at least
                // y of the other, for x + y = j + 1
                for &j in counts.iter() {
                    for x in 1..=(ca + 1).min(j) {
                        let y = j + 1 - x;
                        if y > cb + 1 {
                            continue;
                        }
                        out.pol();
                        out.num(d1(node_id, n, j));
                        for (part, c, v) in [(node.a, ca, x), (node.b, cb, y)] {
                            if v == c + 1 {
                                // more than the part has: its inputs weakened away
                                for i in cone.part_inputs(part) {
                                    out.lit(-input(i));
                                    out.op("+");
                                }
                            } else if c > 1 {
                                let Part::Node(k) = part else { unreachable!("a part of more than one input is a node") };
                                out.num(d2(node_id, k as usize, v));
                                out.op("+");
                            }
                        }
                        out.op("s");
                        out.end()?;
                    }
                }
                for s in o0..o1 {
                    let h = cone.node_outs[s] as usize;
                    let j = cone.thr[h];
                    if j == 0 || j > m {
                        continue;
                    }
                    let (tj, hl) = (t_node(cone, node_var, n, j), dimacs(cone.heads[h]));
                    for q in (j.saturating_sub(cb) + 1..=j.min(ca)).rev() {
                        out.rup(&[-tj, hl, -t_part(cone, node_var, node.a, q)])?;
                    }
                    out.rup(&[-tj, hl])?;
                }
            }
            Kind::Leaves => {
                for s in o0..o1 {
                    let h = cone.node_outs[s] as usize;
                    let j = cone.thr[h];
                    if j == 0 || j > m {
                        continue;
                    }
                    prefix.clear();
                    leaf(out, cone, sc, n, h, j, t_node(cone, node_var, n, j), prefix, clause)?;
                }
            }
        }
    }
    // the root: its output is false, so fewer than m inputs are true
    let root = cone.nodes.len() - 1;
    let size = cone.nodes[root].size();
    let unit = out.rup(&[-t_node(cone, node_var, root, m)])?;
    out.pol();
    out.num(d2(node_id, root, m));
    out.num(unit);
    out.num((size - m + 1) as u64);
    out.op("*");
    out.op("+");
    let budget = out.end()?;
    if goal == Goal::Refute {
        // at least L of the rows' relaxation literals, at most m - 1 of all
        out.pol();
        out.num(lower);
        out.num(budget);
        out.op("+");
        for i in 0..ni {
            if !in_row[i] {
                out.lit(input(i as u32));
                out.op("+");
            }
        }
        out.end()?;
        return out.rup(&[]);
    }
    // The budget equals the bound: at least L of the rows' relaxation
    // literals are true and at most L of all. So every sum above holds with
    // nothing to spare.
    // No relaxation literal outside the rows is true: lower + budget is
    // "the |outside| literals outside are all false"
    if in_row.iter().any(|&r| !r) {
        out.pol();
        out.num(lower);
        out.num(budget);
        out.op("+");
        out.end()?;
        for i in 0..ni {
            if !in_row[i] {
                let unit = [-input(i as u32)];
                let id = out.rup(&unit)?;
                out.keep(&unit, id);
            }
        }
    }
    // At most one literal of a row's clause is true: the other rows, the
    // sets and the budget added up leave "of this row's two patterns and its
    // relaxation literals, all but one are false"
    for (r, row) in sp.rows.iter().enumerate() {
        let bs = &ch.edges[row.e0 as usize..row.e1 as usize];
        if bs.len() < 2 {
            continue;
        }
        out.pol();
        let mut first = true;
        for q in 0..nrows {
            if q != r {
                out.num(row0 + q as u64);
                if !first {
                    out.op("+");
                }
                first = false;
            }
        }
        for s in 0..nsets {
            if set_id[s] == 0 {
                out.lit(-z(sp.sets[sp.set_at[s] as usize]));
            } else {
                out.num(set_id[s]);
            }
            out.op("+");
        }
        out.num(budget);
        out.op("+");
        for i in 0..ni {
            if !in_row[i] {
                out.lit(input(i as u32));
                out.op("+");
            }
        }
        out.end()?;
        for i in 1..bs.len() {
            for j in 0..i {
                let pair = [-input(bs[j]), -input(bs[i])];
                let id = out.rup(&pair)?;
                out.keep(&pair, id);
            }
        }
    }
    if goal == Goal::Patterns {
        // Every set has a true pattern: the rows and the budget added up are
        // "as many patterns are true as there are sets"; with at most one of
        // every other set, one of this set is left
        out.pol();
        for r in 0..nrows as u64 {
            out.num(row0 + r);
            if r > 0 {
                out.op("+");
            }
        }
        out.num(budget);
        out.op("+");
        for i in 0..ni {
            if !in_row[i] {
                out.lit(input(i as u32));
                out.op("+");
            }
        }
        let all = out.end()?;
        for s in 0..nsets {
            // (one set alone: the line above is its clause already)
            if nsets > 1 {
                out.pol();
                out.num(all);
                for o in 0..nsets {
                    if o == s {
                        continue;
                    }
                    if set_id[o] == 0 {
                        out.lit(-z(sp.sets[sp.set_at[o] as usize]));
                    } else {
                        out.num(set_id[o]);
                    }
                    out.op("+");
                }
                out.end()?;
            }
            clause.clear();
            clause.extend(sp.sets[sp.set_at[s] as usize..sp.set_at[s + 1] as usize].iter().map(|&a| z(a)));
            let id = out.rup(clause)?;
            out.keep(clause, id);
        }
    }
    Ok(out.id)
}

/// The proof: counted and paid in one piece, its buffers made, then written
/// when the stage has a proof file, and what it proves handed over: the empty
/// clause, or for a budget equal to the bound the clauses for the search.
/// Returns the lines written and the clauses handed over.
fn prove(clock: &mut Clock, derived: &mut Derived, vars: i32, fd: &Found, sp: &Split, goal: Goal, sc: &mut Scratch) -> Result<(u64, usize), End> {
    let cone = &fd.cone;
    let (ni, nn, nrows, nsets) = (cone.inputs.len(), cone.nodes.len(), sp.rows.len(), sp.set_at.len() - 1);
    // the fresh variables: two for a row, and for a node of two or more
    // inputs one for every count up to the root's
    let mut fresh = 2 * nrows as i64;
    for node in cone.nodes.iter() {
        if node.size() > 1 {
            fresh += node.size().min(fd.m) as i64;
        }
    }
    // (above every variable of the formula and every one an earlier pass's proof took)
    let first_var = derived.last_var.max(vars) as i64 + 1;
    if first_var + fresh >= i32::MAX as i64 {
        return Err(clock.end(Why::Size));
    }
    let most_outs = cone.nodes.iter().map(|n| (n.outs.1 - n.outs.0) as usize).max().unwrap_or(0);
    let mut bufs = Bufs {
        terms: table(clock, ni.max(2 * nrows) + 8)?,
        clause: table(clock, ni.max(2 * nrows) + 8)?,
        node_var: table_of(clock, nn, 0i32)?,
        node_id: table_of(clock, nn, 0u64)?,
        set_id: table(clock, nsets)?,
        counts: table(clock, most_outs)?,
        in_row: table_of(clock, ni, false)?,
        prefix: Vec::new(),
    };
    if bufs.prefix.try_reserve_exact(LEAF_NODE + 1).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    for row in sp.rows.iter() {
        for e in row.e0..row.e1 {
            bufs.in_row[fd.chains.edges[e as usize] as usize] = true;
        }
    }
    // counted first: every line and every term. The counting pays for
    // itself as it goes; the writing is paid in one piece before the first
    // line, so that a limit cannot leave half a proof
    let from = derived.proof.as_ref().map_or(0, |w| w.constraints);
    let mut count = Out { w: None, clock: Some(&mut *clock), paid: false, since: 0, keep: None, kept: (0, 0), id: from, lines: 0, terms: 0, scans: 0, longest: 0, toks: 0, line: String::new() };
    let counted = emit(&mut count, fd, sp, goal, first_var as i32, sc, &mut bufs);
    let (count, kept_n) = ((count.lines, count.terms, count.longest, count.scans), count.kept);
    if counted.is_err() {
        // the limit, or the stop flag: the clock knows; anything else never should be
        return Err(if clock.over.is_some() { End } else { clock.end(Why::Check) });
    }
    if goal != Goal::Refute && kept_n.0 == 0 {
        // nothing follows for the search: no line is written, no variable taken
        return Ok((0, 0));
    }
    // the second run: its terms at what a written term costs, and the work
    // it does over again
    clock.pay(WRITE * count.1 + count.3)?;
    // the clauses for the search: their list here, the work of copying them
    // into the stage's list, and the room for everything that holds them
    // from then on, asked in one piece before the first line is written
    let mut kept = Kept { lits: table(clock, (kept_n.0 + kept_n.1) as usize)?, ids: table(clock, kept_n.0 as usize)? };
    if kept_n.0 > 0 {
        clock.pay(kept_n.0 + kept_n.1)?;
        if crate::room::ask(HAND_CLAUSE.saturating_mul(kept_n.0).saturating_add(HAND_LITERAL.saturating_mul(kept_n.1))).is_err() {
            return Err(clock.end(Why::NoRoom));
        }
    }
    // (a token is a line number, a literal or an operator: 21 characters at the most)
    let longest = 24 * (count.2 + 2);
    let mut line = String::new();
    if crate::room::ask(longest as u64).is_err() || line.try_reserve_exact(longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    // a refutation: the room for the empty clause and its kept line, before
    // the first line (bead 8e2)
    if goal == Goal::Refute && !derived.room_for(1) {
        return Err(clock.end(Why::NoRoom));
    }
    // the second run: it writes when there is a proof file, and it lists the
    // clauses for the search (the one payment above covers it either way)
    let (mut lines, mut last) = (0u64, 0u64);
    if derived.proof.is_some() || goal != Goal::Refute {
        if derived.proof.as_ref().is_some_and(|w| w.failed) {
            return Err(clock.end(Why::Proof));
        }
        let mut out = Out { w: derived.proof.as_mut(), clock: Some(&mut *clock), paid: true, since: 0, keep: Some(&mut kept), kept: (0, 0), id: from, lines: 0, terms: 0, scans: 0, longest: 0, toks: 0, line };
        let done = emit(&mut out, fd, sp, goal, first_var as i32, sc, &mut bufs);
        // (what was paid for is what was done: the lines, their terms, the
        // cases; and the clauses listed are the clauses counted)
        let (written, again) = ((out.lines, out.terms, out.longest, out.scans), out.kept);
        drop(out);
        if clock.over.is_some() {
            // The stop flag went up in the second run. Nothing is claimed and
            // nothing handed over. The lines in the file hold as far as they
            // go, and the variables they define are taken: no later line may
            // define them again.
            if derived.proof.is_some() {
                derived.last_var = (first_var + fresh - 1) as i32;
            }
            return Err(End);
        }
        let same = written == count && again == kept_n;
        match derived.proof.as_mut() {
            Some(w) => {
                // a line that only sits in the writer's buffer is not written yet
                match done.and_then(|id| w.flush().map(|_| id)) {
                    Ok(id) => {
                        lines = written.0;
                        last = id;
                    }
                    Err(_) => {
                        w.failed = true;
                        return Err(clock.end(Why::Proof));
                    }
                }
                if !same {
                    w.failed = true;
                    return Err(clock.end(Why::Check));
                }
            }
            None => {
                if done.is_err() || !same {
                    return Err(clock.end(Why::Check));
                }
            }
        }
    }
    let taken = (first_var + fresh - 1) as i32;
    if goal == Goal::Refute {
        derived.last_var = taken;
        derived.add(&[], last);
        return Ok((lines, 0));
    }
    // The clauses for the search go over all together or not at all: without
    // the memory for every one of them, or with the stop flag up, the stage's
    // list stays as it was. The lines that prove them are in the file by
    // then, and the variables those lines define are taken either way.
    if derived.proof.is_some() {
        derived.last_var = taken;
    }
    if !derived.add_all(&kept.lits, &kept.ids, &mut || clock.poll().is_ok()) {
        return Err(if clock.over.is_some() { End } else { clock.end(Why::NoRoom) });
    }
    derived.last_var = taken;
    Ok((lines, kept.ids.len()))
}

// ---------------------------------------------------------------------------
// the pass
// ---------------------------------------------------------------------------

/// The pass on the formula `f`, up to the tick count `budget`. `short` says
/// whether the stop flag went up for lack of memory. Returns what it found;
/// when that is `refuted`, the empty clause is in `derived` and every line
/// of its proof is in the stage's stream.
pub fn work(f: &Formula, derived: &mut Derived, tight: Option<Goal>, budget: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> Res {
    let mut clock = Clock::new(ticks, stop, short, budget);
    go(f, derived, tight, &mut clock)
}

/// `work`, on a clock that is already made.
fn go(f: &Formula, derived: &mut Derived, tight: Option<Goal>, clock: &mut Clock) -> Res {
    let mut res = Res { status: "none", ..Res::default() };
    let started = std::time::Instant::now(); // for the debug report alone
    let outcome = steps(f, derived, tight, clock, &mut res);
    clock.publish();
    if outcome.is_err() {
        res.status = match clock.over {
            Some(Why::Limit) | Some(Why::Size) | None => "limit",
            Some(Why::Stopped) => "stopped",
            Some(Why::NoRoom) => "no-room",
            Some(Why::Check) => "check-failed",
            Some(Why::Proof) => "proof-failed",
        };
        res.place = if clock.over == Some(Why::Size) { "size" } else { clock.at };
    }
    // exactly what the pass added to the solver's work clock
    res.work = clock.ticks_done();
    res.done = clock.work;
    if std::env::var_os("SAT_STRUCT_DEBUG").is_some() {
        let mut text = String::new();
        for (i, &(name, at)) in clock.began.iter().enumerate() {
            let end = clock.began.get(i + 1).map_or(clock.work, |next| next.1);
            text.push_str(&format!(" {}={}", name, end - at));
        }
        eprintln!("structrelax: units by step:{} (of all {} units); ms {}", text, clock.work, started.elapsed().as_millis());
    }
    res
}

fn steps(f: &Formula, derived: &mut Derived, tight: Option<Goal>, clock: &mut Clock, res: &mut Res) -> Result<(), End> {
    let nv = f.vars.max(0) as usize;
    let nl = 2 * nv + 2;
    let clauses = f.len();
    // a literal, a clause and a place in the formula have to fit in 31 bits
    if nv > (1 << 30) - 2 || clauses >= (1 << 31) - 1 || f.lits.len() >= (1 << 31) - 1 {
        return Err(clock.end(Why::Size));
    }
    // 0: a unit clause, and clauses of three literals
    clock.step("scan");
    clock.pay(clauses as u64 / 4 + 1)?;
    let (mut n_units, mut n_ternary, mut empty) = (0usize, 0usize, false);
    for i in 0..clauses {
        if f.taut[i] {
            continue; // a clause with x and not x says nothing
        }
        match f.start[i + 1] - f.start[i] {
            0 => empty = true,
            1 => n_units += 1,
            3 => n_ternary += 1,
            _ => {}
        }
    }
    res.units = Some(n_units);
    res.ternary = Some(n_ternary);
    if empty {
        res.place = "empty-clause";
        return Ok(());
    }
    if n_units == 0 {
        res.place = "units";
        return Ok(());
    }
    if n_ternary < 2 * MIN_ROWS {
        res.place = "ternary";
        return Ok(());
    }
    // 1: candidates for relaxation literals
    clock.step("candidates");
    let mut marks: Table<u32> = table_of(clock, nl, 0u32)?;
    let mut units: Table<Lit> = table(clock, n_units)?;
    clock.pay(clauses as u64 / 4 + 4 * n_ternary as u64 + n_units as u64 + 1)?;
    for i in 0..clauses {
        if f.taut[i] {
            continue;
        }
        let c = f.clause(i);
        match c.len() {
            1 => units.push(code(c[0])),
            3 => {
                for t in 0..3 {
                    sketch(&mut marks[code(c[t]) as usize], c[(t + 1) % 3], c[(t + 2) % 3]);
                }
            }
            _ => {}
        }
    }
    clock.pay(nl as u64 / 4 + 1)?;
    let mut candidates = 0usize;
    for v in 1..=nv {
        // (one of the two literals and not the other: see `Reader::relaxed`)
        if (marks[2 * v] == 2) != (marks[2 * v + 1] == 2) {
            candidates += 1;
        }
    }
    res.candidates = Some(candidates);
    if candidates < MIN_ROWS {
        res.place = "candidates";
        return Ok(());
    }
    // 2 to 5: the budgets and their rows
    let mut found: Vec<Found> = Vec::new();
    {
        clock.step("index");
        let (start, occ) = index(f, nl, clock)?;
        let mut rd = Reader {
            f,
            start,
            occ,
            sketch: marks,
            relax: table_of(clock, nl, 0u32)?,
            pairs: Table::new(),
            mark: table_of(clock, nl, 0u32)?,
            touched: Table::new(),
            stack: Table::new(),
            pieces: Table::new(),
        };
        let (mut walked, mut budgets) = (0usize, 0usize);
        res.place = "budget";
        for u in 0..units.len() {
            clock.step("cone");
            walked += 1;
            res.walked = Some(walked);
            let mut cone = Cone::new();
            let mut miss = rd.walk(units[u] ^ 1, &mut cone, clock)?;
            let failed = miss.is_some();
            if miss.is_none() && cone.inputs.len() < 2 {
                miss = Some("inputs");
            }
            if miss.is_none() {
                miss = rd.resolve(&mut cone, clock)?;
            }
            rd.reset(failed, clock)?;
            if miss.is_none() {
                miss = shape(&mut cone, clock)?;
            }
            if let Some(why) = miss {
                res.miss = why;
                continue;
            }
            let mut sc = Scratch::new(&cone, clock)?;
            let floor = cone.floor(&mut sc, clock)?;
            if floor == 0 {
                res.miss = "unforced";
                continue;
            }
            budgets += 1;
            res.budgets = Some(budgets);
            clock.step("chains");
            let ch = chains(&cone, clock)?;
            let mut fd = Found { cone, chains: ch, floor, m: 0, rows: [0; 4], probe: [false; 4] };
            for (t, &p) in SPLITS.iter().enumerate() {
                fd.rows[t] = fd.chains.rows(p);
            }
            let most = fd.rows.iter().copied().max().unwrap_or(0);
            if most < MIN_ROWS {
                res.offer(0, "rows", &fd, None);
                continue;
            }
            if floor as usize > most {
                // a split of R rows gives a bound below R: no split reaches the budget
                res.offer(1, "budget", &fd, None);
                continue;
            }
            clock.step("counts");
            fd.cone.counts(&mut sc, most as u32, clock)?;
            fd.m = fd.cone.thr[fd.cone.heads.len() - 1];
            if fd.m == 0 {
                res.offer(1, "budget", &fd, None);
                continue;
            }
            let k = fd.m as usize - 1;
            for t in 0..SPLITS.len() {
                fd.probe[t] = fd.rows[t] >= MIN_ROWS && fd.rows[t] > k && fd.rows[t] <= MAX_ROWS;
            }
            if !fd.probe.iter().any(|&p| p) {
                res.offer(1, if fd.rows.iter().any(|&r| r > k) { "rows-cap" } else { "budget" }, &fd, None);
                continue;
            }
            drop(sc);
            grow(clock, &mut found, 1)?;
            found.push(fd);
        }
        if res.budgets.is_none() {
            return Ok(());
        }
    }
    if found.is_empty() {
        return Ok(());
    }
    // 6 and 7: the exclusions, with every clause of the formula loaded
    let mut chk = match Checker::new(f, clock)? {
        Some(chk) => chk,
        None => {
            // the unit clauses alone run into a conflict: the search says so at once
            *res = Res { status: "none", place: "root-conflict", units: res.units, ternary: res.ternary, candidates: res.candidates, walked: res.walked, budgets: res.budgets, ..Res::default() };
            return Ok(());
        }
    };
    let (mut probes, mut cases) = (0u64, 0u64);
    // the first budget that equals its bound, if none is below its own
    let mut even: Option<(usize, Split)> = None;
    for (at, fd) in found.iter().enumerate() {
        let k = fd.m as usize - 1;
        let mut best: Option<(Split, usize)> = None;
        // (the first split whose cover has more sets than rows, for the report)
        let mut unbounded: Option<Split> = None;
        for (t, &p) in SPLITS.iter().enumerate() {
            if !fd.probe[t] {
                continue;
            }
            let sp = split(&mut chk, fd, p, fd.rows[t], &mut probes)?;
            res.probes = Some(probes);
            match sp.bound {
                Some(bound) => {
                    if best.as_ref().is_none_or(|b| bound > b.1) {
                        best = Some((sp, bound));
                    }
                }
                None => {
                    if unbounded.is_none() {
                        unbounded = Some(sp);
                    }
                }
            }
        }
        let Some((sp, bound)) = best else {
            // No split has a bound: there is nothing to compare the budget
            // with, and neither goal is tried.
            if let Some(sp) = unbounded.as_ref() {
                res.offer(1, "sets", fd, Some(sp));
            }
            continue;
        };
        if bound <= k {
            res.offer(if bound == k { 2 } else { 1 }, "bound", fd, Some(&sp));
            if bound == k && even.is_none() {
                even = Some((at, sp));
            }
            continue;
        }
        res.rank = 0;
        res.inputs = None;
        res.offer(3, "", fd, Some(&sp));
        // the pass's own check of what it is about to claim
        chk.clock().step("check");
        let mut sc = Scratch::new(&fd.cone, chk.clock())?;
        let wrong = recheck(&mut chk, fd, &sp, Goal::Refute, &mut sc, &mut cases)?;
        res.cases = Some(cases);
        if let Some(at) = wrong {
            chk.clock().step = at;
            return Err(chk.clock().end(Why::Check));
        }
        chk.clock().step("proof");
        let (lines, _) = prove(chk.clock(), derived, f.vars, fd, &sp, Goal::Refute, &mut sc)?;
        res.status = "refuted";
        res.proof_lines = Some(lines);
        derived.notes.push(format!(
            "relaxed rows: a budget of {} over {} relaxation literals, {} rows in {} sets of patterns that exclude each other: at least {} are true, refuted",
            k,
            fd.cone.inputs.len(),
            sp.rows.len(),
            sp.set_at.len() - 1,
            bound
        ));
        return Ok(());
    }
    // A budget equal to its bound: every sum of the argument holds with
    // nothing to spare, and that is clauses for the search. The same check
    // first, the same proof up to its last line.
    if let (Some((at, sp)), Some(goal)) = (even, tight) {
        let fd = &found[at];
        // (over the formula's own variables there is something to say only
        // of a relaxation literal outside the rows and of a row with two)
        let in_rows: usize = sp.rows.iter().map(|row| (row.e1 - row.e0) as usize).sum();
        let some = goal == Goal::Patterns || in_rows < fd.cone.inputs.len() || sp.rows.iter().any(|row| row.e1 - row.e0 >= 2);
        let (mut lines, mut n) = (0u64, 0usize);
        if some {
            chk.clock().step("check");
            let mut sc = Scratch::new(&fd.cone, chk.clock())?;
            let wrong = recheck(&mut chk, fd, &sp, goal, &mut sc, &mut cases)?;
            res.cases = Some(cases);
            if let Some(at) = wrong {
                chk.clock().step = at;
                return Err(chk.clock().end(Why::Check));
            }
            chk.clock().step("proof");
            (lines, n) = prove(chk.clock(), derived, f.vars, fd, &sp, goal, &mut sc)?;
        }
        res.place = "derived";
        res.proof_lines = Some(lines);
        res.derived = Some(n);
        derived.notes.push(format!(
            "relaxed rows: a budget of {} over {} relaxation literals, {} rows in {} sets of patterns that exclude each other: at least {} are true, {} clauses for the search",
            fd.m - 1,
            fd.cone.inputs.len(),
            sp.rows.len(),
            sp.set_at.len() - 1,
            sp.bound.unwrap_or(0),
            n
        ));
    }
    Ok(())
}

/// The pass as the stage calls it: `work`, and its line.
pub fn run(f: &Formula, derived: &mut Derived, tight: i32, budget: u64, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) {
    let tight = match tight {
        0 => None,
        1 => Some(Goal::Units),
        _ => Some(Goal::Patterns),
    };
    let res = work(f, derived, tight, budget, ticks, stop, short);
    if res.status != "refuted" && res.derived.is_none() && res.budgets.is_some() {
        derived.notes.push(format!("relaxed rows: nothing derived ({}), work {}K", res.status, res.work / 1000));
    }
    println!("{}", res.line());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structpair::{STEP, UNITS_PER_TICK};
    use crate::structure::build_formula;

    fn formula(clauses: &[Vec<i32>]) -> Formula {
        let max_var = clauses.iter().flatten().map(|l| l.abs()).max().unwrap_or(0);
        let mut lits: Vec<i32> = Vec::new();
        for c in clauses {
            lits.extend_from_slice(c);
            lits.push(0);
        }
        build_formula(&lits, max_var)
    }

    /// As the stage hands it over: nothing derived, and the formula's
    /// highest variable as the last one in use.
    fn nothing_derived(proof: Option<Writer>, f: &Formula) -> Derived {
        Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: f.vars }
    }

    // -- the toys of tools/relax_toy_proof.py, built here ------------------

    /// A formula being written.
    #[derive(Default, Clone)]
    struct Enc {
        nv: i32,
        c: Vec<Vec<i32>>,
    }

    impl Enc {
        fn var(&mut self) -> i32 {
            self.nv += 1;
            self.nv
        }
        fn vars(&mut self, n: usize) -> Vec<i32> {
            (0..n).map(|_| self.var()).collect()
        }
        fn add(&mut self, c: &[i32]) {
            self.c.push(c.to_vec());
        }
    }

    /// How "at most k of these" is written: each kind ends in one unit clause.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Net {
        /// outputs "at least j" of the two halves merged directly
        Totalizer,
        /// "at least j of the first i", one input at a time
        Counter,
        /// sorters of three inputs written subset by subset, merged by
        /// odd-even merges of comparators: the kind the break files hold
        Sort3,
        /// sorters of up to so many inputs written subset by subset, merged
        /// as the totalizer merges
        Wide(usize),
    }

    const NETS: [Net; 3] = [Net::Totalizer, Net::Counter, Net::Sort3];

    /// A sorter written subset by subset: `outs` outputs "at least r".
    fn direct(enc: &mut Enc, ls: &[i32], outs: usize) -> Vec<i32> {
        let out = enc.vars(outs);
        for mask in 1u32..(1 << ls.len()) {
            let r = mask.count_ones() as usize;
            if r <= outs {
                let mut cl: Vec<i32> = (0..ls.len()).filter(|&i| mask >> i & 1 == 1).map(|i| -ls[i]).collect();
                cl.push(out[r - 1]);
                enc.add(&cl);
            }
        }
        out
    }

    fn merge_direct(enc: &mut Enc, a: &[i32], b: &[i32], n: usize) -> Vec<i32> {
        let out = enc.vars(n);
        for i in 0..=a.len() {
            for j in 0..=b.len() {
                if (1..=n).contains(&(i + j)) {
                    let mut cl = vec![out[i + j - 1]];
                    if i > 0 {
                        cl.push(-a[i - 1]);
                    }
                    if j > 0 {
                        cl.push(-b[j - 1]);
                    }
                    enc.add(&cl);
                }
            }
        }
        out
    }

    fn totalizer(enc: &mut Enc, ls: &[i32], k: usize) -> Vec<i32> {
        if ls.len() == 1 {
            return ls.to_vec();
        }
        let (l, r) = ls.split_at(ls.len() / 2);
        let (a, b) = (totalizer(enc, l, k), totalizer(enc, r, k));
        merge_direct(enc, &a, &b, ls.len().min(k + 1))
    }

    fn wide(enc: &mut Enc, ls: &[i32], k: usize, leaf: usize) -> Vec<i32> {
        if ls.len() == 1 {
            return ls.to_vec();
        }
        if ls.len() <= leaf {
            return direct(enc, ls, ls.len().min(k + 1));
        }
        let (l, r) = ls.split_at(ls.len() / 2);
        let (a, b) = (wide(enc, l, k, leaf), wide(enc, r, k, leaf));
        merge_direct(enc, &a, &b, ls.len().min(k + 1))
    }

    fn counter(enc: &mut Enc, xs: &[i32], k: usize) -> Vec<i32> {
        let mut prev: Vec<i32> = Vec::new();
        for (i, &x) in xs.iter().enumerate() {
            let cur = enc.vars((i + 1).min(k + 1));
            for j in 0..cur.len() {
                if j < prev.len() {
                    enc.add(&[-prev[j], cur[j]]);
                }
                if j == 0 {
                    enc.add(&[-x, cur[0]]);
                } else if j - 1 < prev.len() {
                    enc.add(&[-x, -prev[j - 1], cur[j]]);
                }
            }
            prev = cur;
        }
        prev
    }

    fn comparator(enc: &mut Enc, a: i32, b: i32) -> (i32, i32) {
        let (hi, lo) = (enc.var(), enc.var());
        enc.add(&[-a, hi]);
        enc.add(&[-b, hi]);
        enc.add(&[-a, -b, lo]);
        (hi, lo)
    }

    fn merge_sorted(enc: &mut Enc, a: &[i32], b: &[i32]) -> Vec<i32> {
        if a.is_empty() {
            return b.to_vec();
        }
        if b.is_empty() {
            return a.to_vec();
        }
        if a.len() == 1 && b.len() == 1 {
            let (hi, lo) = comparator(enc, a[0], b[0]);
            return vec![hi, lo];
        }
        let even = |v: &[i32]| v.iter().step_by(2).copied().collect::<Vec<i32>>();
        let odd = |v: &[i32]| v.iter().skip(1).step_by(2).copied().collect::<Vec<i32>>();
        let d = merge_sorted(enc, &even(a), &even(b));
        let e = merge_sorted(enc, &odd(a), &odd(b));
        let mut out = vec![d[0]];
        let mut i = 0;
        while i + 1 < d.len() || i < e.len() {
            if i + 1 < d.len() && i < e.len() {
                let (hi, lo) = comparator(enc, d[i + 1], e[i]);
                out.push(hi);
                out.push(lo);
            } else if i + 1 < d.len() {
                out.push(d[i + 1]);
            } else {
                out.push(e[i]);
            }
            i += 1;
        }
        out
    }

    fn sort3(enc: &mut Enc, ls: &[i32], k: usize) -> Vec<i32> {
        if ls.len() <= 3 {
            return if ls.len() > 1 { direct(enc, ls, ls.len()) } else { ls.to_vec() };
        }
        let (l, r) = ls.split_at(ls.len() / 2);
        let (a, b) = (sort3(enc, l, k), sort3(enc, r, k));
        let mut out = merge_sorted(enc, &a, &b);
        out.truncate(k + 1);
        out
    }

    /// "At most k of `xs`": the network, and the unit clause on its output
    /// "at least k + 1".
    fn budget(enc: &mut Enc, xs: &[i32], k: usize, net: Net) {
        let out = match net {
            Net::Totalizer => totalizer(enc, xs, k),
            Net::Counter => counter(enc, xs, k),
            Net::Sort3 => sort3(enc, xs, k),
            Net::Wide(leaf) => wide(enc, xs, k, leaf),
        };
        assert!(out.len() > k, "a budget of {} over {} inputs has no unit clause", k, xs.len());
        enc.add(&[-out[k]]);
    }

    /// The toy of the module's heading: n rows of two variables x, y that
    /// differ unless b; at most one x is true and at most one y; at most k
    /// of the b. It has a model exactly when k is n - 2 or more.
    fn toy_rows(n: usize, k: usize, net: Net) -> Enc {
        let mut enc = Enc::default();
        let (x, y, b) = (enc.vars(n), enc.vars(n), enc.vars(n));
        for i in 0..n {
            enc.add(&[b[i], x[i], y[i]]);
            enc.add(&[b[i], -x[i], -y[i]]);
        }
        for i in 0..n {
            for j in 0..i {
                enc.add(&[-x[i], -x[j]]);
                enc.add(&[-y[i], -y[j]]);
            }
        }
        budget(&mut enc, &b, k, net);
        enc
    }

    /// A double round robin of n teams in 2 (n - 1) rounds, written the way
    /// the break files are: g(i,j,r) "i plays j at home in round r", h(t,r)
    /// "t is at home in round r", b(t,r) "t plays at the same kind of venue
    /// in rounds r and r + 1", at most k of the b; every two teams meet once
    /// in each half. `triple` adds a second constraint over the b.
    fn toy_break(n: usize, k: usize, net: Net, triple: bool) -> Enc {
        let mut enc = Enc::default();
        let half = n - 1;
        let rounds = 2 * half;
        let mut g = vec![vec![vec![0i32; rounds]; n]; n];
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    for r in 0..rounds {
                        g[i][j][r] = enc.var();
                    }
                }
            }
        }
        let h: Vec<Vec<i32>> = (0..n).map(|_| enc.vars(rounds)).collect();
        let b: Vec<Vec<i32>> = (0..n).map(|_| enc.vars(rounds - 1)).collect();
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    for r in 0..rounds {
                        enc.add(&[-g[i][j][r], h[i][r]]);
                        enc.add(&[-g[i][j][r], -h[j][r]]);
                    }
                }
            }
        }
        for t in 0..n {
            for r in 0..rounds {
                let mut games: Vec<i32> = (0..n).filter(|&j| j != t).map(|j| g[t][j][r]).collect();
                games.extend((0..n).filter(|&j| j != t).map(|j| g[j][t][r]));
                enc.add(&games);
                for a in 0..games.len() {
                    for c in 0..a {
                        enc.add(&[-games[a], -games[c]]);
                    }
                }
            }
        }
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    enc.add(&g[i][j]);
                }
                if i < j {
                    for hh in 0..2 {
                        let mut meet: Vec<i32> = Vec::new();
                        for r in hh * half..(hh + 1) * half {
                            meet.push(g[i][j][r]);
                            meet.push(g[j][i][r]);
                        }
                        enc.add(&meet);
                    }
                }
            }
        }
        for t in 0..n {
            for r in 0..rounds - 1 {
                enc.add(&[b[t][r], h[t][r], h[t][r + 1]]);
                enc.add(&[b[t][r], -h[t][r], -h[t][r + 1]]);
            }
        }
        if triple {
            // no three rounds in a row that each have a b true somewhere
            let any = enc.vars(rounds - 1);
            for r in 0..rounds - 1 {
                let mut some = vec![-any[r]];
                for t in 0..n {
                    enc.add(&[any[r], -b[t][r]]);
                    some.push(b[t][r]);
                }
                enc.add(&some);
            }
            for r in 0..rounds - 3 {
                enc.add(&[-any[r], -any[r + 1], -any[r + 2]]);
            }
        }
        let all: Vec<i32> = b.iter().flatten().copied().collect();
        budget(&mut enc, &all, k, net);
        enc
    }

    /// Numbers below `below`, the same ones for the same seed.
    fn dice(seed: u64) -> impl FnMut(u64) -> u64 {
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5eed_1234_abcd_0001;
        move |below: u64| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) % below
        }
    }

    /// The same formula with its variables renamed, some of them negated,
    /// and its clauses and their literals in another order.
    fn renamed(enc: &Enc, seed: u64) -> Enc {
        let mut next = dice(seed);
        let nv = enc.nv as usize;
        let mut perm: Vec<i32> = (1..=nv as i32).collect();
        for i in (1..nv).rev() {
            perm.swap(i, next(i as u64 + 1) as usize);
        }
        let sign: Vec<i32> = (0..=nv).map(|_| if next(2) == 0 { 1 } else { -1 }).collect();
        let mut c: Vec<Vec<i32>> = Vec::new();
        for clause in enc.c.iter() {
            let mut d: Vec<i32> = clause.iter().map(|&l| sign[l.unsigned_abs() as usize] * perm[l.unsigned_abs() as usize - 1] * l.signum()).collect();
            for i in (1..d.len()).rev() {
                d.swap(i, next(i as u64 + 1) as usize);
            }
            c.push(d);
        }
        for i in (1..c.len()).rev() {
            c.swap(i, next(i as u64 + 1) as usize);
        }
        Enc { nv: enc.nv, c }
    }

    /// Whether the clauses have a model: a plain search with unit
    /// propagation, for formulas of a few dozen variables.
    fn has_model(nv: usize, clauses: &[Vec<i32>]) -> bool {
        fn go(val: &mut [i8], clauses: &[Vec<i32>]) -> bool {
            let mut set: Vec<usize> = Vec::new();
            let undo = |val: &mut [i8], set: &[usize]| set.iter().for_each(|&v| val[v] = 0);
            loop {
                let mut changed = false;
                for c in clauses {
                    let (mut open, mut last, mut sat) = (0, 0i32, false);
                    for &l in c {
                        match val[l.unsigned_abs() as usize] {
                            0 => {
                                open += 1;
                                last = l;
                            }
                            v if (v > 0) == (l > 0) => {
                                sat = true;
                                break;
                            }
                            _ => {}
                        }
                    }
                    if sat {
                        continue;
                    }
                    if open == 0 {
                        undo(val, &set);
                        return false;
                    }
                    if open == 1 {
                        val[last.unsigned_abs() as usize] = last.signum() as i8;
                        set.push(last.unsigned_abs() as usize);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let Some(v) = (1..val.len()).find(|&v| val[v] == 0) else { return true };
            for value in [-1i8, 1] {
                val[v] = value;
                if go(val, clauses) {
                    return true;
                }
            }
            val[v] = 0;
            undo(val, &set);
            false
        }
        go(&mut vec![0i8; nv + 1], clauses)
    }

    // -- running the pass ---------------------------------------------------

    /// The pass on `clauses` with `room` units of work at the most.
    fn pass_units(clauses: &[Vec<i32>], room: u64, proof: Option<Writer>) -> (Res, Derived) {
        pass_goal(clauses, None, room, proof)
    }

    /// The pass with a limit in the clock's units, and what it hands over at
    /// a budget equal to the bound.
    fn pass_goal(clauses: &[Vec<i32>], tight: Option<Goal>, room: u64, proof: Option<Writer>) -> (Res, Derived) {
        let f = formula(clauses);
        let mut derived = nothing_derived(proof, &f);
        let stop = AtomicBool::new(false);
        let mut ticks = 1000u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.room = room;
        clock.next = STEP.min(room.saturating_add(1));
        let res = go(&f, &mut derived, tight, &mut clock);
        assert_eq!(ticks, 1000 + res.work, "the solver's clock shows the pass's work and nothing else");
        assert_eq!(res.work, res.done / UNITS_PER_TICK);
        assert!(res.done <= room, "{} units of work past a limit of {}", res.done, room);
        if res.status == "refuted" {
            assert!(derived.refuted, "refuted, and no empty clause");
            assert_eq!(derived.clauses, vec![Vec::<i32>::new()], "the empty clause and nothing else");
        } else if let Some(n) = res.derived {
            assert_eq!((res.status, res.place), ("tight", "derived"));
            assert!(tight.is_some(), "clauses for the search, and none were asked for");
            assert!(!derived.refuted && derived.clauses.len() == n && derived.clauses.iter().all(|c| !c.is_empty()), "{} clauses said, {} handed over", n, derived.clauses.len());
        } else {
            assert!(!derived.refuted && derived.clauses.is_empty(), "status {} and something derived", res.status);
            assert_eq!(derived.last_var, f.vars, "nothing derived, and a variable taken");
        }
        (res, derived)
    }

    /// What the clauses for the search have to be, by a plain search: over
    /// the formula's variables alone each one holds in every model of the
    /// formula; a variable above them is defined (z <-> l1 and .. and lk, by
    /// the clauses that hold it positively and the two-literal ones that
    /// hold it negatively with a literal of the formula), and with those
    /// definitions every other clause holds in every model. Returns how many
    /// variables are defined.
    fn sound_for_the_search(nv: usize, clauses: &[Vec<i32>], derived: &[Vec<i32>]) -> usize {
        let fresh = |l: i32| l.unsigned_abs() as usize > nv;
        let top = derived.iter().flatten().map(|l| l.unsigned_abs() as usize).max().unwrap_or(nv).max(nv);
        let mut defs: Vec<Vec<i32>> = Vec::new();
        let mut is_def = vec![false; derived.len()];
        let mut defined = 0usize;
        for z in nv + 1..=top {
            let z = z as i32;
            // the one clause with z and literals of the formula (a unit
            // clause on z is no definition: it is a clause to check), and
            // the two-literal clauses (-z l)
            let long: Vec<usize> = (0..derived.len()).filter(|&i| derived[i].len() > 1 && derived[i].contains(&z) && derived[i].iter().all(|&l| l == z || !fresh(l))).collect();
            let short: Vec<usize> = (0..derived.len()).filter(|&i| derived[i].len() == 2 && derived[i].contains(&-z) && derived[i].iter().any(|&l| !fresh(l))).collect();
            if long.is_empty() && short.is_empty() {
                continue; // a variable of the proof alone
            }
            assert_eq!(long.len(), 1, "variable {}: one clause defines it", z);
            let mut body: Vec<i32> = derived[long[0]].iter().filter(|&&l| l != z).map(|&l| -l).collect();
            let mut each: Vec<i32> = short.iter().map(|&i| *derived[i].iter().find(|&&l| l != -z).unwrap()).collect();
            body.sort_unstable();
            each.sort_unstable();
            assert_eq!(body, each, "variable {}: the two directions of its definition speak of the same literals", z);
            for &i in long.iter().chain(short.iter()) {
                is_def[i] = true;
                defs.push(derived[i].clone());
            }
            defined += 1;
        }
        let mut with_defs: Vec<Vec<i32>> = clauses.to_vec();
        with_defs.extend(defs.iter().cloned());
        for (i, c) in derived.iter().enumerate() {
            if is_def[i] {
                continue;
            }
            let mut test = with_defs.clone();
            test.extend(c.iter().map(|&l| vec![-l]));
            assert!(!has_model(top, &test), "clause {:?} does not follow", c);
        }
        defined
    }

    fn pass(clauses: &[Vec<i32>]) -> Res {
        pass_units(clauses, u64::MAX, None).0
    }

    /// (status, budget, rows, sets, bound, split) of a result.
    fn found(res: &Res) -> (&'static str, Option<u32>, Option<usize>, Option<usize>, Option<usize>, Option<usize>) {
        (res.status, res.budget, res.rows, res.sets, res.bound, res.split)
    }

    fn want(status: &'static str, budget: u32, rows: usize, sets: usize, bound: usize, split: usize) -> (&'static str, Option<u32>, Option<usize>, Option<usize>, Option<usize>, Option<usize>) {
        (status, Some(budget), Some(rows), Some(sets), Some(bound), Some(split))
    }

    // -- what is read, and what is claimed ---------------------------------

    #[test]
    fn the_toy_of_the_heading() {
        // four rows, at most one "x" row and one "y" row: two rows at the
        // most go without their relaxation. With a budget of one, a third
        // row cannot be had: every two patterns exclude each other (one set)
        for net in NETS {
            let res = pass(&toy_rows(4, 1, net).c);
            assert_eq!(found(&res), want("refuted", 1, 4, 1, 3, 1), "{:?}: {}", net, res.line());
            assert_eq!((res.inputs, res.chains, res.budgets, res.units), (Some(4), Some(4), Some(1), Some(1)), "{:?}", net);
            assert_eq!(res.proof_lines, Some(0), "no proof file, no line");
            // a budget of two is what the rows need, of three more
            let res = pass(&toy_rows(4, 2, net).c);
            assert_eq!(found(&res), want("tight", 2, 4, 2, 2, 1), "{:?}: {}", net, res.line());
            assert_eq!((res.place, res.proof_lines), ("bound", None));
            let res = pass(&toy_rows(4, 3, net).c);
            assert_eq!(found(&res), want("loose", 3, 4, 2, 2, 1), "{:?}: {}", net, res.line());
        }
    }

    #[test]
    fn rows_of_every_size_and_budget_beside_a_plain_search() {
        // the toy has a model exactly when the budget is n - 2 or more; the
        // pass refutes every one that has none, says `tight` at n - 2 and
        // `loose` above
        for net in [Net::Totalizer, Net::Counter, Net::Sort3, Net::Wide(4), Net::Wide(6)] {
            for n in 3..=7usize {
                for k in 0..n {
                    let enc = toy_rows(n, k, net);
                    let res = pass(&enc.c);
                    let model = has_model(enc.nv as usize, &enc.c);
                    assert_eq!(model, k + 2 >= n, "the toy itself: {} rows, budget {}, {:?}", n, k, net);
                    let status = if k + 2 < n { "refuted" } else if k + 2 == n { "tight" } else { "loose" };
                    assert_eq!(res.status, status, "{} rows, budget {}, {:?}: {}", n, k, net, res.line());
                    assert_eq!((res.budget, res.rows), (Some(k as u32), Some(n)), "{} rows, budget {}, {:?}: {}", n, k, net, res.line());
                    assert!(res.status != "refuted" || !model);
                }
            }
        }
    }

    #[test]
    fn the_schedule_toys() {
        // four teams, two halves of three rounds: eight rows (a team's half)
        // in four sets, so four b are true at the least
        for net in NETS {
            let res = pass(&toy_break(4, 3, net, false).c);
            assert_eq!(found(&res), want("refuted", 3, 8, 4, 4, 2), "{:?}: {}", net, res.line());
            assert_eq!((res.inputs, res.chains), (Some(20), Some(4)));
            let res = pass(&toy_break(4, 4, net, false).c);
            assert_eq!(found(&res), want("tight", 4, 8, 4, 4, 2), "{:?}: {}", net, res.line());
        }
        let res = pass(&toy_break(4, 6, Net::Sort3, false).c);
        assert_eq!(found(&res), want("loose", 6, 8, 4, 4, 2), "{}", res.line());
        // six teams: twelve rows in four sets
        let res = pass(&toy_break(6, 7, Net::Sort3, false).c);
        assert_eq!(found(&res), want("refuted", 7, 12, 4, 8, 2), "{}", res.line());
        let res = pass(&toy_break(6, 8, Net::Totalizer, false).c);
        assert_eq!(found(&res), want("tight", 8, 12, 4, 8, 2), "{}", res.line());
    }

    #[test]
    fn a_second_constraint_over_the_relaxation_literals_is_not_the_budget() {
        // "no three rounds in a row with a b true": every b is then in a
        // third clause of three or more literals and in a two-literal clause.
        // The budget is still the network's, and the reading the same
        let plain = pass(&toy_break(4, 3, Net::Sort3, false).c);
        let res = pass(&toy_break(4, 3, Net::Sort3, true).c);
        assert_eq!(found(&res), found(&plain), "{}", res.line());
        assert_eq!((res.inputs, res.heads, res.nodes, res.walked), (plain.inputs, plain.heads, plain.nodes, Some(1)));
        let res = pass(&toy_break(4, 4, Net::Totalizer, true).c);
        assert_eq!(found(&res), want("tight", 4, 8, 4, 4, 2), "{}", res.line());
    }

    #[test]
    fn renamed_copies_read_the_same() {
        // variables renamed, a share of them negated, clauses and literals
        // in another order: nothing in the reading goes by a number or a place
        for (enc, what) in [
            (toy_rows(6, 3, Net::Sort3), "rows, sorters"),
            (toy_rows(6, 4, Net::Counter), "rows, counter, tight"),
            (toy_rows(8, 5, Net::Totalizer), "rows, totalizer"),
            (toy_rows(9, 3, Net::Wide(5)), "rows, wide sorters"),
            (toy_break(4, 3, Net::Sort3, false), "schedule"),
            (toy_break(4, 4, Net::Counter, true), "schedule, tight, second constraint"),
            (toy_break(6, 7, Net::Totalizer, true), "schedule of six"),
        ] {
            let plain = pass(&enc.c);
            assert!(matches!(plain.status, "refuted" | "tight"), "{}: {}", what, plain.line());
            for seed in 0..6 {
                let res = pass(&renamed(&enc, seed).c);
                assert_eq!(found(&res), found(&plain), "{}, copy {}: {}", what, seed, res.line());
                assert_eq!((res.inputs, res.heads, res.nodes, res.chains), (plain.inputs, plain.heads, plain.nodes, plain.chains), "{}, copy {}", what, seed);
            }
        }
    }

    #[test]
    fn sorters_of_up_to_six_inputs_written_subset_by_subset() {
        for leaf in 3..=6usize {
            // one sorter is the whole budget
            let res = pass(&toy_rows(leaf, leaf - 3, Net::Wide(leaf)).c);
            assert_eq!((res.status, res.nodes, res.budget), ("refuted", Some(1), Some(leaf as u32 - 3)), "one sorter of {}: {}", leaf, res.line());
            // two and three of them merged
            for n in [2 * leaf, 3 * leaf - 1] {
                let res = pass(&toy_rows(n, n - 3, Net::Wide(leaf)).c);
                assert_eq!(found(&res), want("refuted", n as u32 - 3, n, 1, n - 1, 1), "{} rows on sorters of {}: {}", n, leaf, res.line());
            }
        }
        // a sorter of seven single inputs is not read
        let res = pass(&toy_rows(7, 2, Net::Wide(7)).c);
        assert_eq!((res.status, res.place, res.miss, res.budgets), ("none", "budget", "parts", None), "{}", res.line());
    }

    #[test]
    fn formulas_without_the_shape_end_at_an_early_test() {
        // no clause at all; no unit clause; no clause of three literals
        let res = pass(&[]);
        assert_eq!((res.status, res.place), ("none", "units"));
        let mut enc = toy_rows(4, 1, Net::Totalizer);
        enc.c.retain(|c| c.len() != 1);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.candidates), ("none", "units", None), "{}", res.line());
        let res = pass(&[vec![1, 2], vec![-1], vec![2, 3, 4, 5]]);
        assert_eq!((res.status, res.place), ("none", "ternary"));
        // an empty clause: the search says so at once
        let mut enc = toy_rows(4, 1, Net::Totalizer);
        enc.c.push(vec![]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place), ("none", "empty-clause"));
        // clauses of three literals, none of them a relaxation: eight
        // pigeons in seven holes with a unit clause
        let mut php: Vec<Vec<i32>> = Vec::new();
        for p in 0..8 {
            php.push((0..7).map(|h| p * 7 + h + 1).collect());
            for h in 0..7 {
                for q in 0..p {
                    php.push(vec![-(p * 7 + h + 1), -(q * 7 + h + 1)]);
                }
            }
        }
        php.extend([vec![1, 2, 3], vec![8, 9, 10], vec![15, 16, 17], vec![22, 23, 24], vec![-56]]);
        let res = pass(&php);
        assert_eq!((res.status, res.place, res.candidates, res.walked), ("none", "candidates", Some(0), None), "{}", res.line());
        // the unit clauses alone run into a conflict
        let mut enc = toy_rows(5, 1, Net::Totalizer);
        enc.c.push(vec![1]);
        enc.c.push(vec![2]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place), ("none", "root-conflict"), "{}", res.line());
    }

    #[test]
    fn a_literal_that_its_pair_also_determines_is_no_relaxation() {
        // b = (x = y) written both ways is an XOR gate: nothing is relaxed.
        // (A budget of none: its network holds not-b in clauses of two
        // literals only, so the gate's four clauses are all there is.)
        let mut enc = toy_rows(5, 0, Net::Totalizer);
        for i in 0..5i32 {
            let (x, y, b) = (i + 1, i + 6, i + 11);
            enc.add(&[-b, -x, y]);
            enc.add(&[-b, x, -y]);
        }
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.candidates), ("none", "candidates", Some(0)), "{}", res.line());
        // with two of the five still one-way, the budget is over two inputs
        // and three literals that are no relaxation: no budget is read
        let mut enc = toy_rows(5, 0, Net::Totalizer);
        for i in 0..3i32 {
            let (x, y, b) = (i + 1, i + 6, i + 11);
            enc.add(&[-b, -x, y]);
            enc.add(&[-b, x, -y]);
        }
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.candidates, res.budgets), ("none", "budget", Some(2), None), "{}", res.line());
    }

    #[test]
    fn cones_that_are_no_tree_of_mergers() {
        // the seven-row toy on a totalizer; its root output "at least four"
        // is the last variable before the unit clause
        let base = toy_rows(7, 3, Net::Totalizer);
        assert_eq!(pass(&base.c).status, "refuted");
        let o = -base.c.last().unwrap()[0];
        let b = |i: i32| 14 + i; // the relaxation literals are 15 to 21
        // a rule of the root that reads inputs past the nodes below it
        // (true of the formula: with b1, b2, b4 and b7 four are true): the
        // inputs a head depends on are then no run of the walk's numbers
        let mut enc = base.clone();
        enc.add(&[-b(1), -b(2), -b(4), -b(7), o]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "gap"), "{}", res.line());
        // the same on a counter of three inputs, where the numbers still
        // run on: "b1 and both of the first two give two of the three"
        let small = toy_rows(3, 1, Net::Counter);
        assert_eq!(pass(&small.c).status, "tight");
        let last = -small.c.last().unwrap()[0]; // "two of the three"
        let mut enc = small.clone();
        enc.add(&[-7, -(last - 2), last]); // last - 2: "two of the first two"
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "covered"), "{}", res.line());
        // a rule that reads a head two nodes down: "two of the first two
        // give two of the four"
        let four = toy_rows(4, 1, Net::Counter);
        assert_eq!(pass(&four.c).status, "refuted");
        let last = -four.c.last().unwrap()[0]; // "two of the four"
        let mut enc = four.clone();
        enc.add(&[-(last - 4), last]); // the heads: 13; 14 15; 16 17; 18 19
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "skip"), "{}", res.line());
        // a head that needs itself
        let mut enc = base.clone();
        let extra = enc.var();
        enc.add(&[-extra, o]);
        enc.add(&[-o, extra]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "cycle"), "{}", res.line());
        // a head with a unit clause of its own
        let mut enc = base.clone();
        let extra = enc.var();
        enc.add(&[-extra, o]);
        enc.add(&[extra]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "unit-head"), "{}", res.line());
        // a literal with no rule
        let mut enc = base.clone();
        let extra = enc.var();
        enc.add(&[-extra, o]);
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "no-rule"), "{}", res.line());
        // three parts merged at once
        let mut enc = Enc::default();
        let (x, y, bs) = (enc.vars(6), enc.vars(6), enc.vars(6));
        for i in 0..6 {
            enc.add(&[bs[i], x[i], y[i]]);
            enc.add(&[bs[i], -x[i], -y[i]]);
            for j in 0..i {
                enc.add(&[-x[i], -x[j]]);
                enc.add(&[-y[i], -y[j]]);
            }
        }
        let parts: Vec<Vec<i32>> = (0..3).map(|p| direct(&mut enc, &bs[2 * p..2 * p + 2], 2)).collect();
        let out = enc.vars(3);
        for i in 0..=2usize {
            for j in 0..=2usize {
                for l in 0..=2usize {
                    if (1..=3).contains(&(i + j + l)) {
                        let mut cl = vec![out[i + j + l - 1]];
                        for (p, c) in [(0, i), (1, j), (2, l)] {
                            if c > 0 {
                                cl.push(-parts[p][c - 1]);
                            }
                        }
                        enc.add(&cl);
                    }
                }
            }
        }
        enc.add(&[-out[2]]);
        assert!(!has_model(enc.nv as usize, &enc.c), "six rows and a budget of two");
        let res = pass(&enc.c);
        assert_eq!((res.status, res.place, res.miss), ("none", "budget", "parts"), "{}", res.line());
    }

    #[test]
    fn an_output_above_the_roots_count_is_left_out_of_the_proof() {
        // eight rows, a budget of one, and one more output of the first half
        // of the totalizer: "both of the first pair and both of the second",
        // which feeds the root. Its count, four, is above the root's two: no
        // lemma needs it, and the proof makes no variable for it
        let mut enc = toy_rows(8, 1, Net::Totalizer);
        let root = -enc.c.iter().find(|c| c.len() == 1).unwrap()[0];
        let two: Vec<i32> = enc.c.iter().filter(|c| c.len() == 3 && ((c.contains(&-17) && c.contains(&-18)) || (c.contains(&-19) && c.contains(&-20)))).map(|c| *c.iter().find(|&&l| l > 0).unwrap()).collect();
        assert_eq!(two.len(), 2, "the two outputs \"both of a pair\" of the first half");
        let high = enc.var();
        enc.add(&[-two[0], -two[1], high]);
        enc.add(&[-high, root]);
        let plain = pass(&toy_rows(8, 1, Net::Totalizer).c);
        let res = pass(&enc.c);
        assert_eq!(found(&res), want("refuted", 1, 8, 1, 7, 1), "{}", res.line());
        assert_eq!((res.heads, res.nodes), (plain.heads.map(|h| h + 1), plain.nodes), "one more head, the same tree");
        // with a proof file: every line is written
        let path = scratch_file("high");
        let w = Writer::create(path.to_str().unwrap(), enc.c.len() as u64).unwrap();
        let (with, mut derived) = pass_units(&enc.c, u64::MAX, Some(w));
        drop(derived.proof.take());
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        assert_eq!((with.status, text.lines().count() as u64), ("refuted", 1 + with.proof_lines.unwrap()));
        assert_eq!(text.lines().last(), Some("rup >= 1 ;"));
    }

    #[test]
    fn several_unit_clauses_and_several_budgets() {
        // a unit clause that leads nowhere before the budget's, and after it
        let toy = toy_rows(5, 2, Net::Sort3);
        let (lone, more) = (toy.nv + 1, toy.nv + 2);
        for front in [true, false] {
            let mut c = toy.c.clone();
            let extra = vec![vec![-lone], vec![lone, -more], vec![more, -lone]];
            if front {
                c.splice(0..0, extra);
            } else {
                c.extend(extra);
            }
            let res = pass(&c);
            assert_eq!((res.status, res.walked, res.budgets, res.budget), ("refuted", Some(2), Some(1), Some(2)), "{}", res.line());
        }
        // two budgets over rows of their own: the one that refutes decides,
        // whichever comes first
        let shifted = |enc: &Enc, by: i32| -> Vec<Vec<i32>> { enc.c.iter().map(|c| c.iter().map(|&l| l + by * l.signum()).collect()).collect() };
        let (loose, short) = (toy_rows(5, 4, Net::Counter), toy_rows(6, 2, Net::Totalizer));
        let mut one = loose.c.clone();
        one.extend(shifted(&short, loose.nv));
        let res = pass(&one);
        assert_eq!((res.status, res.budgets, res.budget, res.rows), ("refuted", Some(2), Some(2), Some(6)), "{}", res.line());
        let mut other = short.c.clone();
        other.extend(shifted(&loose, short.nv));
        let res = pass(&other);
        assert_eq!((res.status, res.budget, res.rows), ("refuted", Some(2), Some(6)), "{}", res.line());
        // two that refute nothing: the better one is reported
        let tight = toy_rows(6, 4, Net::Sort3);
        let mut both = loose.c.clone();
        both.extend(shifted(&tight, loose.nv));
        let res = pass(&both);
        assert_eq!((res.status, res.budgets, res.budget, res.rows), ("tight", Some(2), Some(4), Some(6)), "{}", res.line());
    }

    #[test]
    fn what_the_pass_refutes_has_no_model() {
        // Small formulas of the pass's own material, at random: rows of two
        // or three variables with a relaxation literal between neighbours,
        // "not both" clauses between literals of different rows, now and then
        // one more clause, and a budget on a network of some kind. Whatever
        // the pass refutes is tried by a plain search.
        let mut next = dice(7);
        let (mut refuted, mut with_model, mut tight) = (0, 0, 0);
        for round in 0..400 {
            let mut enc = Enc::default();
            let n = 3 + next(3) as usize;
            let mut rows: Vec<Vec<i32>> = Vec::new();
            let mut bs: Vec<i32> = Vec::new();
            for _ in 0..n {
                let row = enc.vars(2 + next(2) as usize);
                for w in row.windows(2) {
                    let b = enc.var();
                    enc.add(&[b, w[0], w[1]]);
                    enc.add(&[b, -w[0], -w[1]]);
                    bs.push(b);
                }
                rows.push(row);
            }
            // most of the time the first variables exclude each other when
            // true and when false, as in the toy; a few pairs are dropped
            // and a few others added
            let dense = next(4) != 0;
            for i in 0..n {
                for j in 0..i {
                    for sign in [1, -1] {
                        if dense && next(8) != 0 {
                            enc.add(&[-sign * rows[i][0], -sign * rows[j][0]]);
                        }
                    }
                    if next(6) == 0 {
                        let (a, c) = (rows[i][next(rows[i].len() as u64) as usize], rows[j][next(rows[j].len() as u64) as usize]);
                        enc.add(&[if next(2) == 0 { a } else { -a }, if next(2) == 0 { c } else { -c }]);
                    }
                }
            }
            if next(5) == 0 {
                let pick = |next: &mut dyn FnMut(u64) -> u64, enc: &Enc| -> i32 {
                    let v = 1 + next(enc.nv as u64) as i32;
                    if next(2) == 0 {
                        v
                    } else {
                        -v
                    }
                };
                let c: Vec<i32> = (0..2 + next(2)).map(|_| pick(&mut next, &enc)).collect();
                enc.add(&c);
            }
            let k = next(bs.len() as u64) as usize;
            let net = [Net::Totalizer, Net::Counter, Net::Sort3, Net::Wide(4), Net::Wide(6)][next(5) as usize];
            budget(&mut enc, &bs, k, net);
            let enc = if next(2) == 0 { renamed(&enc, round) } else { enc };
            let res = pass(&enc.c);
            let model = has_model(enc.nv as usize, &enc.c);
            if res.status == "refuted" {
                assert!(!model, "round {}: refuted, and the formula has a model: {}\n{:?}", round, res.line(), enc.c);
                refuted += 1;
            }
            with_model += model as usize;
            tight += (res.status == "tight") as usize;
        }
        assert!(refuted > 60 && with_model > 60 && tight > 10, "{} refuted, {} with a model, {} tight", refuted, with_model, tight);
    }

    // -- work ----------------------------------------------------------------

    #[test]
    fn the_same_formula_costs_the_same_every_time() {
        for enc in [toy_rows(7, 4, Net::Sort3), toy_break(4, 3, Net::Counter, true), toy_break(4, 4, Net::Totalizer, false)] {
            let first = pass(&enc.c);
            assert!(first.done > 0);
            for _ in 0..3 {
                assert_eq!(pass(&enc.c), first);
            }
        }
    }

    /// Every limit from nothing to the pass's whole work, `stride` units
    /// apart: the pass says `limit` and has derived nothing, or it says what
    /// it says with no limit, with every count the same.
    fn sweep(clauses: &[Vec<i32>], stride: u64, what: &str) {
        sweep_goal(clauses, None, stride, what)
    }

    fn sweep_goal(clauses: &[Vec<i32>], tight: Option<Goal>, stride: u64, what: &str) {
        let (full, whole) = pass_goal(clauses, tight, u64::MAX, None);
        assert!(matches!(full.status, "refuted" | "tight" | "loose" | "none"), "{}: {}", what, full.status);
        let mut whole_from = None;
        let mut room = 0u64;
        loop {
            let (res, derived) = pass_goal(clauses, tight, room, None);
            if res.status == "limit" {
                assert!(whole_from.is_none(), "{}: cut at {} units after {:?} sufficed", what, room, whole_from);
                assert!(!derived.refuted && derived.clauses.is_empty(), "{}: something derived at a limit of {}", what, room);
                assert!(room < full.done, "{}: cut with room for all of it ({} of {})", what, room, full.done);
                assert!(!res.place.is_empty(), "{}: a cut names its step", what);
            } else {
                assert_eq!(res, full, "{}: a limit of {} units", what, room);
                assert_eq!(derived.clauses, whole.clauses, "{}: a limit of {} units", what, room);
                assert!(room >= full.done, "{}: the whole result with {} units of {}", what, room, full.done);
                whole_from.get_or_insert(room);
            }
            if room > full.done + stride {
                break;
            }
            room += stride;
        }
        assert_eq!(whole_from.map(|r| r <= full.done + stride), Some(true), "{}", what);
    }

    #[test]
    fn every_limit_gives_the_limit_or_the_whole_result() {
        // unit by unit on the smallest toy of each outcome and network
        sweep(&toy_rows(4, 1, Net::Totalizer).c, 1, "four rows, refuted");
        sweep(&toy_rows(4, 1, Net::Counter).c, 1, "four rows, counter");
        sweep(&toy_rows(4, 1, Net::Sort3).c, 1, "four rows, sorters");
        sweep(&toy_rows(4, 2, Net::Sort3).c, 1, "four rows, tight");
        sweep(&toy_rows(4, 3, Net::Counter).c, 1, "four rows, loose");
        sweep(&toy_rows(5, 2, Net::Wide(5)).c, 1, "five rows on one sorter");
        // in steps on larger ones (the steps share no factor with 8 or 4,096)
        sweep(&toy_rows(7, 4, Net::Sort3).c, 7, "seven rows");
        sweep(&toy_break(4, 3, Net::Sort3, false).c, 37, "schedule, refuted");
        sweep(&toy_break(4, 4, Net::Counter, true).c, 61, "schedule, tight, second constraint");
        sweep(&toy_break(6, 7, Net::Totalizer, false).c, 331, "schedule of six");
    }

    #[test]
    fn large_pieces_of_work_are_paid_before_they_are_done() {
        // the kinds of formula a limit can be slipped past: a rule of
        // 100,000 literals in the budget's cone; 100,000 copies of one
        // clause of three literals; a toy whose variables are numbered from
        // 300,001 (huge tables, little formula)
        let toy = toy_rows(5, 2, Net::Totalizer);
        let o = -toy.c.last().unwrap()[0];
        let mut long = toy.c.clone();
        let mut rule: Vec<i32> = (1..=100_000).map(|i| -(toy.nv + i)).collect();
        rule.push(o);
        long.push(rule);
        let mut copies = toy.c.clone();
        copies.extend(std::iter::repeat_n(vec![1, 6, 11], 100_000));
        let high: Vec<Vec<i32>> = toy.c.iter().map(|c| c.iter().map(|&l| l + 300_000 * l.signum()).collect()).collect();
        for (clauses, what) in [(&long, "one long rule"), (&copies, "many copies"), (&high, "high variable numbers")] {
            let full = pass(clauses);
            assert!(matches!(full.status, "refuted" | "none"), "{}: {}", what, full.status);
            for step in 0..=40u64 {
                // from nothing to a little past the whole work
                let room = full.done / 39 * step;
                let (res, derived) = pass_units(clauses, room, None);
                if res.status == "limit" {
                    assert!(!derived.refuted && derived.clauses.is_empty(), "{}", what);
                    assert!(room < full.done, "{}: cut with room for all of it", what);
                } else {
                    assert_eq!(res, full, "{}: a limit of {} units of {}", what, room, full.done);
                }
            }
        }
        // the high numbers do not change what is found; the copies make the
        // first b no relaxation literal, and the long rule has no rule for
        // its own literals
        assert_eq!(found(&pass(&high)), found(&pass(&toy.c)));
        assert_eq!(pass(&copies).status, "none");
        assert_eq!(pass(&long).miss, "no-rule");
    }

    #[test]
    fn a_raised_stop_flag_ends_the_pass_with_nothing_derived() {
        let f = formula(&toy_break(4, 3, Net::Sort3, false).c);
        for (memory, want) in [(false, "stopped"), (true, "no-room")] {
            let mut derived = nothing_derived(None, &f);
            let stop = AtomicBool::new(true);
            let mut ticks = 0u64;
            let short = move || memory;
            let res = work(&f, &mut derived, None, u64::MAX, &mut ticks, &stop, &short);
            assert_eq!(res.status, want);
            assert!(!derived.refuted && derived.clauses.is_empty());
            assert!(res.done <= 2 * STEP, "ended {} units after the flag went up", res.done);
        }
    }

    #[test]
    fn the_limit_is_counted_from_where_the_clock_stands() {
        // the stage hands over a tick count to stop at
        let f = formula(&toy_break(4, 3, Net::Sort3, false).c);
        let full = pass(&toy_break(4, 3, Net::Sort3, false).c);
        let stop = AtomicBool::new(false);
        let short = || false;
        for (budget, want) in [(5_000 + full.work + 1, "refuted"), (5_000 + full.work - 1, "limit"), (5_000, "limit"), (10, "limit")] {
            let mut derived = nothing_derived(None, &f);
            let mut ticks = 5_000u64;
            let res = work(&f, &mut derived, None, budget, &mut ticks, &stop, &short);
            assert_eq!(res.status, want, "a clock at 5,000 and a stop at {}", budget);
            assert_eq!(ticks, 5_000 + res.work);
            assert_eq!(derived.refuted, want == "refuted");
        }
    }

    // -- the proof -----------------------------------------------------------

    fn scratch_file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("sat13-structrelax-{}-{}.pbp", std::process::id(), name))
    }

    #[test]
    fn the_proof_is_written_only_for_a_refutation() {
        let path = scratch_file("refuted");
        let toy = toy_rows(4, 1, Net::Totalizer);
        let w = Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap();
        let (res, mut derived) = pass_units(&toy.c, u64::MAX, Some(w));
        assert_eq!(res.status, "refuted");
        let lines = res.proof_lines.unwrap();
        assert!(derived.refuted);
        // twelve variables in the rows; the network's follow; the proof's
        // own come after every variable of the formula
        assert!(derived.last_var > toy.nv, "the proof's variables are counted");
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count() as u64, 1 + lines, "every line is in the file before the pass says refuted:\n{}", text);
        // the first pattern of the first row: its variable true, its b false
        let z = toy.nv + 1;
        assert_eq!(text.lines().nth(1), Some(format!("red 2 ~x{z} 1 x1 1 ~x9 >= 2 : x{z} -> 0 ;").as_str()), "{}", text);
        assert_eq!(text.lines().nth(2), Some(format!("red 1 x{z} 1 ~x1 1 x9 >= 1 : x{z} -> 1 ;").as_str()), "{}", text);
        assert_eq!(text.lines().last(), Some("rup >= 1 ;"));
        assert!(text.contains("\npol "), "{}", text);
        drop(derived.proof.take());
        // nothing refuted, and every limit short of the whole work: only
        // the stage's heading is in the file
        let full = pass_units(&toy.c, u64::MAX, Some(Writer::create(scratch_file("whole").to_str().unwrap(), toy.c.len() as u64).unwrap())).0;
        let _ = std::fs::remove_file(scratch_file("whole"));
        assert_eq!(full.status, "refuted");
        for (enc, room) in [(toy_rows(4, 2, Net::Totalizer), u64::MAX), (toy_rows(4, 3, Net::Sort3), u64::MAX), (toy.clone(), full.done - 1), (toy.clone(), full.done - 40), (toy.clone(), full.done / 2)] {
            let path = scratch_file("not-refuted");
            let w = Writer::create(path.to_str().unwrap(), enc.c.len() as u64).unwrap();
            let (res, mut derived) = pass_units(&enc.c, room, Some(w));
            assert_ne!(res.status, "refuted");
            assert_eq!(derived.last_var, enc.nv, "no variable of the proof is taken");
            drop(derived.proof.take());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "status {}", res.status);
            let _ = std::fs::remove_file(&path);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_proof_costs_the_same_with_a_file_and_without() {
        // its lines are counted and paid before the first is written, file or no file
        for enc in [toy_rows(6, 2, Net::Sort3), toy_break(4, 3, Net::Counter, false)] {
            let path = scratch_file("cost");
            let w = Writer::create(path.to_str().unwrap(), enc.c.len() as u64).unwrap();
            let (with, mut derived) = pass_units(&enc.c, u64::MAX, Some(w));
            drop(derived.proof.take());
            let _ = std::fs::remove_file(&path);
            let without = pass(&enc.c);
            assert_eq!((with.status, with.done), ("refuted", without.done));
            assert!(with.proof_lines.unwrap() > 50 && without.proof_lines == Some(0));
        }
    }

    #[test]
    fn a_proof_line_that_cannot_be_written_means_no_refutation() {
        // a file that takes no byte: the lines sit in the writer's buffer
        // until the pass sends them, and that fails
        let toy = toy_rows(4, 1, Net::Totalizer);
        let w = Writer::create("/dev/full", toy.c.len() as u64).expect("/dev/full opens");
        let f = formula(&toy.c);
        let mut derived = nothing_derived(Some(w), &f);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = || false;
        let res = work(&f, &mut derived, None, u64::MAX, &mut ticks, &stop, &short);
        assert_eq!((res.status, res.place), ("proof-failed", "proof"), "{}", res.line());
        assert!(!derived.refuted && derived.clauses.is_empty(), "no empty clause without its proof");
        assert!(derived.proof.as_ref().unwrap().failed, "and the stage is told");
        assert_eq!(res.proof_lines, None);
        // a writer that failed before the pass: nothing is tried
        let mut w = Writer::create("/dev/full", toy.c.len() as u64).unwrap();
        w.failed = true;
        let mut derived = nothing_derived(Some(w), &f);
        let res = work(&f, &mut derived, None, u64::MAX, &mut ticks, &stop, &short);
        assert_eq!(res.status, "proof-failed");
        assert!(!derived.refuted && derived.clauses.is_empty());
    }

    // -- a budget equal to the bound -------------------------------------------

    /// How many of the clauses have one literal, two literals of the
    /// formula's own variables, and a variable above the formula's.
    /// Three rows of which no two go without their relaxation (a clause
    /// (b b') for every two of them), and at most two relaxations.
    fn toy_one_set(net: Net) -> Enc {
        let mut enc = Enc::default();
        let (x, y, b) = (enc.vars(3), enc.vars(3), enc.vars(3));
        for i in 0..3 {
            enc.add(&[b[i], x[i], y[i]]);
            enc.add(&[b[i], -x[i], -y[i]]);
            for j in 0..i {
                enc.add(&[b[i], b[j]]);
            }
        }
        budget(&mut enc, &b, 2, net);
        enc
    }

    #[test]
    fn one_set_of_patterns_at_a_budget_equal_to_the_bound() {
        // all six patterns exclude each other: one set, the bound is
        // 3 - 1 = 2, and the budget is 2
        for net in NETS {
            let enc = toy_one_set(net);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!(found(&res), want("tight", 2, 3, 1, 2, 1), "{:?}: {}", net, res.line());
            // six patterns of three clauses each, three rows, fifteen
            // exclusions, and the one set's clause: one of the six is true
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(18 + 3 + 15 + 1), (0, 0, 37)), "{:?}", net);
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 6);
            assert_eq!(derived.clauses.iter().filter(|c| c.len() == 6).count(), 1, "{:?}", net);
            // nothing over the formula's own variables
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Units), u64::MAX, None);
            assert_eq!((res.derived, derived.clauses.len()), (Some(0), 0), "{:?}", net);
        }
    }

    fn kinds(nv: i32, derived: &[Vec<i32>]) -> (usize, usize, usize) {
        let own = |c: &Vec<i32>| c.iter().all(|l| l.abs() <= nv);
        (derived.iter().filter(|c| c.len() == 1 && own(c)).count(), derived.iter().filter(|c| c.len() == 2 && own(c)).count(), derived.iter().filter(|c| !own(c)).count())
    }

    #[test]
    fn a_budget_equal_to_the_bound_gives_clauses_for_the_search() {
        // four teams with a budget of four: eight rows of two relaxation
        // literals each; the four relaxation literals between the halves are
        // in no row
        for net in NETS {
            let enc = toy_break(4, 4, net, false);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Units), u64::MAX, None);
            assert_eq!(found(&res), want("tight", 4, 8, 4, 4, 2), "{:?}: {}", net, res.line());
            // a unit clause for each of the four, one pair for each row
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(12), (4, 8, 0)), "{:?}", net);
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 0);
            assert_eq!(res.proof_lines, Some(0), "no proof file, no line");
            let units = derived.clauses;
            // with the patterns: 16 of them, each defined by four clauses;
            // eight row clauses; four sets of four patterns with six
            // exclusions each; one clause a set
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(12 + 64 + 8 + 24 + 4), (4, 8, 100)), "{:?}", net);
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 16);
            assert!(units.iter().all(|c| derived.clauses.contains(c)), "the unit clauses and the pairs are among them");
            // the patterns are the 16 variables right after the formula's
            let top = derived.clauses.iter().flatten().map(|l| l.abs()).max().unwrap();
            assert_eq!(top, enc.nv + 16);
            assert!(derived.last_var > top, "the proof's own variables come after them");
            // the toy has a model, and has one with the clauses
            let mut all = enc.c.clone();
            all.extend(derived.clauses.iter().cloned());
            assert!(has_model(top as usize, &all), "{:?}", net);
        }
        // rows of one relaxation literal, each in its row: nothing over the
        // formula's own variables follows
        for net in NETS {
            let enc = toy_rows(5, 3, net);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Units), u64::MAX, None);
            assert_eq!((res.status, res.place, res.derived), ("tight", "derived", Some(0)), "{:?}: {}", net, res.line());
            assert!(derived.clauses.is_empty());
            // ten patterns of three clauses each, five rows, two sets of
            // five patterns with ten exclusions each, one clause a set
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(30 + 5 + 20 + 2), (0, 0, 57)), "{:?}: {}", net, res.line());
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 10);
        }
        // asked for nothing: nothing
        let (res, derived) = pass_goal(&toy_break(4, 4, Net::Sort3, false).c, None, u64::MAX, None);
        assert_eq!((res.status, res.place, res.derived, derived.clauses.len()), ("tight", "bound", None, 0));
    }

    #[test]
    fn the_clauses_for_the_search_follow_on_rows_of_every_size() {
        // the toy of n rows has a model from a budget of n - 2 on; at n - 2
        // every clause handed over has to follow, whatever the network
        // (the check is a plain search, and what it has to refute is a
        // counting argument: the sizes stay small here, and the larger toys
        // go through VeriPB in tests/structrelax.rs)
        for net in [Net::Totalizer, Net::Counter, Net::Sort3, Net::Wide(4), Net::Wide(6)] {
            for n in 3..=7usize {
                let enc = toy_rows(n, n - 2, net);
                for goal in [Goal::Units, Goal::Patterns] {
                    let (res, derived) = pass_goal(&enc.c, Some(goal), u64::MAX, None);
                    assert_eq!((res.status, res.place), ("tight", "derived"), "{:?} {}: {}", net, n, res.line());
                    // n patterns "x true" in one set, n patterns "y true" in the other
                    let want = if goal == Goal::Patterns { 6 * n + n + n * (n - 1) + 2 } else { 0 };
                    assert_eq!(res.derived, Some(want), "{:?} {}: {}", net, n, res.line());
                    if n <= 4 {
                        let defined = sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses);
                        assert_eq!(defined, if goal == Goal::Patterns { 2 * n } else { 0 }, "{:?} {}", net, n);
                    }
                }
            }
        }
        // the schedule toy with a second constraint over the relaxation literals
        let enc = toy_break(4, 4, Net::Sort3, true);
        let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
        assert_eq!((res.status, res.place), ("tight", "derived"), "{}", res.line());
        assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 16);
        // and of six teams: 24 patterns (its clauses are checked through the proof)
        let enc = toy_break(6, 8, Net::Totalizer, false);
        let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
        assert_eq!((res.status, res.place, res.derived), ("tight", "derived", Some(78 + 144 + 12 + 60 + 4)), "{}", res.line());
        let top = derived.clauses.iter().flatten().map(|l| l.abs()).max().unwrap();
        assert_eq!(top, enc.nv + 24);
    }

    #[test]
    fn of_several_budgets_the_first_that_equals_its_bound_gives_the_clauses() {
        let shifted = |enc: &Enc, by: i32| -> Vec<Vec<i32>> { enc.c.iter().map(|c| c.iter().map(|&l| l + by * l.signum()).collect()).collect() };
        let (loose, five, six, short) = (toy_rows(5, 4, Net::Counter), toy_rows(5, 3, Net::Sort3), toy_rows(6, 4, Net::Totalizer), toy_rows(6, 2, Net::Totalizer));
        let join = |a: &Enc, b: &Enc| -> (i32, Vec<Vec<i32>>) {
            let mut c = a.c.clone();
            c.extend(shifted(b, a.nv));
            (a.nv + b.nv, c)
        };
        // (five rows: 57 clauses, as above; six rows: 12 patterns of three
        // clauses, six rows, two sets of six with 15 exclusions, two clauses)
        for (a, b, want) in [(&loose, &five, 57), (&five, &loose, 57), (&five, &six, 57), (&six, &five, 74)] {
            let (nv, c) = join(a, b);
            let (res, derived) = pass_goal(&c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!((res.status, res.place, res.budgets, res.derived), ("tight", "derived", Some(2), Some(want)), "{}", res.line());
            sound_for_the_search(nv as usize, &c, &derived.clauses);
        }
        // one that is below its bound beside one that equals its own: the
        // formula is refuted, and no clause but the empty one is handed over
        for (a, b) in [(&five, &short), (&short, &five)] {
            let (_, c) = join(a, b);
            let (res, derived) = pass_goal(&c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!((res.status, res.derived, derived.clauses.len()), ("refuted", None, 1), "{}", res.line());
        }
    }

    #[test]
    fn every_limit_gives_the_limit_or_all_the_clauses() {
        sweep_goal(&toy_rows(4, 2, Net::Sort3).c, Some(Goal::Patterns), 1, "four rows, the patterns");
        sweep_goal(&toy_rows(4, 2, Net::Counter).c, Some(Goal::Units), 1, "four rows, no clause");
        sweep_goal(&toy_break(4, 4, Net::Totalizer, false).c, Some(Goal::Units), 37, "schedule, unit clauses and pairs");
        sweep_goal(&toy_break(4, 4, Net::Counter, true).c, Some(Goal::Patterns), 61, "schedule, the patterns, second constraint");
    }

    #[test]
    fn the_clauses_for_the_search_are_lines_of_the_proof() {
        for goal in [Goal::Units, Goal::Patterns] {
            let enc = toy_break(4, 4, Net::Sort3, false);
            let path = scratch_file(if goal == Goal::Units { "even-units" } else { "even-patterns" });
            let w = Writer::create(path.to_str().unwrap(), enc.c.len() as u64).unwrap();
            let (with, mut derived) = pass_goal(&enc.c, Some(goal), u64::MAX, Some(w));
            let w = derived.proof.take().unwrap();
            // every clause handed over is a line that the proof keeps, and
            // no line is kept twice
            let mut core = w.core.clone();
            assert_eq!(core.len(), derived.clauses.len());
            core.sort_unstable();
            core.dedup();
            assert_eq!(core.len(), derived.clauses.len());
            assert!(!w.refuted && !w.failed);
            drop(w);
            let text = std::fs::read_to_string(&path).unwrap();
            let _ = std::fs::remove_file(&path);
            let lines = with.proof_lines.unwrap();
            assert_eq!(text.lines().count() as u64, 1 + lines, "every line is in the file before a clause is handed over");
            assert!(!text.contains("\nrup >= 1 ;"), "nothing is refuted");
            // a kept line reads as its clause: line numbers run on from the
            // formula's clauses
            let first = enc.c.len() as u64;
            for (c, &id) in derived.clauses.iter().zip(core.iter()) {
                let _ = c;
                assert!(id > first && id <= first + lines);
            }
            // the same work and the same clauses with no file
            let (without, plain) = pass_goal(&enc.c, Some(goal), u64::MAX, None);
            assert_eq!((with.done, with.derived), (without.done, without.derived));
            assert_eq!(plain.clauses, derived.clauses);
            assert_eq!(without.proof_lines, Some(0));
        }
    }

    #[test]
    fn a_proof_line_that_cannot_be_written_means_no_clause_for_the_search() {
        let toy = toy_break(4, 4, Net::Totalizer, false);
        let w = Writer::create("/dev/full", toy.c.len() as u64).expect("/dev/full opens");
        let f = formula(&toy.c);
        let mut derived = nothing_derived(Some(w), &f);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = || false;
        let res = work(&f, &mut derived, Some(Goal::Patterns), u64::MAX, &mut ticks, &stop, &short);
        assert_eq!((res.status, res.place, res.derived), ("proof-failed", "proof", None), "{}", res.line());
        assert!(!derived.refuted && derived.clauses.is_empty(), "no clause without its proof");
        assert!(derived.proof.as_ref().unwrap().failed, "and the stage is told");
    }

    #[test]
    fn a_stop_flag_that_goes_up_while_the_proof_is_written_ends_the_pass() {
        // The run that writes the proof is paid for before its first line.
        // It still looks at the stop flag, once every STEP units of what it
        // writes. Here the flag goes up at its first look, its second, and
        // one in the middle.
        let toy = toy_break(6, 7, Net::Sort3, false);
        let f = formula(&toy.c);
        let (whole, looks) = {
            let path = scratch_file("stop-whole");
            let w = Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap();
            let mut derived = nothing_derived(Some(w), &f);
            let stop = AtomicBool::new(false);
            let mut ticks = 0u64;
            let short = || false;
            let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            let res = go(&f, &mut derived, None, &mut clock);
            let looks = clock.polls;
            assert_eq!(res.status, "refuted");
            drop(derived.proof.take());
            let n = std::fs::read_to_string(&path).unwrap().lines().count();
            let _ = std::fs::remove_file(&path);
            (n, looks)
        };
        assert!(looks >= 3, "the toy's proof is too short for this test: {} looks at the flag", looks);
        for (memory, want) in [(false, "stopped"), (true, "no-room")] {
            for at in [1, 2, (looks + 1) / 2] {
                let path = scratch_file("stop-early");
                let w = Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap();
                let mut derived = nothing_derived(Some(w), &f);
                let stop = AtomicBool::new(false);
                let mut ticks = 0u64;
                let short = move || memory;
                let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
                clock.trip_at = at;
                let res = go(&f, &mut derived, None, &mut clock);
                assert_eq!((res.status, res.place), (want, "proof"), "the flag up at look {}: {}", at, res.line());
                assert!(stop.load(std::sync::atomic::Ordering::Relaxed));
                assert!(!derived.refuted && derived.clauses.is_empty(), "no empty clause from half a proof");
                assert_eq!(res.proof_lines, None);
                // what is in the file holds as far as it goes: the writer is
                // not marked as failed, and the variables that the written
                // lines define are taken
                let w = derived.proof.take().unwrap();
                assert!(!w.failed);
                assert!(derived.last_var > toy.nv, "the variables of the lines written are taken");
                drop(w);
                let n = std::fs::read_to_string(&path).unwrap().lines().count();
                let _ = std::fs::remove_file(&path);
                assert!(n < whole, "{} lines of {} in the file after the flag went up at look {}", n, whole, at);
            }
        }
        // with no proof file nothing is written, and there is no look to trip over
        let mut derived = nothing_derived(None, &f);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.trip_at = 1;
        let res = go(&f, &mut derived, None, &mut clock);
        assert_eq!((res.status, clock.polls), ("refuted", 0));
    }

    #[test]
    fn a_stop_flag_that_goes_up_while_the_clauses_are_listed_hands_nothing_over() {
        // a budget equal to the bound: the second run lists the clauses for
        // the search, with a proof file and without one, and looks at the
        // stop flag as it goes
        let toy = toy_break(6, 8, Net::Sort3, false);
        let f = formula(&toy.c);
        for goal in [Goal::Units, Goal::Patterns] {
            for file in [false, true] {
                let run = |at: u64| {
                    let path = scratch_file("stop-listing");
                    let w = file.then(|| Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap());
                    let mut derived = nothing_derived(w, &f);
                    let stop = AtomicBool::new(false);
                    let mut ticks = 0u64;
                    let short = || false;
                    let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
                    clock.trip_at = at;
                    let res = go(&f, &mut derived, Some(goal), &mut clock);
                    let looks = clock.polls;
                    let failed = derived.proof.take().is_some_and(|w| w.failed);
                    let _ = std::fs::remove_file(&path);
                    (res, derived.clauses.len(), derived.last_var, looks, failed)
                };
                let (res, n, _, looks, _) = run(0);
                assert_eq!((res.status, res.place, res.derived), ("tight", "derived", Some(n)), "{:?} {}", goal, res.line());
                assert!(n > 0 && looks >= 2, "{:?}: {} clauses, {} looks at the flag", goal, n, looks);
                for at in [1, looks] {
                    let (res, n, last_var, _, failed) = run(at);
                    assert_eq!((res.status, res.place, res.derived, n), ("stopped", "proof", None, 0), "{:?}, the flag up at look {}: {}", goal, at, res.line());
                    assert!(!failed);
                    // only lines in a file take variables
                    assert_eq!(last_var > toy.nv, file, "{:?}, file {}", goal, file);
                }
            }
        }
    }

    /// Four rows of `len` relaxation literals each, a chain of `len` + 1
    /// variables in which neighbours differ unless the literal between them
    /// is true. The first variables of two rows are never both true, nor the
    /// second ones, and at most two relaxation literals are true: two sets,
    /// a budget equal to the bound, and in a row no two relaxation literals
    /// are both true, 4 len (len - 1) / 2 two-literal clauses.
    fn toy_long_rows(len: usize) -> Enc {
        let mut enc = Enc::default();
        let x: Vec<Vec<_>> = (0..4).map(|_| enc.vars(len + 1)).collect();
        let b: Vec<Vec<_>> = (0..4).map(|_| enc.vars(len)).collect();
        for r in 0..4 {
            for i in 0..len {
                enc.add(&[b[r][i], x[r][i], x[r][i + 1]]);
                enc.add(&[b[r][i], -x[r][i], -x[r][i + 1]]);
            }
            for s in 0..r {
                enc.add(&[-x[r][0], -x[s][0]]);
                enc.add(&[-x[r][1], -x[s][1]]);
            }
        }
        let all: Vec<_> = b.iter().flatten().copied().collect();
        budget(&mut enc, &all, 2, Net::Totalizer);
        enc
    }

    #[test]
    fn the_clauses_for_the_search_go_over_all_together_or_not_at_all() {
        // 4,900 two-literal clauses from four rows of 50. The memory of one
        // clause is refused (a hook of the stage's list), or the stop flag
        // goes up at the look the copying takes after 4,096 clauses: the
        // stage's list is then as it was, with the clause an earlier pass put
        // there, and no line of the proof is marked as kept
        let toy = toy_long_rows(50);
        let f = formula(&toy.c);
        for goal in [Goal::Units, Goal::Patterns] {
            for file in [false, true] {
                let run = |fails_at: u64, trip_at: u64| {
                    let path = scratch_file("all-or-none");
                    let w = file.then(|| Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap());
                    let mut derived = nothing_derived(w, &f);
                    derived.clauses.push(vec![1, -1]);
                    let stop = AtomicBool::new(false);
                    let mut ticks = 0u64;
                    let short = || false;
                    let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
                    clock.trip_at = trip_at;
                    crate::structure::ADD_ALL_FAILS_AT.with(|at| at.set(fails_at));
                    let res = go(&f, &mut derived, Some(goal), &mut clock);
                    crate::structure::ADD_ALL_FAILS_AT.with(|at| at.set(0));
                    let looks = clock.polls;
                    let kept = derived.proof.as_ref().map_or(0, |w| w.core.len());
                    let failed = derived.proof.take().is_some_and(|w| w.failed);
                    let _ = std::fs::remove_file(&path);
                    assert_eq!(derived.clauses[0], vec![1, -1]);
                    (res, derived.clauses.len() - 1, derived.last_var, looks, kept, failed)
                };
                let what = format!("{:?}, file {}", goal, file);
                let (res, n, _, looks, kept, _) = run(0, 0);
                assert_eq!((res.status, res.place, res.derived), ("tight", "derived", Some(n)), "{}: {}", what, res.line());
                assert!((4900..8192).contains(&n) && looks >= 2, "{}: {} clauses, {} looks", what, n, looks);
                assert_eq!(kept, if file { n } else { 0 }, "{}: every clause is a kept line of the proof", what);
                for fails_at in [1, 2500, n as u64] {
                    let (res, n, last_var, _, kept, failed) = run(fails_at, 0);
                    assert_eq!((res.status, res.place, res.derived, n, kept), ("no-room", "proof", None, 0, 0), "{}, clause {} refused: {}", what, fails_at, res.line());
                    assert!(!failed, "{}: the proof's lines are written", what);
                    // only lines in a file take variables
                    assert_eq!(last_var > toy.nv, file, "{}", what);
                }
                // (the copying's look is the run's last)
                let (res, n, last_var, _, kept, failed) = run(0, looks);
                assert_eq!((res.status, res.place, res.derived, n, kept), ("stopped", "proof", None, 0, 0), "{}, the flag up while copying: {}", what, res.line());
                assert!(!failed);
                assert_eq!(last_var > toy.nv, file, "{}", what);
            }
        }
    }

    /// Three rows with at most one x true and nothing said of the y. The x
    /// patterns exclude each other and make one set; each y pattern is then a
    /// set of its own: four sets for three rows.
    fn toy_few_exclusions(k: usize, net: Net) -> Enc {
        let mut enc = Enc::default();
        let (x, y, b) = (enc.vars(3), enc.vars(3), enc.vars(3));
        for i in 0..3 {
            enc.add(&[b[i], x[i], y[i]]);
            enc.add(&[b[i], -x[i], -y[i]]);
            for j in 0..i {
                enc.add(&[-x[i], -x[j]]);
            }
        }
        budget(&mut enc, &b, k, net);
        enc
    }

    /// n rows, six or more; at most one x is true, and at most one of
    /// y4 .. yn; at most k relaxations. The n x patterns are one set, the
    /// patterns of y4 .. yn one, and those of y1, y2, y3 each a set of its
    /// own: five sets for n rows, a bound of n - 5. The variables: x 1..n,
    /// y n+1..2n, b 2n+1..3n.
    fn toy_lone_patterns(n: usize, k: usize, net: Net) -> Enc {
        let mut enc = Enc::default();
        let (x, y, b) = (enc.vars(n), enc.vars(n), enc.vars(n));
        for i in 0..n {
            enc.add(&[b[i], x[i], y[i]]);
            enc.add(&[b[i], -x[i], -y[i]]);
            for j in 0..i {
                enc.add(&[-x[i], -x[j]]);
                if j >= 3 {
                    enc.add(&[-y[i], -y[j]]);
                }
            }
        }
        budget(&mut enc, &b, k, net);
        enc
    }

    /// `toy_lone_patterns` of six rows with a totalizer, and one more unit
    /// clause, inside the network: "at least one of b1, b2, b3" is false, in
    /// front of every other clause (`first`) or behind them. That is a
    /// second budget, of 0, over the first three rows, whose cover needs
    /// four sets. Returns the number of variables and the clauses.
    fn toy_unit_inside_the_network(k: usize, first: bool) -> (i32, Vec<Vec<i32>>) {
        let enc = toy_lone_patterns(6, k, Net::Totalizer);
        // the one variable of the network that b1 (variable 13) alone
        // implies: its node merges b1 with the node of b2 and b3
        let inner: Vec<i32> = enc.c.iter().filter(|c| c.len() == 2 && c.contains(&-13)).flat_map(|c| c.iter().copied()).filter(|&l| l > 18).collect();
        assert_eq!(inner.len(), 1, "one clause (-b1 v) in the network");
        let mut clauses = enc.c.clone();
        clauses.insert(if first { 0 } else { clauses.len() }, vec![-inner[0]]);
        (enc.nv, clauses)
    }

    #[test]
    fn a_cover_of_more_sets_than_rows_is_no_bound() {
        // rows less sets is below zero: no bound, so the budget is neither
        // below one nor equal to one, and neither goal is tried. A budget of
        // 0 used to be taken for "equal to the bound" here; the check before
        // the claim then refused, rightly (three rows without a relaxation
        // have three true patterns, so one of four or more sets has none),
        // and the pass ended as `check-failed`
        for net in NETS {
            for k in [0usize, 1] {
                let enc = toy_few_exclusions(k, net);
                for goal in [None, Some(Goal::Units), Some(Goal::Patterns)] {
                    let (res, derived) = pass_goal(&enc.c, goal, u64::MAX, None);
                    let what = format!("{:?}, budget {}, {:?}: {}", net, k, goal, res.line());
                    assert_eq!((res.status, res.place), ("loose", "sets"), "{}", what);
                    assert_eq!((res.budget, res.rows, res.bound), (Some(k as u32), Some(3), None), "{}", what);
                    assert!(res.sets == Some(4), "{}", what);
                    assert_eq!((res.cases, res.derived, derived.clauses.len()), (None, None, 0), "{}", what);
                }
            }
        }
    }

    #[test]
    fn patterns_that_stand_alone_are_sets_of_their_own() {
        // eight rows in five sets, three of them of one pattern: a bound of
        // 3. (With a budget of 2 the budget itself excludes more: a pattern of
        // one of the rows 4 to 8 with a pattern of another leaves three rows
        // with a relaxation. Those ten patterns and the x patterns of the
        // rows 1 to 3 are one set then, and the bound is 4.)
        for net in NETS {
            let res = pass(&toy_lone_patterns(8, 2, net).c);
            assert_eq!(found(&res), want("refuted", 2, 8, 4, 4, 1), "{:?}: {}", net, res.line());
            let res = pass(&toy_lone_patterns(8, 4, net).c);
            assert_eq!(found(&res), want("loose", 4, 8, 5, 3, 1), "{:?}: {}", net, res.line());
            // equal to the budget: 16 patterns of three clauses each, eight
            // row clauses, 28 exclusions in the set of eight and 10 in the
            // set of five, one clause a set: a unit clause for each of the
            // three patterns that stand alone
            let enc = toy_lone_patterns(8, 3, net);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!(found(&res), want("tight", 3, 8, 5, 3, 1), "{:?}: {}", net, res.line());
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(48 + 8 + 38 + 5), (0, 0, 99)), "{:?}: {}", net, res.line());
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 16, "{:?}", net);
            assert_eq!(derived.clauses.iter().filter(|c| c.len() == 1).count(), 3, "{:?}", net);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Units), u64::MAX, None);
            assert_eq!((res.status, res.place, res.derived, derived.clauses.len()), ("tight", "derived", Some(0), 0), "{:?}: {}", net, res.line());
        }
    }

    #[test]
    fn a_unit_clause_inside_the_network_is_a_second_budget_without_a_bound() {
        // (found by the orchestrator's perturbed copies of the small break
        // files: a unit clause added inside the cardinality network)
        for first in [false, true] {
            for goal in [None, Some(Goal::Units), Some(Goal::Patterns)] {
                let at = format!("the unit clause {}, {:?}", if first { "first" } else { "last" }, goal);
                // a budget of 0 for the whole network: the unit clauses make
                // every b false, an x pattern then fails by itself, and
                // three sets are enough: a bound of 3, refuted. (The second
                // budget has three sets for its three rows there, a true
                // equality.)
                let (_, clauses) = toy_unit_inside_the_network(0, first);
                let (res, _) = pass_goal(&clauses, goal, u64::MAX, None);
                assert_eq!(res.budgets, Some(2), "{}: {}", at, res.line());
                assert_eq!(found(&res), want("refuted", 0, 6, 3, 3, 1), "{}: {}", at, res.line());
                // a budget of 1: five sets for the six rows, a bound of 1,
                // equal to the budget. The second budget has four sets for
                // its three rows: no bound, and whichever of the two is read
                // first, the clauses for the search are the first budget's
                let (nv, clauses) = toy_unit_inside_the_network(1, first);
                let (res, derived) = pass_goal(&clauses, goal, u64::MAX, None);
                assert_eq!(res.budgets, Some(2), "{}: {}", at, res.line());
                assert_eq!(found(&res), want("tight", 1, 6, 5, 1, 1), "{}: {}", at, res.line());
                match goal {
                    None => assert_eq!((res.place, res.cases, res.derived), ("bound", None, None), "{}: {}", at, res.line()),
                    // rows of one relaxation literal, each in its row: nothing over the formula's own variables
                    Some(Goal::Units) => assert_eq!((res.place, res.derived, derived.clauses.len()), ("derived", Some(0), 0), "{}: {}", at, res.line()),
                    _ => {
                        // twelve patterns of three clauses each, six row
                        // clauses, 15 exclusions in the set of six and 3 in
                        // the set of three, one clause a set: a unit clause
                        // for each of the three patterns that stand alone
                        assert_eq!((res.derived, kinds(nv, &derived.clauses)), (Some(36 + 6 + 18 + 5), (0, 0, 65)), "{}: {}", at, res.line());
                        assert_eq!(sound_for_the_search(nv as usize, &clauses, &derived.clauses), 12, "{}", at);
                        assert_eq!(derived.clauses.iter().filter(|c| c.len() == 1).count(), 3, "{}", at);
                    }
                }
                // a budget of 3, above the bound: neither budget has
                // anything to say, and the one read first is the one reported
                let (_, clauses) = toy_unit_inside_the_network(3, first);
                let (res, derived) = pass_goal(&clauses, goal, u64::MAX, None);
                assert_eq!(res.budgets, Some(2), "{}: {}", at, res.line());
                if first {
                    assert_eq!((res.status, res.place), ("loose", "sets"), "{}: {}", at, res.line());
                    assert_eq!((res.budget, res.rows, res.sets, res.bound), (Some(0), Some(3), Some(4), None), "{}: {}", at, res.line());
                } else {
                    assert_eq!((res.status, res.place), ("loose", "bound"), "{}: {}", at, res.line());
                    assert_eq!(found(&res), want("loose", 3, 6, 5, 1, 1), "{}: {}", at, res.line());
                }
                assert_eq!((res.cases, res.derived, derived.clauses.len()), (None, None, 0), "{}: {}", at, res.line());
            }
        }
    }

    #[test]
    fn as_many_sets_as_rows_at_a_budget_of_zero_is_equal_to_the_bound() {
        // two rows, at most one x and at most one y, no relaxation: two sets
        // for two rows, a bound of 0, and the budget is 0. Each row has one
        // of its patterns, so exactly one pattern of each set is true
        for net in NETS {
            let enc = toy_rows(2, 0, net);
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Patterns), u64::MAX, None);
            assert_eq!(found(&res), want("tight", 0, 2, 2, 0, 1), "{:?}: {}", net, res.line());
            // four patterns of three clauses each, two rows, two exclusions,
            // and for each set "one of its two patterns is true"
            assert_eq!((res.derived, kinds(enc.nv, &derived.clauses)), (Some(12 + 2 + 2 + 2), (0, 0, 18)), "{:?}", net);
            assert_eq!(sound_for_the_search(enc.nv as usize, &enc.c, &derived.clauses), 4, "{:?}", net);
            // over the formula's own variables: no input outside the rows, no row with two
            let (res, derived) = pass_goal(&enc.c, Some(Goal::Units), u64::MAX, None);
            assert_eq!((res.status, res.derived, derived.clauses.len()), ("tight", Some(0), 0), "{:?}", net);
        }
    }

    // -- pieces --------------------------------------------------------------

    #[test]
    fn the_candidate_table_finds_the_two_clauses() {
        // (l a b) and (l -a -b) leave the entry at 2; anything else does not
        let mut e = 0u32;
        sketch(&mut e, 5, -9);
        assert_ne!(e, 2);
        sketch(&mut e, -5, 9);
        assert_eq!(e, 2);
        sketch(&mut e, 7, 8);
        assert_ne!(e, 2, "a third clause");
        let mut e = 0u32;
        sketch(&mut e, 5, 9);
        sketch(&mut e, -5, 9);
        assert_ne!(e, 2, "the two clauses of an implication");
        let mut e = 0u32;
        sketch(&mut e, 5, 9);
        sketch(&mut e, 5, 9);
        assert_ne!(e, 2, "the same clause twice");
        for round in 0..4 {
            let mut e = 0u32;
            for _ in 0..(round + 3) {
                sketch(&mut e, 3, 4);
                sketch(&mut e, -3, -4);
            }
            assert_ne!(e, 2, "the count stays at three or more");
        }
    }

    #[test]
    fn the_line_names_how_far_the_pass_came() {
        let res = pass(&toy_rows(4, 1, Net::Totalizer).c);
        assert_eq!(
            res.line(),
            format!("c structrelax status=refuted units=1 ternary=11 candidates=4 walked=1 budgets=1 inputs=4 heads=5 nodes=3 chains=4 floor=1 budget=1 split=1 rows=4 sets=1 bound=3 probes=32 cases=9 proof_lines=0 work={}", res.work)
        );
        let res = pass(&[vec![1, 2], vec![3]]);
        assert_eq!(res.line(), "c structrelax status=none where=ternary units=1 ternary=0 work=0");
    }

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: a refutation asks for the room of the empty clause and
        // its kept line before its first line; a "no" ends the pass as
        // no-room, with nothing in the proof, nothing handed over and no
        // variable of the proof taken
        use crate::structure::RefuseRoomFor;
        let path = scratch_file("no-room-for-the-empty-clause");
        let toy = toy_rows(4, 1, Net::Totalizer);
        for proof in [false, true] {
            let w = proof.then(|| Writer::create(path.to_str().unwrap(), toy.c.len() as u64).unwrap());
            let refuse = RefuseRoomFor::from(1);
            let (res, mut derived) = pass_units(&toy.c, u64::MAX, w);
            assert_eq!(refuse.asked(), 1);
            drop(refuse);
            assert_eq!(res.status, "no-room", "{}", res.line());
            assert!(!derived.refuted && derived.clauses.is_empty());
            assert_eq!(derived.last_var, toy.nv, "no variable of the proof is taken");
            if let Some(w) = derived.proof.take() {
                assert!(!w.refuted && w.core.is_empty());
                drop(w);
                assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "only the stage's heading");
            }
        }
        // with the room there, refuted as before
        assert_eq!(pass(&toy.c).status, "refuted");
        let _ = std::fs::remove_file(&path);
    }
}
