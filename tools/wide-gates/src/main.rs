//! wide-gates: gates over more than six variables, written as relations.
//!
//! A gate with several inputs and several outputs can be written as a
//! relation: over the gate's k variables, one clause of k literals for
//! every value combination that is not a row of its table.  A gate with 6
//! inputs and 6 outputs is then 4,032 clauses of 12 literals.  Unit
//! propagation sees nothing of such a gate until 11 of its 12 variables have
//! a value.  The solver's input enumeration (solver/13-kissat-rs,
//! src/structenum.rs) reads gates from the clauses over at most six
//! variables and says "no gates" on such a file.
//!
//! This tool measures, before any solver code (bead SAT-playground-d96.31.8):
//!
//! 1. On which formulas a group of full-length clauses over one set of 7 to
//!    16 variables occurs at all, with enough clauses that some variable can
//!    be a function of the others (a group over k variables needs 2^(k-1)
//!    different clauses for that).
//! 2. What reading those groups costs, phase by phase, in nanoseconds.
//! 3. For a formula that is only unit clauses and such groups: the input
//!    cut, under three orders of choosing inputs.
//!
//! The reading, in the order it is done:
//!   a. a histogram of clause lengths; a length k is looked at only when
//!      the formula has 2^(k-1) clauses of it;
//!   b. each clause of such a length gets a 64-bit hash of its variable set
//!      (a sum, so the order of the literals does not matter) and counts in
//!      one slot of a table; a clause whose slot holds fewer than 2^(k-1)
//!      cannot be in a group that is large enough;
//!   c. the clauses that are left, in file order, as runs of equal hash; the
//!      runs sorted by hash; the runs of one hash are a group;
//!   d. each group as a relation: 2^k bits, one for each value combination,
//!      cleared by the clause that forbids it.  A clause over another
//!      variable set (two sets with one hash) is left out.  The group is
//!      kept when some variable is determined by the others (no allowed
//!      combination stays allowed with that variable flipped).
//!
//! The cut (for a formula of unit clauses and kept groups alone): unit
//! clauses give constants.  A group's rows are cut down to those that agree
//! with the constants among its variables.  When the rows that are left
//! differ pairwise on the group's known variables, every other variable of
//! the group is a function of the known ones, and with no known variable
//! and one row left they are constants.  When nothing follows, an unknown
//! variable becomes an input.
//!
//!   wide-gates census FILE...        one line "c wide key=value ..." a file
//!   wide-gates plan FILE [--order asc|desc|near]
//!
//! What came of it (solver README, "Gates over more than six variables in
//! the input enumeration"): the look (a to d) is in the solver as
//! `structenum::look`, option `structenumwide`.  The cut here is the first
//! version, kept as it was measured: it turns a group's other variables
//! into constants only when one row is left.  The solver's cut also takes a
//! variable on which the rows that are left agree as a constant, so it can
//! need fewer inputs than this tool prints (on the thirteen random-gate
//! circuits of the 2024 and 2025 tracks for which the solver plans a cut
//! the two give the same number; the other four have more than 34).
//! Choosing inputs by descending variable number or by the group nearest
//! to a function (`desc`, `near`) gave more than 64 inputs on each of those
//! seventeen; the solver chooses by ascending number, as it does for small
//! gates.
//!
//! FILE is DIMACS, plain or .xz.  The 2026 suite is never read.

use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::process::{Command, Stdio};
use std::time::Instant;

const WIDE_MIN: usize = 7;
const WIDE_MAX: usize = 16;

struct Formula {
    nv: usize,
    lits: Vec<i32>,
    start: Vec<u32>,
}

impl Formula {
    fn len(&self) -> usize {
        self.start.len() - 1
    }
    fn clause(&self, i: usize) -> &[i32] {
        &self.lits[self.start[i] as usize..self.start[i + 1] as usize]
    }
}

fn read_cnf(path: &str) -> Result<Formula, String> {
    // the holdout is told by where the file really is, so a link into it counts
    let real = std::fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
    if real.components().any(|c| c.as_os_str() == "sat-comp-2026") {
        return Err("the 2026 suite is held out and is never read".into());
    }
    let mut child = None;
    let reader: Box<dyn Read> = if path.ends_with(".xz") {
        let mut c = Command::new("xz").arg("-dc").arg(path).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().map_err(|e| format!("xz: {e}"))?;
        let out = c.stdout.take().unwrap();
        child = Some(c);
        Box::new(out)
    } else {
        Box::new(File::open(path).map_err(|e| format!("{path}: {e}"))?)
    };
    let parsed = parse_dimacs(BufReader::with_capacity(1 << 20, reader));
    if let Some(mut c) = child {
        if parsed.is_err() {
            let _ = c.kill();
        }
        let st = c.wait().map_err(|e| format!("xz: {e}"))?;
        if parsed.is_ok() && !st.success() {
            return Err(format!("{path}: xz failed ({st})"));
        }
    }
    parsed
}

fn parse_dimacs<R: BufRead>(mut rd: R) -> Result<Formula, String> {
    let mut nv = 0usize;
    let mut lits: Vec<i32> = Vec::new();
    let mut start: Vec<u32> = vec![0];
    let mut cur: Vec<i32> = Vec::new();
    let mut line = Vec::new();
    loop {
        line.clear();
        let n = rd.read_until(b'\n', &mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        let first = line.iter().copied().find(|c| !c.is_ascii_whitespace());
        match first {
            None | Some(b'c') | Some(b'%') => continue,
            Some(b'p') => {
                let text = String::from_utf8_lossy(&line);
                let mut it = text.split_whitespace().skip(2);
                nv = it.next().and_then(|t| t.parse().ok()).ok_or("bad p line")?;
                continue;
            }
            _ => {}
        }
        let mut i = 0;
        while i < line.len() {
            while i < line.len() && line[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= line.len() {
                break;
            }
            let negative = line[i] == b'-';
            if negative {
                i += 1;
            }
            let mut x: i64 = 0;
            let from = i;
            while i < line.len() && line[i].is_ascii_digit() {
                x = x * 10 + (line[i] - b'0') as i64;
                i += 1;
            }
            if i == from {
                return Err("bad literal".into());
            }
            if x == 0 {
                // as the solver's structure pass holds it: literals once, a
                // tautology as an empty slot
                cur.sort_unstable_by_key(|l: &i32| (l.unsigned_abs(), *l));
                cur.dedup();
                let taut = cur.windows(2).any(|w| w[0] == -w[1]);
                if !taut {
                    lits.extend_from_slice(&cur);
                }
                start.push(lits.len() as u32);
                cur.clear();
            } else {
                let l = if negative { -(x as i32) } else { x as i32 };
                nv = nv.max(x as usize);
                cur.push(l);
            }
        }
    }
    Ok(Formula { nv, lits, start })
}

#[inline]
fn mix(v: u32) -> u64 {
    // splitmix64's finalizer
    let mut z = (v as u64).wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// A group of full-length clauses over one variable set, as a relation.
struct Group {
    /// The variables, in the order of the group's first clause.
    vars: Vec<u32>,
    /// The allowed value combinations: bit j of a row is the value of vars[j].
    rows: Vec<u16>,
    /// Bit j: vars[j] is determined by the others.
    determined: u16,
    clauses: u32,
}

#[derive(Default)]
struct ScanStats {
    by_len: [u64; WIDE_MAX + 2],
    scanned: u64,
    passing: u64,
    runs: u64,
    groups_seen: u64,
    short: u64,
    undetermined: u64,
    mismatched: u64,
    slow: u64,
    t_hist: u128,
    t_hash: u128,
    t_runs: u128,
    t_sort: u128,
    t_table: u128,
}

fn scan(f: &Formula, st: &mut ScanStats) -> Vec<Group> {
    let m = f.len();
    let t0 = Instant::now();
    for i in 0..m {
        let k = (f.start[i + 1] - f.start[i]) as usize;
        st.by_len[k.min(WIDE_MAX + 1)] += 1;
    }
    st.t_hist = t0.elapsed().as_nanos();
    let mut wanted = [false; WIDE_MAX + 1];
    let mut count = 0u64;
    for k in WIDE_MIN..=WIDE_MAX {
        if st.by_len[k] >= 1u64 << (k - 1) {
            wanted[k] = true;
            count += st.by_len[k];
        }
    }
    if count == 0 {
        return Vec::new();
    }
    // b. the hashes and the slots
    let t1 = Instant::now();
    // (at most a megabyte of slots, so that the table stays in the cache:
    // with ten million clauses a slot then holds 19 on average, and 64 by
    // chance in none)
    let size = ((2 * count).next_power_of_two() as usize).clamp(1 << 10, 1 << 19);
    let shift = 64 - size.trailing_zeros();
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
            h = h.wrapping_add(mix(l.unsigned_abs()));
        }
        let sl = &mut slot[(h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize];
        *sl = sl.saturating_add(1);
        hashes.push(h);
        index.push(i as u32);
    }
    st.scanned = count;
    st.t_hash = t1.elapsed().as_nanos();
    // c. the clauses whose slot is full enough, as runs of equal hash
    let t2 = Instant::now();
    let mut cand: Vec<u32> = Vec::new();
    let mut runs: Vec<(u64, u32, u32)> = Vec::new();
    for j in 0..hashes.len() {
        let h = hashes[j];
        let i = index[j] as usize;
        let k = (f.start[i + 1] - f.start[i]) as usize;
        if (slot[(h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize] as u64) < 1u64 << (k - 1) {
            continue;
        }
        match runs.last_mut() {
            Some(r) if r.0 == h => r.2 += 1,
            _ => runs.push((h, cand.len() as u32, 1)),
        }
        cand.push(i as u32);
    }
    st.passing = cand.len() as u64;
    st.runs = runs.len() as u64;
    st.t_runs = t2.elapsed().as_nanos();
    drop(hashes);
    drop(index);
    drop(slot);
    let t3 = Instant::now();
    runs.sort_unstable();
    st.t_sort = t3.elapsed().as_nanos();
    // d. each group as a relation
    let t4 = Instant::now();
    let mut groups: Vec<Group> = Vec::new();
    let mut forb: Vec<u64> = vec![0; 1 << (WIDE_MAX - 6)];
    let mut a = 0;
    while a < runs.len() {
        let mut b = a;
        let mut total = 0u64;
        while b < runs.len() && runs[b].0 == runs[a].0 {
            total += runs[b].2 as u64;
            b += 1;
        }
        let first = f.clause(cand[runs[a].1 as usize] as usize);
        let k = first.len();
        if total >= 1u64 << (k - 1) {
            st.groups_seen += 1;
            let gvars: Vec<u32> = first.iter().map(|l| l.unsigned_abs()).collect();
            let words = 1usize << (k - 6);
            for w in forb[..words].iter_mut() {
                *w = 0;
            }
            let mut nforb = 0u32;
            let full = (1u32 << k) - 1;
            for r in &runs[a..b] {
                for &ci in &cand[r.1 as usize..(r.1 + r.2) as usize] {
                    let c = f.clause(ci as usize);
                    if c.len() != k {
                        st.mismatched += 1;
                        continue;
                    }
                    let mut row = 0u32;
                    let mut same = true;
                    for j in 0..k {
                        if c[j].unsigned_abs() != gvars[j] {
                            same = false;
                            break;
                        }
                        row |= ((c[j] < 0) as u32) << j;
                    }
                    if !same {
                        st.slow += 1;
                        let mut seen = 0u32;
                        row = 0;
                        let mut ok = true;
                        for &l in c {
                            match gvars.iter().position(|&v| v == l.unsigned_abs()) {
                                Some(p) => {
                                    seen |= 1 << p;
                                    row |= ((l < 0) as u32) << p;
                                }
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok || seen != full {
                            st.mismatched += 1;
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
            if (nforb as u64) < 1u64 << (k - 1) {
                st.short += 1;
            } else {
                let mut rows: Vec<u16> = Vec::with_capacity((1usize << k) - nforb as usize);
                for r in 0..(1u32 << k) {
                    if forb[(r >> 6) as usize] >> (r & 63) & 1 == 0 {
                        rows.push(r as u16);
                    }
                }
                let mut determined = 0u16;
                for j in 0..k {
                    let bit = 1u32 << j;
                    let both = rows.iter().any(|&r| {
                        let o = r as u32 ^ bit;
                        forb[(o >> 6) as usize] >> (o & 63) & 1 == 0
                    });
                    if !both && !rows.is_empty() {
                        determined |= 1 << j;
                    }
                }
                if determined == 0 {
                    st.undetermined += 1;
                } else {
                    groups.push(Group { vars: gvars, rows, determined, clauses: total as u32 });
                }
            }
        }
        a = b;
    }
    st.t_table = t4.elapsed().as_nanos();
    groups
}

/// Is there a set of `nin` variables on which the rows take every value
/// exactly once (a table gate read as inputs to outputs)? How many such
/// sets, up to `cap`.
fn table_readings(g: &Group, cap: usize) -> usize {
    let k = g.vars.len();
    let n = g.rows.len();
    if n == 0 || n & (n - 1) != 0 {
        return 0;
    }
    let nin = n.trailing_zeros() as usize;
    let mut found = 0;
    let mut seen: Vec<bool> = vec![false; n];
    // every subset of nin positions
    let mut mask: u32 = (1u32 << nin) - 1;
    let limit = 1u32 << k;
    let mut tried = 0u64;
    while mask < limit {
        tried += 1;
        if tried > 20_000 {
            break;
        }
        for s in seen.iter_mut() {
            *s = false;
        }
        let mut ok = true;
        for &r in &g.rows {
            // gather the bits of r at the mask's positions
            let mut key = 0usize;
            let mut q = 0;
            let mut mm = mask;
            while mm != 0 {
                let p = mm.trailing_zeros();
                key |= ((r as usize >> p) & 1) << q;
                q += 1;
                mm &= mm - 1;
            }
            if seen[key] {
                ok = false;
                break;
            }
            seen[key] = true;
        }
        if ok {
            found += 1;
            if found >= cap {
                break;
            }
        }
        if mask == 0 {
            break;
        }
        // the next mask with the same number of bits
        let c = mask & mask.wrapping_neg();
        let r = mask + c;
        mask = (((r ^ mask) >> 2) / c) | r;
    }
    found
}

// ---------------------------------------------------------------- the cut

struct Wide {
    vars: Vec<u32>,
    rows: Vec<u16>,
    known: u16,
    konst: u16,
    fired: bool,
}

#[derive(Default, Debug)]
struct PlanStats {
    inputs: u32,
    constants: u32,
    functions: u32,
    checks: u32,
    vacuous: u32,
    /// Word operations of one pass over the operations (the estimate of the
    /// solver's evaluation: a minterm a row).
    ops: u64,
    key_sum: u64,
    row_sum: u64,
    work: u64,
}

/// The cheaper of two ways to evaluate a function with `nk` key variables,
/// `rows` rows and `bits` output bits set over all rows: a minterm a row
/// (nk ANDs), or the minterms of the two halves of the key first.
fn op_cost(nk: u32, rows: u64, bits: u64) -> u64 {
    let direct = rows * (nk as u64 + 1) + bits;
    let a = nk / 2;
    let b = nk - a;
    let split = (2u64 << a) + (2u64 << b) + 2 * rows + bits;
    direct.min(split) + 1
}

fn injective(rows: &[u16], mask: u16, scratch: &mut Vec<u16>) -> bool {
    scratch.clear();
    scratch.extend(rows.iter().map(|&r| r & mask));
    scratch.sort_unstable();
    scratch.windows(2).all(|w| w[0] != w[1])
}

fn plan(nv: usize, unit: &[i8], used: &[bool], groups: &[Group], order: &str, max_inputs: u32) -> Result<PlanStats, &'static str> {
    let mut st = PlanStats::default();
    let mut wide: Vec<Wide> = groups.iter().map(|g| Wide { vars: g.vars.clone(), rows: g.rows.clone(), known: 0, konst: 0, fired: false }).collect();
    let mut of_var: Vec<Vec<(u32, u8)>> = vec![Vec::new(); nv + 1];
    for (gi, g) in wide.iter().enumerate() {
        for (j, &v) in g.vars.iter().enumerate() {
            of_var[v as usize].push((gi as u32, j as u8));
        }
    }
    let mut known: Vec<bool> = vec![false; nv + 1];
    let mut konst: Vec<i8> = vec![0; nv + 1];
    let mut stack: Vec<u32> = Vec::new();
    let mut scratch: Vec<u16> = Vec::new();
    for v in 1..=nv {
        if unit[v] != 0 {
            known[v] = true;
            konst[v] = unit[v];
            st.constants += 1;
            stack.push(v as u32);
        }
    }
    macro_rules! close {
        () => {{
            while let Some(v) = stack.pop() {
                for k in 0..of_var[v as usize].len() {
                    let (gi, pos) = of_var[v as usize][k];
                    let g = &mut wide[gi as usize];
                    let bit = 1u16 << pos;
                    if konst[v as usize] != 0 {
                        let want = (konst[v as usize] > 0) as u16;
                        st.work += g.rows.len() as u64;
                        g.rows.retain(|&r| (r >> pos) & 1 == want);
                        g.konst |= bit;
                    } else {
                        g.known |= bit;
                    }
                    if g.fired {
                        // a constant that came after the group fired: its
                        // rows no longer matter
                        continue;
                    }
                    if g.rows.is_empty() {
                        return Err("no-rows");
                    }
                    let nk = g.known.count_ones();
                    if nk < 16 && (1usize << nk) < g.rows.len() {
                        continue;
                    }
                    st.work += 2 * g.rows.len() as u64 + 8;
                    if !injective(&g.rows, g.known, &mut scratch) {
                        continue;
                    }
                    g.fired = true;
                    // a smaller key: drop a known variable while the rows
                    // still differ on the rest
                    let mut key = g.known;
                    for j in (0..g.vars.len()).rev() {
                        let b = 1u16 << j;
                        if key & b != 0 && (1usize << (key.count_ones() - 1)) >= g.rows.len() {
                            st.work += 2 * g.rows.len() as u64;
                            if injective(&g.rows, key & !b, &mut scratch) {
                                key &= !b;
                            }
                        }
                    }
                    let nk = key.count_ones();
                    let all = ((1u32 << g.vars.len()) - 1) as u16;
                    let out = all & !(g.known | g.konst);
                    if nk == 0 {
                        // one row: constants
                        let row = g.rows[0];
                        let vars = g.vars.clone();
                        for (j, &u) in vars.iter().enumerate() {
                            if out >> j & 1 == 1 {
                                known[u as usize] = true;
                                konst[u as usize] = if row >> j & 1 == 1 { 1 } else { -1 };
                                st.constants += 1;
                                stack.push(u);
                            }
                        }
                        continue;
                    }
                    let rows = g.rows.len() as u64;
                    // the known variables outside the key are checked like outputs
                    let checked = g.known & !key;
                    let bits: u64 = g.rows.iter().map(|&r| (r & (out | checked)).count_ones() as u64).sum();
                    if out == 0 && checked == 0 && rows == 1u64 << nk {
                        st.vacuous += 1;
                        continue;
                    }
                    st.ops += op_cost(nk, rows, bits);
                    st.key_sum += nk as u64;
                    st.row_sum += rows;
                    if out == 0 {
                        st.checks += 1;
                    } else {
                        st.functions += 1;
                    }
                    let vars = g.vars.clone();
                    for (j, &u) in vars.iter().enumerate() {
                        if out >> j & 1 == 1 {
                            known[u as usize] = true;
                            stack.push(u);
                        }
                    }
                }
            }
        }};
    }
    close!();
    loop {
        // the next input
        let pick: Option<u32> = match order {
            "asc" => (1..=nv).find(|&v| used[v] && !known[v]).map(|v| v as u32),
            "desc" => (1..=nv).rev().find(|&v| used[v] && !known[v]).map(|v| v as u32),
            _ => {
                // the group that needs the fewest more known variables, and
                // in it the unknown variable that tells the most rows apart
                let mut best: Option<(u32, usize, usize)> = None;
                for (gi, g) in wide.iter().enumerate() {
                    if g.fired {
                        continue;
                    }
                    st.work += 1;
                    let need = (usize::BITS - (g.rows.len().max(1) - 1).leading_zeros()) as u32;
                    let deficit = need.saturating_sub(g.known.count_ones()).max(1);
                    let key = (deficit, g.rows.len(), gi);
                    if best.map_or(true, |b| key < b) {
                        best = Some(key);
                    }
                }
                match best {
                    None => (1..=nv).find(|&v| used[v] && !known[v]).map(|v| v as u32),
                    Some((_, _, gi)) => {
                        let g = &wide[gi];
                        let all = ((1u32 << g.vars.len()) - 1) as u16;
                        let unknown = all & !(g.known | g.konst);
                        let mut bestv: Option<(usize, u32)> = None;
                        for j in 0..g.vars.len() {
                            if unknown >> j & 1 == 0 {
                                continue;
                            }
                            st.work += 2 * g.rows.len() as u64;
                            scratch.clear();
                            scratch.extend(g.rows.iter().map(|&r| r & (g.known | 1 << j)));
                            scratch.sort_unstable();
                            scratch.dedup();
                            let d = scratch.len();
                            if bestv.map_or(true, |(bd, bv)| d > bd || (d == bd && g.vars[j] < bv)) {
                                bestv = Some((d, g.vars[j]));
                            }
                        }
                        bestv.map(|(_, v)| v)
                    }
                }
            }
        };
        let Some(v) = pick else { break };
        if st.inputs >= max_inputs {
            return Err("too-many-inputs");
        }
        st.inputs += 1;
        known[v as usize] = true;
        stack.push(v);
        close!();
    }
    Ok(st)
}

fn name_of(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

fn census(path: &str) {
    let t = Instant::now();
    let f = match read_cnf(path) {
        Ok(f) => f,
        Err(e) => {
            println!("c wide file={} error={}", name_of(path), e.replace(' ', "_"));
            return;
        }
    };
    let parse_ms = t.elapsed().as_millis();
    let mut st = ScanStats::default();
    let groups = scan(&f, &mut st);
    let by_len: Vec<String> = (WIDE_MIN..=WIDE_MAX).filter(|&k| st.by_len[k] > 0).map(|k| format!("{}:{}", k, st.by_len[k])).collect();
    let mut line = format!(
        "c wide file={} vars={} clauses={} lits={} by_len={} longer={} scanned={} passing={} runs={} groups_seen={} short={} undetermined={} kept={} mismatched={} slow={} parse_ms={} hist_us={} hash_us={} runs_us={} sort_us={} table_us={}",
        name_of(path),
        f.nv,
        f.len(),
        f.lits.len(),
        if by_len.is_empty() { "-".to_string() } else { by_len.join(",") },
        st.by_len[WIDE_MAX + 1],
        st.scanned,
        st.passing,
        st.runs,
        st.groups_seen,
        st.short,
        st.undetermined,
        groups.len(),
        st.mismatched,
        st.slow,
        parse_ms,
        st.t_hist / 1000,
        st.t_hash / 1000,
        st.t_runs / 1000,
        st.t_sort / 1000,
        st.t_table / 1000,
    );
    if !groups.is_empty() {
        // the groups by (variables, rows), and how many read as a table gate
        let mut shapes: std::collections::BTreeMap<(usize, usize), u32> = std::collections::BTreeMap::new();
        let mut tables = 0;
        let mut one_reading = 0;
        let mut in_groups = 0u64;
        for g in &groups {
            *shapes.entry((g.vars.len(), g.rows.len())).or_default() += 1;
            let n = table_readings(g, 2);
            if n >= 1 {
                tables += 1;
            }
            if n == 1 {
                one_reading += 1;
            }
            in_groups += g.clauses as u64;
        }
        let shapes: Vec<String> = shapes.iter().map(|((k, r), n)| format!("{}v{}r:{}", k, r, n)).collect();
        let det: u32 = groups.iter().map(|g| g.determined.count_ones()).sum();
        line.push_str(&format!(
            " shapes={} tables={} one_reading={} determined_vars={} group_vars={} clauses_in_groups={}",
            shapes.join(","),
            tables,
            one_reading,
            det,
            groups.iter().map(|g| g.vars.len()).sum::<usize>(),
            in_groups
        ));
        // the cut, when the formula is unit clauses and these groups alone
        let units = (0..f.len()).filter(|&i| f.clause(i).len() == 1).count() as u64;
        let empty = (0..f.len()).filter(|&i| f.clause(i).is_empty()).count() as u64;
        let other = f.len() as u64 - units - empty - in_groups;
        line.push_str(&format!(" units={} other_clauses={}", units, other));
        if other == 0 {
            let (unit, used) = units_and_used(&f);
            for order in ["asc", "desc", "near"] {
                let t = Instant::now();
                match plan(f.nv, &unit, &used, &groups, order, 64) {
                    Ok(p) => line.push_str(&format!(
                        " {}=inputs:{},constants:{},functions:{},checks:{},vacuous:{},ops:{},keys:{},rows:{},work:{},us:{}",
                        order,
                        p.inputs,
                        p.constants,
                        p.functions,
                        p.checks,
                        p.vacuous,
                        p.ops,
                        p.key_sum,
                        p.row_sum,
                        p.work,
                        t.elapsed().as_micros()
                    )),
                    Err(why) => line.push_str(&format!(" {}={}", order, why)),
                }
            }
        }
    }
    println!("{}", line);
}

fn units_and_used(f: &Formula) -> (Vec<i8>, Vec<bool>) {
    let mut unit: Vec<i8> = vec![0; f.nv + 1];
    let mut used: Vec<bool> = vec![false; f.nv + 1];
    for i in 0..f.len() {
        let c = f.clause(i);
        if c.len() == 1 {
            unit[c[0].unsigned_abs() as usize] = if c[0] > 0 { 1 } else { -1 };
        }
        for &l in c {
            used[l.unsigned_abs() as usize] = true;
        }
    }
    (unit, used)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: wide-gates census FILE...   |   wide-gates plan FILE [--order asc|desc|near]");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "census" => {
            for path in &args[2..] {
                census(path);
            }
        }
        "plan" => {
            let f = read_cnf(&args[2]).unwrap_or_else(|e| {
                eprintln!("{}", e);
                std::process::exit(1)
            });
            let order = args.iter().position(|a| a == "--order").map(|i| args[i + 1].as_str()).unwrap_or("asc");
            let mut st = ScanStats::default();
            let groups = scan(&f, &mut st);
            let (unit, used) = units_and_used(&f);
            println!("{:?}", plan(f.nv, &unit, &used, &groups, order, 64));
        }
        _ => {
            eprintln!("unknown command {}", args[1]);
            std::process::exit(2);
        }
    }
}
