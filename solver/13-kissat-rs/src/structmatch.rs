//! Not in kissat. The matching pass (solver README, "The matching pass";
//! `--structmatch=1`, off by default; bead SAT-playground-d96.24).
//!
//! Guests are to be seated, each on a chair from their own list, one guest a
//! chair. When some group of guests has lists that together name fewer
//! chairs than the group has guests, there is no seating, and nobody has to
//! try one: add the group's wishes and its chairs up. Clause learning, which
//! reads one clause at a time, does not get there (the 2023 track's interval
//! matching formulas: none of the 13 the count engine misses in 1,800 s).
//!
//! The count engine can add such a group up, but it is handed its rows in
//! the partial grids its reader finds, and on those formulas no grid holds
//! the whole group (README, "Interval matching: why 7 fall and 13 do not").
//! This pass takes every row of the formula at once and tests one matching,
//! before the search.
//!
//! The steps, on the formula as the file has it (nothing is propagated
//! first):
//!   1. Pairs. A clause of two literals (-a v -b) says "not both a and b":
//!      a and b exclude each other.
//!   2. Rows. A clause whose every literal is excluded by something (a
//!      literal that nothing excludes could always be the true one). The
//!      rows share no literal: the shortest clause first, a clause is a row
//!      when none of its literals is in a row taken before.
//!   3. Columns. The rows' literals are split into groups whose members all
//!      exclude each other: the literal with the most partners starts a
//!      group, and it grows by a literal that every member excludes, one of
//!      a row that has no literal in the group yet before one of a row that
//!      has, and among those the one with the most partners. (A guest's own
//!      chairs may exclude each other too, "one chair a guest"; a column
//!      made of one guest's chairs would seat nobody else.) Two literals of
//!      one row may still sit in one column.
//!   4. The largest matching of rows to columns, a row to the column of one
//!      of its literals. A model makes a literal of every row true; those
//!      are different literals, and no column holds two of them. So a model
//!      matches every row, and when the largest matching leaves a row out,
//!      there is no model.
//!   5. The witness: the rows an alternating search reaches from a row left
//!      out, and their columns, which are fewer. The pass then checks the
//!      claim from the file alone, with no use of the matching: the rows
//!      are clauses that share no literal, every two literals of a column
//!      are a pair clause of the file, and the columns are fewer than the
//!      rows.
//!   6. The proof, into the stage's VeriPB stream: each column's "at most
//!      one" from its pair clauses, the sum of the rows and the columns,
//!      which reads 0 >= 1, and the empty clause.
//!
//! When the matching is not short the pass derives nothing, and the search
//! is the one without it, with the work clock higher by the pass's own work.
//!
//! Work and memory are counted as the pairing pass counts them
//! (src/structpair.rs: one clock, a charge before the work it pays for, a
//! large piece refused whole, every table asked of the memory guard before
//! it is made, a list that grows with what is found only through the
//! guard). A "no" ends every loop at once and the pass has derived nothing.

use crate::structexcl::Probed;
use crate::structpair::{grow, table, table_of, Checker, Clock, End, Table, Why};
use crate::structproof::Writer;
use crate::structure::{Derived, Formula};
use std::sync::atomic::AtomicBool;

/// A literal as a number: 2 * variable + (1 when negative).
#[inline]
fn code(l: i32) -> usize {
    2 * l.unsigned_abs() as usize + (l < 0) as usize
}

#[inline]
fn dimacs(x: u32) -> i32 {
    let v = (x >> 1) as i32;
    if x & 1 == 1 {
        -v
    } else {
        v
    }
}

/// The two literals a clause of the file says "not both" of: the clause
/// (-a v -b) gives a and b. A clause with a literal twice is none (its proof
/// constraint has a coefficient of two), nor is one with x and not x.
#[inline]
fn pair(f: &Formula, i: usize) -> Option<(usize, usize)> {
    let c = f.clause(i);
    if c.len() != 2 || f.taut[i] || f.dup[i] {
        return None;
    }
    Some((code(-c[0]), code(-c[1])))
}

/// What a sort of `n` entries is charged: a unit for every entry and
/// halving.
#[inline]
fn sort_cost(n: usize) -> u64 {
    (n as u64).saturating_mul(1 + (usize::BITS - n.leading_zeros()) as u64)
}

/// What the pass found. A field that is None is not printed: it says how far
/// the pass came.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Res {
    pub status: &'static str,
    /// for a pass that ended early: the step it ended in
    pub place: &'static str,
    pub vars: usize,
    pub clauses: usize,
    /// two-literal clauses read as "not both"
    pub pairs: Option<u64>,
    /// clauses whose every literal is excluded by something
    pub candidates: Option<usize>,
    pub rows: Option<usize>,
    pub row_literals: Option<u64>,
    pub columns: Option<usize>,
    pub largest_column: Option<usize>,
    pub matched: Option<usize>,
    /// the witness: its rows and its columns
    pub witness: Option<(usize, usize)>,
    pub proof_lines: Option<u64>,
    /// The tight sets (option `structmatchtight`, bead d96.52); all None
    /// with the option off. How the extension ended: `none` (nothing to
    /// hand), `handed`, `short` (the matching of a later round left a row
    /// out: nothing is refuted there, the extension ends), or why it ended
    /// early (`limit`, `stopped`, `no-room`, `check-failed`,
    /// `proof-failed`), and then in which step.
    pub tight: Option<&'static str>,
    pub tight_place: &'static str,
    /// rounds begun, and reads made with the alternative row choice
    pub tight_rounds: Option<usize>,
    pub tight_alt: Option<usize>,
    /// the tight sets handed over: how many, their rows, the two-literal
    /// clauses and units handed, and their proof's lines
    pub tight_sets: Option<usize>,
    pub tight_rows: Option<u64>,
    pub tight_pairs: Option<u64>,
    pub tight_units: Option<u64>,
    pub tight_lines: Option<u64>,
    /// The column clauses of the tight sets and their units (option
    /// `structmatchlift`, bead d96.134); all None with the option off. The
    /// column clauses handed (option 1), the units handed (a column's one
    /// literal of the set, or a literal that each of a column's literals of
    /// the set implies by a two-literal clause), the reads of the formula
    /// shortened by the units known, the literals fixed and the clauses
    /// shortened at the last of them, the witness of a refutation there (its
    /// rows and columns), the lines of the step's own (part of
    /// `tight_lines`), and its own work in ticks (part of `tight_work`).
    pub lift_clauses: Option<u64>,
    pub lift_units: Option<u64>,
    pub lift_reads: Option<usize>,
    pub lift_fixed: Option<usize>,
    pub lift_shortened: Option<usize>,
    pub lift_witness: Option<(usize, usize)>,
    pub lift_lines: Option<u64>,
    pub lift_work: Option<u64>,
    /// the extension's own work in ticks (part of `work`)
    pub tight_work: Option<u64>,
    /// the pass's own work in ticks: what it added to the solver's work clock
    pub work: u64,
    /// the same in the pass's units (`structpair::UNITS_PER_TICK` to a tick)
    pub units: u64,
}

impl Res {
    pub fn line(&self) -> String {
        let mut s = format!("c structmatch status={}", self.status);
        let mut add = |k: &str, v: Option<String>| {
            if let Some(v) = v {
                s.push_str(&format!(" {}={}", k, v));
            }
        };
        add("where", (!self.place.is_empty()).then(|| self.place.to_string()));
        add("vars", Some(self.vars.to_string()));
        add("clauses", Some(self.clauses.to_string()));
        add("pairs", self.pairs.map(|v| v.to_string()));
        add("candidates", self.candidates.map(|v| v.to_string()));
        add("rows", self.rows.map(|v| v.to_string()));
        add("row_literals", self.row_literals.map(|v| v.to_string()));
        add("columns", self.columns.map(|v| v.to_string()));
        add("largest_column", self.largest_column.map(|v| v.to_string()));
        add("matched", self.matched.map(|v| v.to_string()));
        add("witness_rows", self.witness.map(|v| v.0.to_string()));
        add("witness_columns", self.witness.map(|v| v.1.to_string()));
        add("proof_lines", self.proof_lines.map(|v| v.to_string()));
        add("tight", self.tight.map(|v| v.to_string()));
        add("tight_where", (!self.tight_place.is_empty()).then(|| self.tight_place.to_string()));
        add("tight_rounds", self.tight_rounds.map(|v| v.to_string()));
        add("tight_alt", self.tight_alt.map(|v| v.to_string()));
        add("tight_sets", self.tight_sets.map(|v| v.to_string()));
        add("tight_rows", self.tight_rows.map(|v| v.to_string()));
        add("tight_pairs", self.tight_pairs.map(|v| v.to_string()));
        add("tight_units", self.tight_units.map(|v| v.to_string()));
        add("tight_lines", self.tight_lines.map(|v| v.to_string()));
        add("lift_clauses", self.lift_clauses.map(|v| v.to_string()));
        add("lift_units", self.lift_units.map(|v| v.to_string()));
        add("lift_reads", self.lift_reads.map(|v| v.to_string()));
        add("lift_fixed", self.lift_fixed.map(|v| v.to_string()));
        add("lift_shortened", self.lift_shortened.map(|v| v.to_string()));
        add("lift_witness_rows", self.lift_witness.map(|v| v.0.to_string()));
        add("lift_witness_columns", self.lift_witness.map(|v| v.1.to_string()));
        add("lift_lines", self.lift_lines.map(|v| v.to_string()));
        add("lift_work", self.lift_work.map(|v| v.to_string()));
        add("tight_work", self.tight_work.map(|v| v.to_string()));
        add("work", Some(self.work.to_string()));
        s
    }
}

/// What steps 1 to 3 leave for the matching.
struct Net {
    /// The rows: clauses of the file, by index.
    rows: Table<u32>,
    /// By literal: its column + 1; 0 for a literal that is in no row, and
    /// (with the implied pairs of option `structexcl`) for a failed row
    /// literal, which is false in every model and in no column.
    col_of: Table<u32>,
    columns: usize,
    /// What a row literal excludes among the rows' literals, with the pair
    /// clause that says so (or `IMPLIED`): literal x's partners are
    /// `nbr[start[x]..start[x + 1]]`, in rising order, none twice.
    start: Table<u32>,
    nbr: Table<(u32, u32)>,
}

/// In a list of partners, for a pair that is no clause of the file but one
/// that unit propagation implies (option `structexcl`, src/structexcl.rs).
/// It sorts after every clause index, so a pair that is a clause of the file
/// too keeps the clause.
const IMPLIED: u32 = u32::MAX;

/// What steps 1 and 2 leave.
struct Rows {
    /// The rows: clauses of the file, by index.
    rows: Table<u32>,
    /// By literal: its row + 1, 0 for a literal that is in no row.
    row_of: Table<u32>,
    row_literals: u64,
    /// By literal: how many pair clauses of the file it is in.
    deg: Table<u32>,
}

/// Steps 1 to 3. None: there is nothing to match.
fn read(f: &Formula, clock: &mut Clock, res: &mut Res) -> Result<Option<Net>, End> {
    match rows(f, clock, res)? {
        Some(r) => columns(f, r, clock, res),
        None => Ok(None),
    }
}

/// Steps 1 and 2. None: there is no pair, or no row.
fn rows(f: &Formula, clock: &mut Clock, res: &mut Res) -> Result<Option<Rows>, End> {
    let n = f.len();
    let nl = 2 * (f.vars.max(0) as usize + 1);
    // the pass's numbers are 32 bits wide: clause indices, literals, places
    // in the lists (the formula's own places are, too)
    if n >= (u32::MAX / 4) as usize || nl >= (u32::MAX / 4) as usize || f.lits.len() >= (u32::MAX / 4) as usize {
        return Err(clock.end(Why::Size));
    }
    // 1: the pairs, and how many partners a literal has
    clock.step("pairs");
    clock.pay(n as u64)?;
    let mut deg: Table<u32> = table_of(clock, nl, 0)?;
    let mut pairs = 0u64;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            deg[a] += 1;
            deg[b] += 1;
            pairs += 1;
        }
    }
    res.pairs = Some(pairs);
    if pairs == 0 {
        return Ok(None);
    }
    // 2: the rows. Every literal of the file is looked at once here, in one
    // piece: a formula too large for the limit is not started on
    clock.step("rows");
    clock.pay(f.lits.len() as u64 + n as u64)?;
    let mut cand: Table<u32> = Table::new();
    for i in 0..n {
        let c = f.clause(i);
        if c.is_empty() || f.taut[i] || f.dup[i] || !c.iter().all(|&l| deg[code(l)] != 0) {
            continue;
        }
        if cand.len() == cand.capacity() {
            grow(clock, &mut cand, 1)?;
        }
        cand.push(i as u32);
    }
    res.candidates = Some(cand.len());
    if cand.is_empty() {
        return Ok(None);
    }
    // the shortest first, and the file's order among clauses of one length
    clock.pay(sort_cost(cand.len()))?;
    cand.sort_unstable_by_key(|&i| (f.clause(i as usize).len(), i));
    // by literal: its row + 1, 0 for a literal that is in no row
    let mut row_of: Table<u32> = table_of(clock, nl, 0)?;
    let mut rows: Table<u32> = Table::new();
    let mut row_literals = 0u64;
    for &i in cand.iter() {
        let c = f.clause(i as usize);
        clock.pay(c.len() as u64 + 1)?;
        if c.iter().any(|&l| row_of[code(l)] != 0) {
            continue;
        }
        if rows.len() == rows.capacity() {
            grow(clock, &mut rows, 1)?;
        }
        rows.push(i);
        for &l in c {
            row_of[code(l)] = rows.len() as u32;
        }
        row_literals += c.len() as u64;
    }
    drop(cand);
    res.rows = Some(rows.len());
    res.row_literals = Some(row_literals);
    Ok(Some(Rows { rows, row_of, row_literals, deg }))
}

/// Step 3: the columns, from the pair clauses of the file.
fn columns(f: &Formula, r: Rows, clock: &mut Clock, res: &mut Res) -> Result<Option<Net>, End> {
    let n = f.len();
    let nl = 2 * (f.vars.max(0) as usize + 1);
    let Rows { rows, row_of, row_literals, deg } = r;
    // 3: the columns. First what the rows' literals exclude among themselves
    clock.step("columns");
    clock.pay(n as u64 + 2 * nl as u64)?;
    // (the places are counted two entries up, so that filling the lists
    // leaves `start[x]` at the head of x's list)
    let mut start: Table<u32> = table_of(clock, nl + 2, 0)?;
    let mut edges = 0usize;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            if row_of[a] != 0 && row_of[b] != 0 {
                start[a + 2] += 1;
                start[b + 2] += 1;
                edges += 1;
            }
        }
    }
    if edges == 0 {
        // every literal is a column of its own, and every row has one
        return Ok(None);
    }
    for x in 2..nl + 2 {
        start[x] += start[x - 1];
    }
    clock.pay(n as u64)?;
    let mut nbr: Table<(u32, u32)> = table_of(clock, 2 * edges, (0, 0))?;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            if row_of[a] != 0 && row_of[b] != 0 {
                nbr[start[a + 1] as usize] = (b as u32, i as u32);
                start[a + 1] += 1;
                nbr[start[b + 1] as usize] = (a as u32, i as u32);
                start[b + 1] += 1;
            }
        }
    }
    // each list in rising order, a partner once (with its first clause)
    let mut kept = 0usize;
    let mut most = 0usize;
    for x in 0..nl {
        let (s, e) = (start[x] as usize, start[x + 1] as usize);
        start[x] = kept as u32;
        if e > s {
            clock.pay(sort_cost(e - s))?;
            nbr[s..e].sort_unstable();
            let mut last = u32::MAX;
            for k in s..e {
                let entry = nbr[k];
                if entry.0 != last {
                    nbr[kept] = entry;
                    kept += 1;
                    last = entry.0;
                }
            }
        }
        most = most.max(kept - start[x] as usize);
    }
    start[nl] = kept as u32;
    nbr.truncate(kept);
    let (col_of, columns, largest) = cover(f, &rows, &row_of, row_literals, deg, &start, &nbr, most, None, clock)?;
    res.columns = Some(columns);
    res.largest_column = Some(largest);
    Ok(Some(Net { rows, col_of, columns, start, nbr }))
}

/// The columns of step 3: the rows' literals, the one with the most partners
/// first; one that has no column yet starts one, and the column grows by a
/// literal that every member excludes. `deg` is a table by literal that the
/// cover may write (it becomes a literal's place in that order). A literal
/// that `failed` marks gets no column. Returns, by literal, its column + 1,
/// the number of columns and the size of the largest.
#[allow(clippy::too_many_arguments)]
fn cover(f: &Formula, rows: &[u32], row_of: &[u32], row_literals: u64, deg: Table<u32>, start: &[u32], nbr: &[(u32, u32)], most: usize, failed: Option<&[bool]>, clock: &mut Clock) -> Result<(Table<u32>, usize, usize), End> {
    let nl = row_of.len();
    // the rows' literals, the one with the most partners first
    let mut order: Table<u32> = table(clock, row_literals as usize)?;
    clock.pay(sort_cost(row_literals as usize) + 3 * row_literals)?;
    for &i in rows.iter() {
        for &l in f.clause(i as usize) {
            if failed.map_or(true, |t| !t[code(l)]) {
                order.push(code(l) as u32);
            }
        }
    }
    order.sort_unstable_by_key(|&x| (std::cmp::Reverse(start[x as usize + 1] - start[x as usize]), x));
    // (the count of partners in the whole file is not needed any more: the
    // table now holds a literal's place in that order)
    let mut rank = deg;
    for (k, &x) in order.iter().enumerate() {
        rank[x as usize] = k as u32;
    }
    let mut col_of: Table<u32> = table_of(clock, nl, 0)?;
    let mut stamp: Table<u32> = table_of(clock, nl, 0)?;
    let mut open: Table<u32> = table(clock, most)?;
    // by row: the last column that took one of its literals
    let mut taken_by: Table<u32> = table_of(clock, rows.len(), 0)?;
    let mut columns = 0u32;
    let mut largest = 0usize;
    let mut round = 0u32;
    for &x in order.iter() {
        let x = x as usize;
        if col_of[x] != 0 {
            continue;
        }
        columns += 1;
        col_of[x] = columns;
        taken_by[row_of[x] as usize - 1] = columns;
        let mut size = 1usize;
        let (s, e) = (start[x] as usize, start[x + 1] as usize);
        clock.pay((e - s) as u64 + 1)?;
        open.clear();
        for &(y, _) in &nbr[s..e] {
            if col_of[y as usize] == 0 {
                open.push(y);
            }
        }
        while !open.is_empty() {
            // of those every member excludes: a literal of a row that has
            // none in this column yet before one of a row that has (a guest's
            // own chairs may exclude each other too, and a column made of
            // one guest's chairs seats nobody else); among those, the one
            // with the most partners
            clock.pay(open.len() as u64)?;
            let key = |z: u32| (taken_by[row_of[z as usize] as usize - 1] == columns, rank[z as usize]);
            let mut y = open[0];
            for &z in open.iter() {
                if key(z) < key(y) {
                    y = z;
                }
            }
            let (s, e) = (start[y as usize] as usize, start[y as usize + 1] as usize);
            clock.pay((e - s) as u64 + open.len() as u64)?;
            col_of[y as usize] = columns;
            taken_by[row_of[y as usize] as usize - 1] = columns;
            size += 1;
            round += 1;
            for &(z, _) in &nbr[s..e] {
                stamp[z as usize] = round;
            }
            // (y excludes every other member and not itself: it leaves the list)
            open.retain(|&z| stamp[z as usize] == round);
        }
        largest = largest.max(size);
    }
    Ok((col_of, columns as usize, largest))
}

const FAR: u32 = u32::MAX;

/// Step 4: the largest matching of rows to columns (Hopcroft and Karp).
/// Returns, for every column, its row + 1 (0: no row), and how many rows are
/// matched.
fn matching(f: &Formula, net: &Net, clock: &mut Clock) -> Result<(Table<u32>, usize), End> {
    let nr = net.rows.len();
    // (a literal with no column is a failed one, which no row can take: only
    // with the implied pairs of option `structexcl`)
    let column = |l: i32| (net.col_of[code(l)] as usize).checked_sub(1);
    let mut of_row: Table<u32> = table_of(clock, nr, 0)?;
    let mut of_col: Table<u32> = table_of(clock, net.columns, 0)?;
    let mut matched = 0usize;
    // to begin with every row takes the first column of its list that is free
    for r in 0..nr {
        let c = f.clause(net.rows[r] as usize);
        clock.pay(c.len() as u64 + 1)?;
        for &l in c {
            let Some(k) = column(l) else { continue };
            if of_col[k] == 0 {
                of_col[k] = r as u32 + 1;
                of_row[r] = k as u32 + 1;
                matched += 1;
                break;
            }
        }
    }
    if matched == nr {
        return Ok((of_col, matched));
    }
    let mut dist: Table<u32> = table_of(clock, nr, 0)?;
    let mut queue: Table<u32> = table(clock, nr)?;
    let mut pos: Table<u32> = table_of(clock, nr, 0)?;
    let mut via: Table<u32> = table_of(clock, nr, 0)?;
    let mut path: Table<u32> = table(clock, nr)?;
    loop {
        // the rows by how far they are from a row without a column, going
        // to a column along any literal and on to the row that has it
        clock.pay(2 * nr as u64)?;
        queue.clear();
        for r in 0..nr {
            pos[r] = 0;
            if of_row[r] == 0 {
                dist[r] = 0;
                queue.push(r as u32);
            } else {
                dist[r] = FAR;
            }
        }
        let mut reachable = false;
        let mut head = 0usize;
        while head < queue.len() {
            let r = queue[head] as usize;
            head += 1;
            let c = f.clause(net.rows[r] as usize);
            clock.pay(c.len() as u64 + 1)?;
            for &l in c {
                let Some(k) = column(l) else { continue };
                let holder = of_col[k];
                if holder == 0 {
                    reachable = true;
                } else if dist[holder as usize - 1] == FAR {
                    dist[holder as usize - 1] = dist[r] + 1;
                    queue.push(holder - 1);
                }
            }
        }
        if !reachable {
            // no free column can be reached: the matching is the largest
            return Ok((of_col, matched));
        }
        // paths that share no row, each one step farther at every row
        let mut grew = 0usize;
        for root in 0..nr {
            if of_row[root] != 0 {
                continue;
            }
            path.clear();
            path.push(root as u32);
            while let Some(&top) = path.last() {
                let r = top as usize;
                let c = f.clause(net.rows[r] as usize);
                let mut free = false;
                let mut down = None;
                while (pos[r] as usize) < c.len() {
                    clock.pay(1)?;
                    let k = column(c[pos[r] as usize]);
                    pos[r] += 1;
                    let Some(k) = k else { continue };
                    let holder = of_col[k];
                    if holder == 0 {
                        via[r] = k as u32;
                        free = true;
                        break;
                    }
                    if dist[holder as usize - 1] == dist[r] + 1 {
                        via[r] = k as u32;
                        down = Some(holder - 1);
                        break;
                    }
                }
                if free {
                    // every row of the path takes the column it went through
                    for &p in path.iter() {
                        let k = via[p as usize];
                        of_col[k as usize] = p + 1;
                        of_row[p as usize] = k + 1;
                        dist[p as usize] = FAR;
                    }
                    grew += 1;
                    break;
                } else if let Some(next) = down {
                    path.push(next);
                } else {
                    // nothing from here in this round
                    dist[r] = FAR;
                    path.pop();
                }
            }
        }
        matched += grew;
        if grew == 0 {
            // a free column was in reach and no path took it: that cannot
            // be. The check of step 5 turns down whatever comes of it
            return Ok((of_col, matched));
        }
    }
}

/// The witness, as the proof needs it.
struct Witness {
    /// Its rows: clauses of the file, in rising order.
    rows: Table<u32>,
    /// The rows' literals by column, a column's in rising order: column c
    /// holds `members[first[c]..first[c + 1]]`.
    members: Table<u32>,
    first: Table<u32>,
    /// The pair clauses of the columns, a column after the other, a column's
    /// in the order (0,1) (0,2) (1,2) (0,3) (1,3) (2,3) ... (`IMPLIED` for a
    /// pair that unit propagation implies)
    ids: Table<u32>,
    /// The rows' failed literals (option `structexcl` alone): each is false in
    /// every model, in no column, and stated as "not x" in the proof.
    failed: Table<u32>,
    /// The implied pairs the columns use, in the order of their `IMPLIED` in
    /// `ids`: the earlier literal of the column and the later.
    implied: Table<(u32, u32)>,
    /// The terms its proof writes: literals, line numbers and operators.
    terms: u64,
    /// The longest proof line, in characters.
    longest: usize,
}

/// Step 5: the rows an alternating search reaches from a row without a
/// column, their columns, and the check of the claim from the file alone.
/// With the implied pairs of option `structexcl`, `failed` marks the row
/// literals that are in no column: those, and the pairs of a column that are
/// no clause of the file, are listed, and `recheck` derives them again.
fn witness(f: &Formula, net: &Net, of_col: &[u32], failed: Option<&[bool]>, clock: &mut Clock) -> Result<Witness, End> {
    let nr = net.rows.len();
    let column = |l: i32| (net.col_of[code(l)] as usize).checked_sub(1);
    clock.step("witness");
    clock.pay(nr as u64 + net.columns as u64)?;
    let mut matched: Table<bool> = table_of(clock, nr, false)?;
    for &r in of_col {
        if r != 0 {
            matched[r as usize - 1] = true;
        }
    }
    let root = match (0..nr).find(|&r| !matched[r]) {
        Some(r) => r,
        None => return Err(clock.end(Why::Check)),
    };
    drop(matched);
    let mut in_rows: Table<bool> = table_of(clock, nr, false)?;
    let mut in_cols: Table<bool> = table_of(clock, net.columns, false)?;
    let mut reached: Table<u32> = table(clock, nr)?;
    in_rows[root] = true;
    reached.push(root as u32);
    let mut head = 0usize;
    let mut size = 0usize;
    while head < reached.len() {
        let r = reached[head] as usize;
        head += 1;
        let c = f.clause(net.rows[r] as usize);
        clock.pay(c.len() as u64 + 1)?;
        size += c.len();
        for &l in c {
            let Some(k) = column(l) else { continue };
            if in_cols[k] {
                continue;
            }
            in_cols[k] = true;
            let holder = of_col[k];
            if holder == 0 {
                // a free column in reach: the matching was not the largest
                return Err(clock.end(Why::Check));
            }
            if !in_rows[holder as usize - 1] {
                in_rows[holder as usize - 1] = true;
                reached.push(holder - 1);
            }
        }
    }
    drop(in_rows);
    drop(in_cols);
    // the check, from the file and the list of rows alone
    clock.step("check");
    let mut rows: Table<u32> = table(clock, reached.len())?;
    clock.pay(sort_cost(reached.len()) + 2 * reached.len() as u64 + 2 * sort_cost(size) + 2 * size as u64)?;
    for &r in reached.iter() {
        rows.push(net.rows[r as usize]);
    }
    drop(reached);
    rows.sort_unstable();
    // (a) the rows are clauses with no literal twice, and they share none;
    // a literal in no column is a failed one (option `structexcl`), listed
    let mut lits: Table<(u32, u32)> = table(clock, size)?;
    let mut fails: Table<u32> = Table::new();
    for (k, &i) in rows.iter().enumerate() {
        let i = i as usize;
        if (k > 0 && rows[k - 1] as usize == i) || f.taut[i] || f.dup[i] || f.clause(i).is_empty() {
            return Err(clock.end(Why::Check));
        }
        for &l in f.clause(i) {
            let col = net.col_of[code(l)];
            if col == 0 {
                if !failed.is_some_and(|t| t[code(l)]) {
                    return Err(clock.end(Why::Check));
                }
                if fails.len() == fails.capacity() {
                    grow(clock, &mut fails, 1)?;
                }
                fails.push(code(l) as u32);
            }
            lits.push((code(l) as u32, col));
        }
    }
    lits.sort_unstable();
    if lits.windows(2).any(|w| w[0].0 == w[1].0) {
        return Err(clock.end(Why::Check));
    }
    // (b) the columns are fewer than the rows
    lits.sort_unstable_by_key(|&(x, col)| (col, x));
    let mut members: Table<u32> = table(clock, size)?;
    let mut first: Table<u32> = table(clock, rows.len() + 1)?;
    for (k, &(x, col)) in lits.iter().enumerate() {
        if col == 0 {
            // a failed literal: in no column (they come first)
            continue;
        }
        if k == 0 || lits[k - 1].1 != col {
            if first.len() + 1 >= rows.len() {
                return Err(clock.end(Why::Check));
            }
            first.push(members.len() as u32);
        }
        members.push(x);
    }
    first.push(members.len() as u32);
    drop(lits);
    // (c) every two literals of a column are a pair clause of the file, or a
    // pair that unit propagation implies (option `structexcl`), listed
    let mut wanted = 0u64;
    // (a failed literal's "not x" is a line of two terms, and two more in the sum)
    let mut terms = rows.len() as u64 + first.len() as u64 + 8 + 4 * fails.len() as u64;
    let mut longest = rows.len() + first.len() + 4 + fails.len();
    for c in 0..first.len() - 1 {
        let k = (first[c + 1] - first[c]) as u64;
        wanted = wanted.saturating_add(k * (k - 1) / 2);
        // "at most one" of the first t + 1 from that of the first t: t pair
        // clauses, the line before, two numbers and t + 2 operators
        terms = terms.saturating_add(k.saturating_mul(k + 6));
        longest = longest.max(k as usize + 4);
    }
    if wanted >= (u32::MAX / 4) as u64 {
        return Err(clock.end(Why::Size));
    }
    let mut ids: Table<u32> = table(clock, wanted as usize)?;
    let mut implied: Table<(u32, u32)> = Table::new();
    for c in 0..first.len() - 1 {
        let m = &members[first[c] as usize..first[c + 1] as usize];
        for t in 1..m.len() {
            let (s, e) = (net.start[m[t] as usize] as usize, net.start[m[t] as usize + 1] as usize);
            // t looks into the list of m[t]'s partners, each by halving
            clock.pay((t as u64).saturating_mul(2 + (usize::BITS - (e - s).leading_zeros()) as u64))?;
            let partners = &net.nbr[s..e];
            for &other in &m[..t] {
                let i = match partners.binary_search_by_key(&other, |p| p.0) {
                    Ok(at) => partners[at].1,
                    Err(_) => return Err(clock.end(Why::Check)),
                };
                if i == IMPLIED {
                    // no clause of the file: `recheck` derives it again, and
                    // the proof states it as a line of three terms
                    if implied.len() == implied.capacity() {
                        grow(clock, &mut implied, 1)?;
                    }
                    implied.push((other, m[t]));
                    ids.push(IMPLIED);
                    terms = terms.saturating_add(3);
                    continue;
                }
                let i = i as usize;
                // the clause itself, read again: it says "not both" of these two
                match pair(f, i) {
                    Some((a, b)) if (a, b) == (other as usize, m[t] as usize) || (b, a) == (other as usize, m[t] as usize) => {}
                    _ => return Err(clock.end(Why::Check)),
                }
                ids.push(i as u32);
            }
        }
    }
    // a line number has 20 digits at the most, with an operator 23 characters
    let longest = longest.saturating_mul(24);
    Ok(Witness { rows, members, first, ids, failed: fails, implied, terms, longest })
}

/// Step 5 for option `structexcl`: every failed literal of the witness's rows
/// and every pair of its columns that is no clause of the file, derived again
/// by unit propagation over every clause of the input, as the checker of the
/// proof's `rup` lines will derive them. The propagator is the pairing
/// pass's (`structpair::Checker`), loaded here, and knows nothing of the
/// probing that found them. None: the input's units alone run into a
/// conflict at the root; Some(false): something did not follow.
fn recheck(f: &Formula, wit: &Witness, clock: &mut Clock) -> Result<Option<bool>, End> {
    clock.step("recheck");
    let mut ch = match Checker::new(f, clock)? {
        Some(ch) => ch,
        None => return Ok(None),
    };
    for &x in wit.failed.iter() {
        if !ch.fails(x)? {
            return Ok(Some(false));
        }
    }
    for &(a, b) in wit.implied.iter() {
        if !ch.excludes(b, &[a])? {
            return Ok(Some(false));
        }
    }
    Ok(Some(true))
}

/// How a step's proof names clause i of the formula the step reads. On the
/// file, clause i is constraint i + 1. On the formula that the tight sets'
/// units shortened (option `structmatchlift`, `Short`), a clause the units
/// took literals out of is the line that derived it as it is now, written
/// before (`Short::write`); every other clause is the file's.
#[derive(Clone, Copy)]
struct Names<'a> {
    /// By clause: units took literals out of it; it was asked for (a line
    /// derives it); and that line.
    short: Option<(&'a [bool], &'a [bool], &'a [u64])>,
}

impl Names<'_> {
    /// The file's own numbers.
    const FILE: Names<'static> = Names { short: None };

    #[inline]
    fn of(&self, i: usize) -> u64 {
        match self.short {
            Some((changed, asked, id)) if changed[i] => {
                debug_assert!(asked[i], "clause {} was shortened, and no line derives it", i);
                id[i]
            }
            _ => i as u64 + 1,
        }
    }
}

/// Step 6. Returns the lines written and the line number of the empty
/// clause. `line` and `sum` are buffers with room for the longest line, and
/// `rup` has room for a number for every failed literal and implied pair.
/// `names` names the clauses of the formula the witness was read on.
fn write_proof(w: &mut Writer, wit: &Witness, line: &mut String, sum: &mut String, rup: &mut Table<u64>, names: Names) -> std::io::Result<(u64, u64)> {
    use std::fmt::Write as _;
    let mut lines = 0u64;
    // first what unit propagation implies (option `structexcl` alone): "not
    // x" for a failed literal, "not both" for an implied pair
    rup.clear();
    for &x in wit.failed.iter() {
        rup.push(w.rup(&[-dimacs(x)])?);
        lines += 1;
    }
    for &(a, b) in wit.implied.iter() {
        rup.push(w.rup(&[-dimacs(a), -dimacs(b)])?);
        lines += 1;
    }
    // the constraint of a column's pair: a clause of the formula (clause i
    // of the file is constraint i + 1) or the next of the lines just written
    let mut next = wit.failed.len();
    let mut pair_id = |at: usize| -> u64 {
        if wit.ids[at] == IMPLIED {
            next += 1;
            rup[next - 1]
        } else {
            names.of(wit.ids[at] as usize)
        }
    };
    sum.clear();
    // the rows are clauses of the formula: clause i of the file is
    // constraint i + 1
    for (k, &i) in wit.rows.iter().enumerate() {
        let id = names.of(i as usize);
        let _ = if k == 0 { write!(sum, "{}", id) } else { write!(sum, " {} +", id) };
    }
    let mut at = 0usize;
    for c in 0..wit.first.len() - 1 {
        let m = &wit.members[wit.first[c] as usize..wit.first[c + 1] as usize];
        if m.len() == 1 {
            // one literal of the witness in this column: "not it" is at
            // least nothing, the axiom of the opposite literal
            let l = -dimacs(m[0]);
            let _ = write!(sum, " {}x{} +", if l < 0 { "~" } else { "" }, l.unsigned_abs());
            continue;
        }
        // at most one of the first t + 1, from the first t and the t pairs
        // of the next literal
        let mut cur = pair_id(at);
        at += 1;
        for t in 2..m.len() {
            line.clear();
            let _ = write!(line, "{} {} *", cur, t - 1);
            for _ in 0..t {
                let _ = write!(line, " {} +", pair_id(at));
                at += 1;
            }
            let _ = write!(line, " {} d", t);
            cur = w.pol(line)?;
            lines += 1;
        }
        let _ = write!(sum, " {} +", cur);
    }
    // a failed literal meets its opposite in its "not x"
    for &id in &rup[..wit.failed.len()] {
        let _ = write!(sum, " {} +", id);
    }
    // every row literal meets its opposite in its column: 0 >= rows - columns
    w.pol(sum)?;
    let id = w.rup(&[])?;
    lines += 2;
    // a line that only sits in the writer's buffer is not written yet
    w.flush()?;
    Ok((lines, id))
}

/// The pass on the formula `f`, up to the tick count `budget`. `short` says
/// whether the stop flag went up for lack of memory. Returns what it found;
/// when that is `refuted`, the empty clause is in `derived` and every line
/// of its proof is in the stage's stream.
pub fn work(f: &Formula, derived: &mut Derived, budget: u64, tight: &Tight, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> Res {
    let mut clock = Clock::new(ticks, stop, short, budget);
    go_with(f, derived, &mut clock, tight)
}

/// `work`, on a clock that is already made, with the tight sets off.
#[cfg(test)]
fn go(f: &Formula, derived: &mut Derived, clock: &mut Clock) -> Res {
    go_with(f, derived, clock, &Tight::OFF)
}

/// `work`, on a clock that is already made.
fn go_with(f: &Formula, derived: &mut Derived, clock: &mut Clock, tight: &Tight) -> Res {
    let mut res = Res { status: "none", vars: f.vars.max(0) as usize, clauses: f.len(), ..Res::default() };
    let started = std::time::Instant::now(); // for the debug report alone
    let outcome = steps(f, derived, clock, &mut res, tight);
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
    res.units = clock.work;
    if std::env::var_os("SAT_STRUCT_DEBUG").is_some() {
        // where the work went, step by step
        let mut text = String::new();
        for (i, &(name, at)) in clock.began.iter().enumerate() {
            let end = clock.began.get(i + 1).map_or(clock.work, |next| next.1);
            text.push_str(&format!(" {}={}", name, end - at));
        }
        eprintln!("structmatch: units by step:{} (of all {} units); ms {}", text, clock.work, started.elapsed().as_millis());
    }
    res
}

fn steps(f: &Formula, derived: &mut Derived, clock: &mut Clock, res: &mut Res, tight: &Tight) -> Result<(), End> {
    let net = match read(f, clock, res)? {
        Some(net) => net,
        None => return Ok(()),
    };
    clock.step("matching");
    let (of_col, matched) = matching(f, &net, clock)?;
    res.matched = Some(matched);
    if matched >= net.rows.len() {
        if tight.mode != 0 {
            // (it ends the pass in no other way than by its own line)
            extend(f, derived, clock, res, tight, net, of_col);
        }
        return Ok(());
    }
    let wit = witness(f, &net, &of_col, None, clock)?;
    drop(of_col);
    drop(net);
    let lines = prove(derived, &wit, clock)?;
    res.status = "refuted";
    res.witness = Some((wit.rows.len(), wit.first.len() - 1));
    res.proof_lines = Some(lines);
    derived.notes.push(format!(
        "matching: {} rows on {} columns, the largest matching {}; {} of the rows have {} columns between them, refuted",
        res.rows.unwrap_or(0),
        res.columns.unwrap_or(0),
        matched,
        wit.rows.len(),
        wit.first.len() - 1
    ));
    Ok(())
}

/// Step 6: the proof into the stage's stream, and the empty clause handed
/// over. Paid in one piece and its buffers made first, so that from the
/// first line on only a failed write can end it. (Paid, and the buffers made,
/// with a proof file or without one: the pass's verdict and its work are the
/// same whether a proof was asked for or not.) Returns the lines written.
fn prove(derived: &mut Derived, wit: &Witness, clock: &mut Clock) -> Result<u64, End> {
    clock.step("proof");
    clock.pay(wit.terms)?;
    let mut line = String::new();
    let mut sum = String::new();
    if crate::room::ask(2 * wit.longest as u64).is_err() || line.try_reserve_exact(wit.longest).is_err() || sum.try_reserve_exact(wit.longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    let stated = wit.failed.len() + wit.implied.len();
    let mut rup: Table<u64> = if stated == 0 { Table::new() } else { table(clock, stated)? };
    // the room for the empty clause and its kept line, before the first
    // line of the refutation (`room_for_empty` below; bead 8e2)
    if !derived.room_for(1) {
        return Err(clock.end(Why::NoRoom));
    }
    let mut lines = 0u64;
    let mut id = 0u64;
    if let Some(w) = derived.proof.as_mut() {
        if w.failed {
            return Err(clock.end(Why::Proof));
        }
        match write_proof(w, wit, &mut line, &mut sum, &mut rup, Names::FILE) {
            Ok((n, empty)) => {
                lines = n;
                id = empty;
            }
            Err(_) => {
                w.failed = true;
                return Err(clock.end(Why::Proof));
            }
        }
    }
    // the empty clause, handed over as the counting pass hands it over
    derived.add(&[], id);
    Ok(lines)
}

/// The pass as the stage calls it: `work`, and its line.
pub fn run(f: &Formula, derived: &mut Derived, budget: u64, tight: Tight, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) {
    let res = work(f, derived, budget, &tight, ticks, stop, short);
    if res.status != "refuted" && res.tight != Some("refuted") {
        // what the pass cost where it refuted nothing, for the reports
        derived.notes.push(format!("matching: nothing refuted ({}), work {}K", res.status, res.work / 1000));
    }
    println!("{}", res.line());
}

// ---------------------------------------------------------------------------
// tight sets (option structmatchtight, bead SAT-playground-d96.52)
// ---------------------------------------------------------------------------
//
// When the matching leaves no row out, some rows may still have no room to
// spare. Search from the free columns (those no row took) along alternating
// paths: from a column to every row with a literal in it, from a row to the
// column it took. Let T be the rows the search does not reach and M(T) the
// columns they took. Every literal of a row of T lies in a column of M(T): a
// literal in another column would let the search reach the row. So the |T|
// rows have their literals in |T| columns. In a model every row has a true
// literal, the rows share no literal, and a column holds at most one true
// literal; so each row of T has exactly one true literal, and each column
// of M(T) its one true literal in a row of T. Two kinds of clause follow,
// which unit propagation over the file need not find:
//   (a) "not both" of two literals of one row of T in different columns;
//   (b) "not x" for a literal x of a column of M(T) that is in no row of T.
// The toy: rows (x_i1 v x_i2 v x_i3 v x_i4) for i = 1..4 and columns
// {x_1j, .., x_4j} with their six pair clauses each. No column is free,
// every row is in T, and the 24 clauses (-x_ij v -x_ik) follow. With x_11
// and x_12 true, propagation leaves three rows with two columns each and
// stops: they are not implied by unit propagation.
//
// The proof (VeriPB, into the stage's stream), for the t rows of T, their
// literals L and the literals X of (b):
//   1. every column's "at most one", from its pair clauses (as for the
//      refutation);
//   2. E, their sum over M(T): "the not-x over L and X add up to at least
//      |L| + |X| - t"; with the axioms "x >= 0" of X added, E': "the not-l
//      over L add up to at least |L| - t";
//   3. a balanced tree over the rows of T: bottom up R(N), the sum of the
//      row clauses of N ("the l over L_N add up to at least |N|"); top down
//      G(root) = E' and G(child) = G(parent) + R(sibling), which reads "the
//      not-l over L_N add up to at least |L_N| - |N|", and at a row "at most
//      one literal of this row is true";
//   4. a clause of (a): a `rup` line with its row's G as the one hint; a
//      unit of (b): U = R(root) + E, "every not-x over X is true", and a
//      `rup` line with U as the hint;
//   5. the lines of 1 to 4 that hand nothing over, deleted.
// That is a few terms on O(t) lines where a sum for every row would write t
// times |L| terms, and the checker adds up O(|L| log t) terms.
//
// Rounds: the rows of a round that handed clauses are left out of the next,
// which reads new rows, columns and a matching. A round tries the pass's own
// row choice and, when that gives nothing to hand, the alternative choice
// (`alt_order`). A round that hands nothing with either choice ends the
// rounds: a later round reads the whole formula again, and where nothing is
// found those reads were most of the extension's cost (solver README, "A
// tight Hall set in the matching pass"); the tight-set census of 2026-12-26
// found the first new clauses of every formula of option 1 in round 1, and
// of 347 of the 354 formulas of option 2. None of this changes what the pass
// refutes: it runs only after a matching that leaves no row out, and a later
// round whose matching leaves a row out ends it with nothing refuted
// (`short`).

/// Not in kissat. What the stage asks of the tight sets (bead d96.52):
/// options `structmatchtight` (`mode`: 0 off, 1 the rounds with no free
/// column, 2 every tight set) and `structmatchtightrounds`; `ticks`, the
/// extension's own limit (`structmatchtightticks`), counted from where the
/// matching ended; and `cap`, the value the solver's work clock may reach at
/// the most (the run's own limit). `lift` is option `structmatchlift` (bead
/// d96.134: 0 off, 1 the column clauses and their units, 2 the units alone),
/// and `lift_ticks` the limit of the step's own work (`structmatchliftticks`):
/// every piece of it on a tight set, and from the first read of the
/// shortened formula on all of the tight sets' work, counted from where its
/// first piece begins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tight {
    pub mode: i32,
    pub rounds: u32,
    pub ticks: u64,
    pub cap: u64,
    pub lift: i32,
    pub lift_ticks: u64,
}

impl Tight {
    /// The extension off: the pass as it was.
    pub const OFF: Tight = Tight { mode: 0, rounds: 0, ticks: 0, cap: 0, lift: 0, lift_ticks: 0 };
}

/// Units for a term of the tight sets' proof (a literal, an id or an
/// operator, formatted and written): the double-counting pass's measured
/// number (src/structdouble.rs, `WRITE`).
const WRITE: u64 = 12;
/// The memory a clause handed to the search takes from then on (its entry
/// in the stage's list, the solver's copy, the control split's copy and the
/// file of derived clauses), and a literal of it; as src/structrelax.rs.
const HAND_CLAUSE: u64 = 192;
const HAND_LITERAL: u64 = 32;
/// Ids on one deletion line of the proof.
const DELETE_LINE: usize = 1024;

/// What the rounds of the tight sets did, for the line.
#[derive(Default)]
struct Run {
    rounds: usize,
    alt: usize,
    sets: usize,
    rows: u64,
    pairs: u64,
    units: u64,
    lines: u64,
}

/// The clauses the rounds before handed over, for the rounds after: the
/// pairs as (smaller literal code, larger), and the units' literals (codes),
/// each in rising order. A later round hands neither again, nor a pair of a
/// literal that a unit made false.
struct Seen {
    pairs: Table<(u32, u32)>,
    units: Table<u32>,
}

impl Seen {
    /// The clauses of `ts`, merged in. Paid as two sorts and a merge.
    fn add(&mut self, ts: &TightSet, clock: &mut Clock) -> Result<(), End> {
        let (np, nu) = (ts.pairs.len(), ts.units.len());
        clock.pay(sort_cost(np) + sort_cost(nu) + 2 * (self.pairs.len() + np + self.units.len() + nu) as u64 + 2)?;
        let mut fresh: Table<(u32, u32)> = ttable(clock, np)?;
        for &(_, a, b) in ts.pairs.iter() {
            fresh.push((a.min(b), a.max(b)));
        }
        fresh.sort_unstable();
        let mut pairs: Table<(u32, u32)> = ttable(clock, self.pairs.len() + np)?;
        merged(&self.pairs, &fresh, &mut pairs);
        drop(fresh);
        self.pairs = pairs;
        let mut fresh: Table<u32> = ttable(clock, nu)?;
        fresh.extend_from_slice(&ts.units);
        fresh.sort_unstable();
        let mut units: Table<u32> = ttable(clock, self.units.len() + nu)?;
        merged(&self.units, &fresh, &mut units);
        self.units = units;
        Ok(())
    }

    /// Whether the pair of literals `a`, `b` (codes) was handed over before,
    /// or one of them is false by a unit handed before.
    fn covers(&self, a: u32, b: u32) -> bool {
        (!self.pairs.is_empty() && self.pairs.binary_search(&(a.min(b), a.max(b))).is_ok())
            || (!self.units.is_empty() && (self.units.binary_search(&a).is_ok() || self.units.binary_search(&b).is_ok()))
    }

    /// The units of work `covers` takes at the most.
    fn look(&self) -> u64 {
        (bits(self.pairs.len()) + 2 * bits(self.units.len())) as u64
    }
}

/// The number of bits of `n` (0 for 0): the steps of a search by halving.
fn bits(n: usize) -> u32 {
    usize::BITS - n.leading_zeros()
}

/// Two lists in rising order, with no entry in both, into one.
fn merged<T: Copy + Ord>(a: &[T], b: &[T], out: &mut Table<T>) {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
}

#[cfg(test)]
thread_local! {
    /// For tests: the tight sets' question to the memory guard of this
    /// number, counted from 1 in the thread that set it, is answered "no"
    /// (0: never); and the questions they asked so far.
    static TIGHT_NO_AT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static TIGHT_ASKED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Before a question of the tight sets to the memory guard: in a test, the
/// answer `TIGHT_NO_AT` names is "no", and they end as `no-room`.
#[inline(always)]
fn may_ask(_clock: &mut Clock) -> Result<(), End> {
    #[cfg(test)]
    {
        let n = TIGHT_ASKED.with(|a| {
            a.set(a.get() + 1);
            a.get()
        });
        if n == TIGHT_NO_AT.with(|r| r.get()) {
            return Err(_clock.end(Why::NoRoom));
        }
    }
    Ok(())
}

/// `table`, `table_of` and `grow` of the pairing pass, for the tight sets.
fn ttable<T>(clock: &mut Clock, n: usize) -> Result<Table<T>, End> {
    may_ask(clock)?;
    table(clock, n)
}

fn ttable_of<T: Clone>(clock: &mut Clock, n: usize, value: T) -> Result<Table<T>, End> {
    may_ask(clock)?;
    table_of(clock, n, value)
}

fn tgrow<T>(clock: &mut Clock, list: &mut Vec<T>, more: usize) -> Result<(), End> {
    may_ask(clock)?;
    grow(clock, list, more)
}

/// The tight sets, once the pass's matching left no row out. How they ended
/// goes into `res.tight`. What a round handed over before stays handed: its
/// lines are in the stream and its clauses in `derived`. Nothing else of the
/// pass changes: its status stays what the matching made it.
fn extend(f: &Formula, derived: &mut Derived, clock: &mut Clock, res: &mut Res, tight: &Tight, net: Net, of_col: Table<u32>) {
    let before = clock.ticks_done();
    clock.limit_from_here(tight.ticks, tight.cap);
    let mut run = Run::default();
    // the column clauses and their units (option `structmatchlift`): what
    // the rounds keep for them; nothing is made before a tight set is found
    let mut lift = (tight.lift != 0).then(|| Lift::new(tight.lift, tight.lift_ticks, tight.cap));
    let outcome = rounds(f, derived, clock, tight, net, of_col, &mut run, lift.as_mut());
    clock.publish();
    if let Some(lift) = lift.as_mut() {
        if let Some(since) = lift.since {
            // from the first read of the shortened formula on, all of it
            lift.work += clock.work - since;
        }
        res.lift_clauses = Some(lift.clauses);
        res.lift_units = Some(lift.units);
        res.lift_reads = Some(lift.reads);
        res.lift_fixed = Some(lift.fixed);
        res.lift_shortened = Some(lift.shortened);
        res.lift_witness = lift.witness;
        res.lift_lines = Some(lift.lines);
        // in ticks, what the pass's work came to above what it would be
        // without the step's units
        res.lift_work = Some(clock.ticks_done() - clock.work.saturating_sub(lift.work) / crate::structpair::UNITS_PER_TICK);
        if lift.units > 0 || lift.clauses > 0 {
            derived.notes.push(format!(
                "matching: the tight sets' column clauses, {} handed, and {} units; {} reads of the formula shortened by them{}",
                lift.clauses,
                lift.units,
                lift.reads,
                match lift.witness {
                    Some((r, c)) => format!(", the last with {} fixed literals: {} rows on {} columns, refuted", lift.fixed, r, c),
                    None => String::new(),
                }
            ));
        }
    }
    let ended = outcome.is_err();
    res.tight = Some(match outcome {
        Ok(status) => status,
        Err(_) => match clock.over {
            Some(Why::Limit) | Some(Why::Size) | None => "limit",
            Some(Why::Stopped) => "stopped",
            Some(Why::NoRoom) => "no-room",
            Some(Why::Check) => "check-failed",
            Some(Why::Proof) => "proof-failed",
        },
    });
    if ended {
        res.tight_place = if clock.over == Some(Why::Size) { "size" } else { clock.at };
    }
    res.tight_rounds = Some(run.rounds);
    res.tight_alt = Some(run.alt);
    res.tight_sets = Some(run.sets);
    res.tight_rows = Some(run.rows);
    res.tight_pairs = Some(run.pairs);
    res.tight_units = Some(run.units);
    res.tight_lines = Some(run.lines);
    res.tight_work = Some(clock.ticks_done() - before);
    if run.sets > 0 {
        derived.notes.push(format!(
            "matching: {} tight sets with {} rows in all, {} two-literal clauses and {} units for the search",
            run.sets, run.rows, run.pairs, run.units
        ));
    }
}

/// What a read of a later round gives.
enum Again {
    /// Nothing more to read: no candidate is left.
    Done,
    /// The alternative choice took the rows of the pass's own choice.
    Declined,
    /// The rows taken (clauses of the file), and the net for the matching
    /// (None: no pair clause among their literals).
    Read(Table<u32>, Option<Net>),
}

#[allow(clippy::too_many_arguments)]
fn rounds(f: &Formula, derived: &mut Derived, clock: &mut Clock, tight: &Tight, net: Net, of_col: Table<u32>, run: &mut Run, mut lift: Option<&mut Lift>) -> Result<&'static str, End> {
    let exact = tight.mode == 1;
    clock.step("tight");
    // by clause: taken as a row by a round before, and left out of the later ones
    let mut skip: Table<bool> = ttable_of(clock, f.len(), false)?;
    let mut first = Some((net, of_col));
    let mut status = "none";
    let mut seen = Seen { pairs: Table::new(), units: Table::new() };
    // (option `structmatchlift`) once the step handed a unit of its own,
    // every later round reads the input as the units known shorten it, read
    // again when a unit was handed since
    let mut short: Option<Short> = None;
    let mut made_with = 0usize;
    for _ in 0..tight.rounds {
        run.rounds += 1;
        // (the clauses handed are kept for the rounds after, if one follows)
        let later = run.rounds < tight.rounds as usize;
        if first.is_none() {
            if let Some(lift) = lift.as_deref_mut() {
                if lift.units > 0 && lift.handed.len() > made_with {
                    if lift.since.is_none() {
                        // the reads of the shortened formula and all after
                        // them are the step's, under what is left of its limit
                        lift.since = Some(clock.work);
                        clock.room_from_here(lift.left, lift.cap);
                    }
                    clock.step("lift-read");
                    drop(short.take());
                    let mut s = shorten(f, lift, clock)?;
                    made_with = lift.handed.len();
                    if s.conflict.is_some() {
                        // the units known run into a conflict by unit
                        // propagation over the input: refuted
                        return refute_conflict(f, &mut s, derived, lift, run, clock);
                    }
                    short = Some(s);
                } else if let Some(s) = short.as_mut() {
                    // the same shortened formula: its lines of the round
                    // before were deleted
                    s.book.reset(clock)?;
                }
            }
        }
        // the formula the round reads, and what names its shortened clauses
        let (g, mut book) = match short.as_mut() {
            Some(s) => (&s.f, Some(&mut s.book)),
            None => (f, None),
        };
        // the pass's own choice: in the first round its own read and matching
        let (own, read) = match first.take() {
            Some((net, of_col)) => {
                let mut own: Table<u32> = ttable(clock, net.rows.len())?;
                clock.pay(net.rows.len() as u64)?;
                own.extend_from_slice(&net.rows);
                (own, Some((net, of_col)))
            }
            None => {
                clock.step("tight-read");
                match read_again(g, &skip, None, clock)? {
                    Again::Done | Again::Declined => return Ok(status),
                    Again::Read(own, None) => (own, None),
                    Again::Read(own, Some(net)) => {
                        let (of_col, matched) = matching(g, &net, clock)?;
                        if matched < net.rows.len() {
                            // on the formula as the file has it nothing is
                            // refuted here; on the shortened one it is
                            return match (book, lift) {
                                (Some(book), Some(lift)) => refute(f, g, book, &net, &of_col, derived, lift, run, clock),
                                _ => Ok("short"),
                            };
                        }
                        (own, Some((net, of_col)))
                    }
                }
            }
        };
        if let Some((net, of_col)) = read {
            clock.step("tight-set");
            if let Some(ts) = attempt(g, derived, &net, &of_col, exact, &seen, clock, run, lift.as_deref_mut(), book.as_deref_mut(), f)? {
                status = "handed";
                mark(&mut skip, &own, clock)?;
                if later {
                    seen.add(&ts, clock)?;
                }
                continue;
            }
        }
        // the alternative choice of rows, over the same clauses
        clock.step("tight-alt");
        if let Again::Read(alt, Some(net)) = read_again(g, &skip, Some(&own), clock)? {
            run.alt += 1;
            let (of_col, matched) = matching(g, &net, clock)?;
            if matched < net.rows.len() {
                return match (book, lift) {
                    (Some(book), Some(lift)) => refute(f, g, book, &net, &of_col, derived, lift, run, clock),
                    _ => Ok("short"),
                };
            }
            clock.step("tight-set");
            if let Some(ts) = attempt(g, derived, &net, &of_col, exact, &seen, clock, run, lift.as_deref_mut(), book.as_deref_mut(), f)? {
                status = "handed";
                mark(&mut skip, &alt, clock)?;
                if later {
                    seen.add(&ts, clock)?;
                }
                continue;
            }
        }
        // nothing to hand with either choice: the rounds end here (a later
        // round would read the formula again, and that read is what the
        // extension costs where it finds nothing)
        return Ok(status);
    }
    Ok(status)
}

/// The clauses `rows` are left out of the later rounds.
fn mark(skip: &mut [bool], rows: &[u32], clock: &mut Clock) -> Result<(), End> {
    clock.pay(rows.len() as u64 + 1)?;
    for &i in rows {
        skip[i as usize] = true;
    }
    Ok(())
}

/// Steps 1 to 3 again for the tight sets, on the clauses that `skip` does
/// not mark; with `own` (the rows of the pass's own choice over the same
/// clauses) the rows of the alternative choice. Paid and asked for as the
/// pass's own read is (the sizes were checked by that read).
fn read_again(f: &Formula, skip: &[bool], own: Option<&[u32]>, clock: &mut Clock) -> Result<Again, End> {
    let n = f.len();
    let nl = 2 * (f.vars.max(0) as usize + 1);
    // 1: how many pair clauses a literal is in
    clock.pay(n as u64)?;
    let mut deg: Table<u32> = ttable_of(clock, nl, 0)?;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            deg[a] += 1;
            deg[b] += 1;
        }
    }
    // 2: the candidates the rounds before left, the shortest first, and the
    // file's order among clauses of one length
    clock.pay(f.lits.len() as u64 + n as u64)?;
    let mut cand: Table<u32> = Table::new();
    for i in 0..n {
        let c = f.clause(i);
        if skip[i] || c.is_empty() || f.taut[i] || f.dup[i] || !c.iter().all(|&l| deg[code(l)] != 0) {
            continue;
        }
        if cand.len() == cand.capacity() {
            tgrow(clock, &mut cand, 1)?;
        }
        cand.push(i as u32);
    }
    if cand.is_empty() {
        return Ok(Again::Done);
    }
    clock.pay(sort_cost(cand.len()))?;
    cand.sort_unstable_by_key(|&i| (f.clause(i as usize).len(), i));
    if let Some(own) = own {
        let order = alt_order(f, &cand, nl, clock)?;
        if same_rows(&order, own, clock)? {
            return Ok(Again::Declined);
        }
        cand = order;
    }
    // the rows, as `rows` takes them: a candidate none of whose literals is
    // in a row taken before
    let mut row_of: Table<u32> = ttable_of(clock, nl, 0)?;
    let mut rows: Table<u32> = Table::new();
    let mut row_literals = 0u64;
    for &i in cand.iter() {
        let c = f.clause(i as usize);
        clock.pay(c.len() as u64 + 1)?;
        if c.iter().any(|&l| row_of[code(l)] != 0) {
            continue;
        }
        if rows.len() == rows.capacity() {
            tgrow(clock, &mut rows, 1)?;
        }
        rows.push(i);
        for &l in c {
            row_of[code(l)] = rows.len() as u32;
        }
        row_literals += c.len() as u64;
    }
    drop(cand);
    let mut chosen: Table<u32> = ttable(clock, rows.len())?;
    clock.pay(rows.len() as u64)?;
    chosen.extend_from_slice(&rows);
    // 3: the columns
    let mut scratch = Res::default();
    let net = columns(f, Rows { rows, row_of, row_literals, deg }, clock, &mut scratch)?;
    Ok(Again::Read(chosen, net))
}

/// Whether the alternative choice took the rows of the pass's own choice
/// (a second read of them would give what the first gave).
fn same_rows(order: &[u32], own: &[u32], clock: &mut Clock) -> Result<bool, End> {
    if order.len() != own.len() {
        return Ok(false);
    }
    clock.pay(2 * sort_cost(own.len()) + 2 * own.len() as u64)?;
    let mut a: Table<u32> = ttable(clock, own.len())?;
    a.extend_from_slice(order);
    a.sort_unstable();
    let mut b: Table<u32> = ttable(clock, own.len())?;
    b.extend_from_slice(own);
    b.sort_unstable();
    Ok(a[..] == b[..])
}

/// The alternative row choice (bead d96.52): the candidate that shares a
/// literal with the fewest other open candidates first (then the shortest,
/// then the file's order); taking it closes every candidate that shares a
/// literal with it, and a candidate that shared literals with a closed one
/// loses one for each. The candidates taken share no literal: a greedy set
/// of rows as large as it can make it. On `sgen3-n260-s62321009-sat` it
/// takes one of the formula's two partitions into rows, where the pass's own
/// choice (the shortest first) mixes them and leaves 21 columns free. Its
/// work is at most a bound known before it starts (for every literal the
/// square of its occurrences, a step of the heap each), and it pays its work
/// as it goes; when the bound passes what is left of the limit, it does
/// nothing more, and the tight sets end at their limit (`tight-alt`).
fn alt_order(f: &Formula, cand: &[u32], nl: usize, clock: &mut Clock) -> Result<Table<u32>, End> {
    let m = cand.len();
    clock.pay(m as u64)?;
    let total: usize = cand.iter().map(|&i| f.clause(i as usize).len()).sum();
    // every literal's candidates (counted two entries up, as `columns`
    // counts its lists, so that filling them leaves `ostart[x]` at the head
    // of literal x's list)
    clock.pay(3 * nl as u64 + 2 * total as u64)?;
    let mut ostart: Table<u32> = ttable_of(clock, nl + 2, 0)?;
    for &i in cand {
        for &l in f.clause(i as usize) {
            ostart[code(l) + 2] += 1;
        }
    }
    for x in 2..nl + 2 {
        ostart[x] += ostart[x - 1];
    }
    let mut occ: Table<u32> = ttable_of(clock, total, 0)?;
    for (k, &i) in cand.iter().enumerate() {
        for &l in f.clause(i as usize) {
            let x = code(l) + 1;
            occ[ostart[x] as usize] = k as u32;
            ostart[x] += 1;
        }
    }
    let ostart = ostart;
    let len = |x: usize| (ostart[x + 1] - ostart[x]) as u64;
    // the bound, before anything more is done
    let lg = 2 + (usize::BITS - m.leading_zeros()) as u64;
    let mut squares = 0u64;
    for x in 0..nl {
        squares = squares.saturating_add(len(x).saturating_mul(len(x)));
    }
    let bound = squares.saturating_mul(lg + 2).saturating_add((m as u64).saturating_mul(2 * lg + 8)).saturating_add(2 * total as u64);
    // (a limit that the bound passes ends them here, in a step of its own:
    // the work it would do may fit, but that is not known before)
    clock.step("tight-alt-bound");
    if bound > clock.room.saturating_sub(clock.work) {
        return Err(clock.end(Why::Limit));
    }
    clock.step("tight-alt");
    // by candidate: (another candidate, a literal they share), so many
    let mut deg: Table<u32> = ttable_of(clock, m, 0)?;
    clock.pay(total as u64)?;
    for (k, &i) in cand.iter().enumerate() {
        deg[k] = f.clause(i as usize).iter().map(|&l| len(code(l)) as u32 - 1).sum();
    }
    // a heap of the candidates by (deg, place): the place says the rest, as
    // the candidates are in the order (length, file)
    let mut heap: Table<u32> = ttable(clock, m)?;
    let mut pos: Table<u32> = ttable_of(clock, m, 0)?;
    let mut alive: Table<bool> = ttable_of(clock, m, true)?;
    let mut closed: Table<u32> = ttable(clock, m)?;
    let mut order: Table<u32> = ttable(clock, m)?;
    clock.pay((m as u64).saturating_mul(lg))?;
    for k in 0..m {
        heap.push(k as u32);
        pos[k] = k as u32;
    }
    for i in (0..m / 2).rev() {
        sift_down(&mut heap, &mut pos, &deg, i);
    }
    while let Some(&top) = heap.first() {
        clock.pay(lg)?;
        let last = heap.pop().unwrap_or(top);
        if !heap.is_empty() {
            heap[0] = last;
            pos[last as usize] = 0;
            sift_down(&mut heap, &mut pos, &deg, 0);
        }
        let k = top as usize;
        if !alive[k] {
            continue;
        }
        alive[k] = false;
        order.push(cand[k]);
        // every candidate that shares a literal with it is closed
        closed.clear();
        for &l in f.clause(cand[k] as usize) {
            let x = code(l);
            clock.pay(len(x) + 1)?;
            for &j in &occ[ostart[x] as usize..ostart[x + 1] as usize] {
                if alive[j as usize] {
                    alive[j as usize] = false;
                    closed.push(j);
                }
            }
        }
        // and the ones that shared a literal with a closed one lose one for each
        for &j in closed.iter() {
            for &l in f.clause(cand[j as usize] as usize) {
                let x = code(l);
                clock.pay(len(x) + 1)?;
                for &q in &occ[ostart[x] as usize..ostart[x + 1] as usize] {
                    let q = q as usize;
                    if alive[q] && deg[q] > 0 {
                        clock.pay(lg)?;
                        deg[q] -= 1;
                        let at = pos[q] as usize;
                        sift_up(&mut heap, &mut pos, &deg, at);
                    }
                }
            }
        }
    }
    Ok(order)
}

/// The alternative choice's heap, by (`key`, the candidate's place): the
/// entry at `i` moves up to where it belongs.
fn sift_up(heap: &mut [u32], pos: &mut [u32], key: &[u32], mut i: usize) {
    let k = heap[i];
    let kk = (key[k as usize], k);
    while i > 0 {
        let p = (i - 1) / 2;
        let q = heap[p];
        if (key[q as usize], q) <= kk {
            break;
        }
        heap[i] = q;
        pos[q as usize] = i as u32;
        i = p;
    }
    heap[i] = k;
    pos[k as usize] = i as u32;
}

/// The same: the entry at `i` moves down to where it belongs.
fn sift_down(heap: &mut [u32], pos: &mut [u32], key: &[u32], mut i: usize) {
    let n = heap.len();
    let k = heap[i];
    let kk = (key[k as usize], k);
    loop {
        let l = 2 * i + 1;
        if l >= n {
            break;
        }
        let r = l + 1;
        let c = if r < n && (key[heap[r] as usize], heap[r]) < (key[heap[l] as usize], heap[l]) { r } else { l };
        let q = heap[c];
        if kk <= (key[q as usize], q) {
            break;
        }
        heap[i] = q;
        pos[q as usize] = i as u32;
        i = c;
    }
    heap[i] = k;
    pos[k as usize] = i as u32;
}

/// One read of a round: its tight set, and what that gives handed over.
/// Some: something was handed. `f` is the formula the round reads (the input,
/// or with option `structmatchlift` the input shortened by the units known,
/// whose clauses `book` derives), `file` the input.
#[allow(clippy::too_many_arguments)]
fn attempt(f: &Formula, derived: &mut Derived, net: &Net, of_col: &[u32], exact: bool, seen: &Seen, clock: &mut Clock, run: &mut Run, mut lift: Option<&mut Lift>, book: Option<&mut Book>, file: &Formula) -> Result<Option<TightSet>, End> {
    let Some(ts) = tight_set(f, net, of_col, exact, seen, clock, lift.as_deref_mut(), file)? else { return Ok(None) };
    let given = hand(derived, &ts, clock, lift, book, file, f)?;
    run.sets += 1;
    run.rows += ts.rows.len() as u64;
    run.pairs += given.pairs;
    run.units += given.units;
    run.lines += given.lines;
    Ok(Some(ts))
}

/// A tight set, as its proof and its hand-over need it.
struct TightSet {
    /// The rows of T: clauses of the file, in rising order (the leaves of
    /// the proof's tree, in that order).
    rows: Table<u32>,
    /// The literals of the columns of M(T), column after column, a column's
    /// in rising order: column c holds `members[first[c]..first[c + 1]]`.
    members: Table<u32>,
    first: Table<u32>,
    /// The pair clauses of those columns, a column after the other, a
    /// column's in the order (0,1) (0,2) (1,2) (0,3) ... (as `Witness::ids`).
    ids: Table<u32>,
    /// (b) The columns' literals that are in no row of T: each is false (all
    /// of them in the proof), and of them the ones handed over (those no
    /// round before handed).
    outside: Table<u32>,
    units: Table<u32>,
    /// (a) Two literals of a row of T in different columns with no pair
    /// clause of the file, and not handed before: (the row's place in
    /// `rows`, one literal, the other).
    pairs: Table<(u32, u32, u32)>,
    /// The column clauses and their units (option `structmatchlift`).
    lift: Option<LiftSet>,
}

/// The tight set of a matching that leaves no row out: the rows that no
/// alternating path from a free column reaches. Then the claim is checked
/// from the file alone, with no use of the matching or of the search: the
/// rows are clauses that share no literal, their literals lie in as many
/// columns as there are rows, and every two literals of one of those columns
/// are a pair clause of the file. None: no such row; with `exact`, a free
/// column; or nothing new to hand (`before`: what the rounds before handed).
/// With option `structmatchlift` (`lift`) the column clauses and their units
/// too (`lift_find`), as the step's own work; `file` is the input, whose
/// unit clauses are known.
#[allow(clippy::too_many_arguments)]
fn tight_set(f: &Formula, net: &Net, of_col: &[u32], exact: bool, before: &Seen, clock: &mut Clock, lift: Option<&mut Lift>, file: &Formula) -> Result<Option<TightSet>, End> {
    let nr = net.rows.len();
    let nc = net.columns;
    let nl = net.col_of.len();
    clock.pay(nc as u64 + 1)?;
    let free = of_col.iter().filter(|&&r| r == 0).count();
    if (exact && free > 0) || nr == 0 {
        return Ok(None);
    }
    // by row the column it took, by literal its row, by column its literals
    let mut of_row: Table<u32> = ttable_of(clock, nr, 0)?;
    for (k, &r) in of_col.iter().enumerate() {
        if r != 0 {
            of_row[r as usize - 1] = k as u32 + 1;
        }
    }
    clock.pay(3 * nl as u64 + nr as u64 + nc as u64)?;
    let mut row_of: Table<u32> = ttable_of(clock, nl, 0)?;
    for (r, &i) in net.rows.iter().enumerate() {
        let c = f.clause(i as usize);
        clock.pay(c.len() as u64 + 1)?;
        for &l in c {
            row_of[code(l)] = r as u32 + 1;
        }
    }
    // (counted two entries up, as `columns` counts its lists: column k,
    // from 0, holds mem[mstart[k]..mstart[k + 1]] in rising order)
    let mut mstart: Table<u32> = ttable_of(clock, nc + 2, 0)?;
    let mut count = 0usize;
    for x in 0..nl {
        let c = net.col_of[x] as usize;
        if c != 0 {
            mstart[c + 1] += 1;
            count += 1;
        }
    }
    for k in 2..nc + 2 {
        mstart[k] += mstart[k - 1];
    }
    let mut mem: Table<u32> = ttable_of(clock, count, 0)?;
    for x in 0..nl {
        let c = net.col_of[x] as usize;
        if c != 0 {
            mem[mstart[c] as usize] = x as u32;
            mstart[c] += 1;
        }
    }
    // the search from the free columns
    let mut reached: Table<bool> = ttable_of(clock, nr, false)?;
    let mut seen: Table<bool> = ttable_of(clock, nc, false)?;
    let mut queue: Table<u32> = ttable(clock, nc)?;
    for k in 0..nc {
        if of_col[k] == 0 {
            seen[k] = true;
            queue.push(k as u32);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let k = queue[head] as usize;
        head += 1;
        let (s, e) = (mstart[k] as usize, mstart[k + 1] as usize);
        clock.pay((e - s) as u64 + 1)?;
        for &x in &mem[s..e] {
            let Some(r) = (row_of[x as usize] as usize).checked_sub(1) else { return Err(clock.end(Why::Check)) };
            if reached[r] {
                continue;
            }
            reached[r] = true;
            if let Some(m) = (of_row[r] as usize).checked_sub(1) {
                if !seen[m] {
                    seen[m] = true;
                    queue.push(m as u32);
                }
            }
        }
    }
    drop(queue);
    drop(seen);
    drop(of_row);
    drop(row_of);
    let t = reached.iter().filter(|&&r| !r).count();
    if t == 0 {
        return Ok(None);
    }
    // the check, from the file and the list of rows alone
    clock.step("tight-check");
    let mut rows: Table<u32> = ttable(clock, t)?;
    for r in 0..nr {
        if !reached[r] {
            rows.push(net.rows[r]);
        }
    }
    drop(reached);
    let size: usize = rows.iter().map(|&i| f.clause(i as usize).len()).sum();
    clock.pay(sort_cost(t) + 2 * t as u64 + 2 * sort_cost(size) + 4 * size as u64 + nl as u64)?;
    rows.sort_unstable();
    // (a) clauses of the file, none twice, with no literal twice, and they
    // share no literal; every literal is in a column
    let mut lits: Table<(u32, u32)> = ttable(clock, size)?;
    for (k, &i) in rows.iter().enumerate() {
        let i = i as usize;
        if (k > 0 && rows[k - 1] as usize == i) || f.taut[i] || f.dup[i] || f.clause(i).is_empty() {
            return Err(clock.end(Why::Check));
        }
        for &l in f.clause(i) {
            let col = net.col_of[code(l)];
            if col == 0 {
                return Err(clock.end(Why::Check));
            }
            lits.push((code(l) as u32, col));
        }
    }
    lits.sort_unstable();
    if lits.windows(2).any(|w| w[0].0 == w[1].0) {
        return Err(clock.end(Why::Check));
    }
    let mut in_t: Table<bool> = ttable_of(clock, nl, false)?;
    for &(x, _) in lits.iter() {
        in_t[x as usize] = true;
    }
    // (b) the literals lie in as many columns as there are rows
    lits.sort_unstable_by_key(|&(x, col)| (col, x));
    let starts = |k: usize| k == 0 || lits[k - 1].1 != lits[k].1;
    let cols = (0..lits.len()).filter(|&k| starts(k)).count();
    if cols != t {
        return Err(clock.end(Why::Check));
    }
    // the columns' literals: those of the rows of T, and the others (b)
    let mut count = 0usize;
    for k in (0..lits.len()).filter(|&k| starts(k)) {
        let c = lits[k].1 as usize - 1;
        count += (mstart[c + 1] - mstart[c]) as usize;
    }
    clock.pay(count as u64 + t as u64)?;
    let mut first: Table<u32> = ttable(clock, t + 1)?;
    let mut members: Table<u32> = ttable(clock, count)?;
    let mut outside: Table<u32> = Table::new();
    for k in (0..lits.len()).filter(|&k| starts(k)) {
        let c = lits[k].1 as usize - 1;
        first.push(members.len() as u32);
        for &x in &mem[mstart[c] as usize..mstart[c + 1] as usize] {
            members.push(x);
            if !in_t[x as usize] {
                if outside.len() == outside.capacity() {
                    tgrow(clock, &mut outside, 1)?;
                }
                outside.push(x);
            }
        }
    }
    first.push(members.len() as u32);
    // the units for the search: those no round before handed
    clock.pay((outside.len() as u64).saturating_mul(1 + bits(before.units.len()) as u64))?;
    let mut units: Table<u32> = ttable(clock, outside.len())?;
    for &x in outside.iter() {
        if before.units.is_empty() || before.units.binary_search(&x).is_err() {
            units.push(x);
        }
    }
    drop(lits);
    drop(mem);
    drop(mstart);
    // (the column clauses need the literals of T once more)
    let in_t = if lift.is_some() {
        Some(in_t)
    } else {
        drop(in_t);
        None
    };
    // (c) every two literals of a column are a pair clause of the file
    let mut wanted = 0u64;
    for c in 0..t {
        let k = (first[c + 1] - first[c]) as u64;
        wanted = wanted.saturating_add(k * (k - 1) / 2);
    }
    if wanted >= (u32::MAX / 4) as u64 {
        return Err(clock.end(Why::Size));
    }
    let mut ids: Table<u32> = ttable(clock, wanted as usize)?;
    for c in 0..t {
        let m = &members[first[c] as usize..first[c + 1] as usize];
        for k in 1..m.len() {
            let (s, e) = (net.start[m[k] as usize] as usize, net.start[m[k] as usize + 1] as usize);
            // k looks into the list of m[k]'s partners, each by halving
            clock.pay((k as u64).saturating_mul(2 + (usize::BITS - (e - s).leading_zeros()) as u64))?;
            let partners = &net.nbr[s..e];
            for &other in &m[..k] {
                let i = match partners.binary_search_by_key(&other, |p| p.0) {
                    Ok(at) => partners[at].1,
                    Err(_) => return Err(clock.end(Why::Check)),
                };
                // (the pass's own lists hold clauses of the file alone; the
                // clause itself, read again, says "not both" of these two)
                match (i != IMPLIED).then(|| pair(f, i as usize)).flatten() {
                    Some((a, b)) if (a, b) == (other as usize, m[k] as usize) || (b, a) == (other as usize, m[k] as usize) => {}
                    _ => return Err(clock.end(Why::Check)),
                }
                ids.push(i);
            }
        }
    }
    // (a) the clauses for the search: two literals of a row of T in
    // different columns, with no pair clause of the file. (Two literals of
    // one column have one: (c).)
    let mut pairs: Table<(u32, u32, u32)> = Table::new();
    for (j, &i) in rows.iter().enumerate() {
        let c = f.clause(i as usize);
        for p in 0..c.len() {
            let a = code(c[p]);
            let (s, e) = (net.start[a] as usize, net.start[a + 1] as usize);
            clock.pay(((c.len() - p) as u64).saturating_mul(2 + bits(e - s) as u64 + before.look()))?;
            let partners = &net.nbr[s..e];
            for &other in &c[p + 1..] {
                let b = code(other);
                if net.col_of[a] == net.col_of[b] || partners.binary_search_by_key(&(b as u32), |e| e.0).is_ok() || before.covers(a as u32, b as u32) {
                    continue;
                }
                if pairs.len() == pairs.capacity() {
                    tgrow(clock, &mut pairs, 1)?;
                }
                pairs.push((j as u32, a as u32, b as u32));
            }
        }
    }
    // the column clauses and their units (option `structmatchlift`): the
    // step's own work, under its own limit
    let found = match (lift, in_t.as_ref()) {
        (Some(lift), Some(in_t)) => {
            let saved = lift.begin(clock);
            clock.step("lift-find");
            let r = lift_find(f, file, &rows, &members, &first, in_t, &units, &pairs, before, lift, clock);
            lift.end(clock, saved);
            r?
        }
        _ => None,
    };
    if pairs.is_empty() && units.is_empty() && found.is_none() {
        return Ok(None);
    }
    Ok(Some(TightSet { rows, members, first, ids, outside, units, pairs, lift: found }))
}

/// The tree over the rows of a tight set, as a heap of nodes: node 1 is the
/// root, node i the parent of 2i and 2i + 1, and the rows are the nodes
/// `size .. size + t` (a node with no row under it is empty).
struct Tree {
    size: usize,
    /// by node: its rows
    cnt: Table<u32>,
    /// by node: a row under it has a clause of (a)
    has: Table<bool>,
    /// by node: its R is needed (for the units at the root, or for a G of
    /// its sibling)
    need: Table<bool>,
}

impl Tree {
    fn new(ts: &TightSet, units: bool, clock: &mut Clock) -> Result<Tree, End> {
        let t = ts.rows.len();
        let size = t.next_power_of_two();
        let nodes = 2 * size;
        let mut cnt: Table<u32> = ttable_of(clock, nodes, 0)?;
        let mut has: Table<bool> = ttable_of(clock, nodes, false)?;
        let mut need: Table<bool> = ttable_of(clock, nodes, false)?;
        clock.pay(4 * nodes as u64 + ts.pairs.len() as u64)?;
        for j in 0..t {
            cnt[size + j] = 1;
        }
        for &(j, _, _) in ts.pairs.iter() {
            has[size + j as usize] = true;
        }
        for i in (1..size).rev() {
            cnt[i] = cnt[2 * i] + cnt[2 * i + 1];
            has[i] = has[2 * i] || has[2 * i + 1];
        }
        need[1] = units;
        for i in 1..size {
            if cnt[i] == 0 {
                continue;
            }
            let (l, r) = (2 * i, 2 * i + 1);
            if cnt[r] == 0 {
                need[l] = need[i];
            } else {
                need[l] = need[i] || has[r];
                need[r] = need[i] || has[l];
            }
        }
        Ok(Tree { size, cnt, has, need })
    }

    /// An inner node whose R is a line: two children, and needed.
    fn r_line(&self, i: usize) -> bool {
        self.cnt[i] > 0 && self.cnt[2 * i + 1] > 0 && self.need[i]
    }

    /// A node below the root whose G is a line: a clause of (a) under it,
    /// and a sibling with rows (with none its G is its parent's).
    fn g_line(&self, v: usize) -> bool {
        self.cnt[v] > 0 && self.has[v] && self.cnt[v ^ 1] > 0
    }
}

/// The lines of `emit` (or of `emit_lift`) and their terms, as `hand`
/// counts them before the first line: the terms, the lines (deletions
/// apart), the deletion lines, the lines that are deleted at the end, and the
/// longest line in terms.
#[derive(Default, Clone, Copy)]
struct Counts {
    terms: u64,
    lines: u64,
    dels: u64,
    made: u64,
    longest: usize,
}

/// What `emit` writes for `ts` with the tree `tree`: every column's "at most
/// one", or with `chains` those of the columns it marks; with `today`
/// (something of (a) or (b) to hand) E too.
fn emit_counts(ts: &TightSet, tree: &Tree, chains: Option<&[bool]>, today: bool) -> Counts {
    let t = ts.rows.len();
    let size = tree.size;
    let (np, nu, nx) = (ts.pairs.len(), ts.units.len(), ts.outside.len());
    let (mut chain, mut terms, mut longest) = (0u64, 0u64, 8usize);
    for c in 0..t {
        if chains.is_some_and(|ch| !ch[c]) {
            continue;
        }
        let k = (ts.first[c + 1] - ts.first[c]) as u64;
        if k >= 3 {
            // the lines of `write_proof`'s columns: t pairs, the line before,
            // two numbers and t + 2 operators, for t = 2 .. k - 1
            chain += k - 2;
            terms = terms.saturating_add((k - 2).saturating_mul(k + 6));
            longest = longest.max(2 * k as usize + 5);
        }
    }
    let e_line = (today && t >= 2) as u64;
    let e2_line = (np > 0 && nx > 0) as u64;
    if today {
        terms = terms.saturating_add(2 * t as u64 + 2 * nx as u64 + 2);
        longest = longest.max(2 * t + 2).max(2 * nx + 2);
    }
    let r_lines = (1..size).filter(|&i| tree.r_line(i)).count() as u64;
    let u_line = (nu > 0) as u64;
    let g_lines = (2..2 * size).filter(|&v| tree.g_line(v)).count() as u64;
    let made = chain + e_line + e2_line + r_lines + u_line + g_lines;
    let dels = (made as usize).div_ceil(DELETE_LINE) as u64;
    terms = terms.saturating_add(4 * (r_lines + u_line + g_lines) + 12 * np as u64 + 9 * nu as u64 + made + 3 * dels);
    Counts { terms, lines: made + (np + nu) as u64, dels, made, longest }
}

/// What `hand` handed: the lines written (deletions apart), and the
/// two-literal clauses and the units of (a) and (b).
struct Given {
    lines: u64,
    pairs: u64,
    units: u64,
}

/// The proof of a tight set's clauses into the stage's stream, and the
/// clauses handed to the search. Counted, paid for and asked for in one
/// piece before the first line, so that from then on only a failed write,
/// or the stop flag in the hand-over, can end it; with a proof file or
/// without one, the same work. With option `structmatchlift` (`lift`) a set
/// with column clauses or units of its own, or one read on the shortened
/// formula (`book`, which derives its clauses), goes on in `hand_own`: what
/// the tight sets pay with the step off is paid here, the rest there as the
/// step's own work. `f` is the formula the round read, `file` the input.
#[allow(clippy::too_many_arguments)]
fn hand(derived: &mut Derived, ts: &TightSet, clock: &mut Clock, mut lift: Option<&mut Lift>, book: Option<&mut Book>, file: &Formula, f: &Formula) -> Result<Given, End> {
    clock.step("tight-proof");
    let t = ts.rows.len();
    // the pairs and the units handed
    let (np, nu) = (ts.pairs.len(), ts.units.len());
    let today = np + nu > 0;
    // (with something to hand a column of M(T) has two literals or more: a
    // row with two literals in two columns of one literal each would leave
    // the other rows of T fewer columns than rows, and a literal of (b)
    // shares its column with one of T)
    if today && !(0..t).any(|c| ts.first[c + 1] - ts.first[c] >= 2) {
        return Err(clock.end(Why::Check));
    }
    let tree0 = if today { Some(Tree::new(ts, nu > 0, clock)?) } else { None };
    // the lines and their terms
    let mut p0 = Counts::default();
    if let Some(tree) = tree0.as_ref() {
        clock.pay(2 * tree.size as u64)?;
        p0 = emit_counts(ts, tree, None, true);
        clock.pay(WRITE.saturating_mul(p0.terms).saturating_add(p0.lines + p0.dels))?;
    }
    if let Some(lift) = lift.as_deref_mut() {
        if ts.lift.is_some() || book.is_some() {
            let saved = lift.begin(clock);
            let r = hand_own(derived, ts, tree0, p0, clock, lift, book, file, f);
            lift.end(clock, saved);
            return r;
        }
    }
    // (a set with nothing of the step's own has something of (a) or (b))
    let Some(tree) = tree0 else { return Err(clock.end(Why::Check)) };
    let size = tree.size;
    // the clauses for the search: their list here, the work of copying them
    // into the stage's list, and the room for everything that holds them
    // from then on, asked for in one piece before the first line is written
    let nlits = 3 * np + 2 * nu;
    let mut kept_lits: Table<i32> = ttable(clock, nlits)?;
    let mut kept_ids: Table<u64> = ttable(clock, np + nu)?;
    clock.pay((nlits + np + nu) as u64)?;
    may_ask(clock)?;
    if crate::room::ask(HAND_CLAUSE.saturating_mul((np + nu) as u64).saturating_add(HAND_LITERAL.saturating_mul((2 * np + nu) as u64))).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    let mut ids = Ids { rid: ttable_of(clock, 2 * size, 0)?, gid: ttable_of(clock, 2 * size, 0)?, amo: ttable_of(clock, t, 0)?, made: ttable(clock, p0.made as usize)? };
    // (a token is a line number, a literal or an operator: 21 characters at the most)
    let longest = 24 * (p0.longest + 4);
    let mut line = String::new();
    may_ask(clock)?;
    if crate::room::ask(longest as u64).is_err() || line.try_reserve_exact(longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    // (option `structmatchlift`: the units of (b) are kept for the
    // shortened reads of the rounds after)
    if nu > 0 {
        if let Some(lift) = lift.as_deref_mut() {
            tgrow(clock, &mut lift.handed, nu)?;
        }
    }
    if derived.proof.as_ref().is_some_and(|w| w.failed) {
        return Err(clock.end(Why::Proof));
    }
    let mut w = derived.proof.as_mut();
    let written = match emit(&mut w, ts, &tree, &mut ids, &mut line, &mut kept_lits, &mut kept_ids, Names::FILE, None, true).and_then(|n| delete_lines(&mut w, &ids.made).map(|_| n)) {
        Ok(n) => n,
        Err(_) => {
            if let Some(w) = w {
                w.failed = true;
            }
            return Err(clock.end(Why::Proof));
        }
    };
    // a line that only sits in the writer's buffer is not written yet
    if let Some(w) = derived.proof.as_mut() {
        if w.flush().is_err() {
            w.failed = true;
            return Err(clock.end(Why::Proof));
        }
    }
    // (what was paid for is what was written, and the clauses listed are
    // the clauses counted)
    if written != p0.lines || ids.made.len() as u64 != p0.made || kept_ids.len() != np + nu || kept_lits.len() != nlits {
        if let Some(w) = derived.proof.as_mut() {
            w.failed = true;
        }
        return Err(clock.end(Why::Check));
    }
    // The clauses go over all together or not at all: without the memory for
    // every one of them, or with the stop flag up, the stage's list stays as
    // it was. Their lines are in the file by then, and hold.
    if !derived.add_all(&kept_lits, &kept_ids, &mut || clock.poll().is_ok()) {
        return Err(if clock.over.is_some() { End } else { clock.end(Why::NoRoom) });
    }
    if let Some(lift) = lift {
        for (k, &x) in ts.units.iter().enumerate() {
            lift.handed.push((x ^ 1, kept_ids[np + k]));
        }
    }
    Ok(Given { lines: written, pairs: np as u64, units: nu as u64 })
}

/// `hand` for a set with column clauses or units of its own (option
/// `structmatchlift`), or one read on the shortened formula (`book`, whose
/// lines derive the clauses the others name, from the input, first):
/// everything but what `hand` paid already (`tree0` and `p0`, the tight
/// sets' own lines as with the step off), as the step's own work.
#[allow(clippy::too_many_arguments)]
fn hand_own(derived: &mut Derived, ts: &TightSet, tree0: Option<Tree>, p0: Counts, clock: &mut Clock, lift: &mut Lift, mut book: Option<&mut Book>, file: &Formula, f: &Formula) -> Result<Given, End> {
    let t = ts.rows.len();
    let (np, nu) = (ts.pairs.len(), ts.units.len());
    let today = np + nu > 0;
    let ls = ts.lift.as_ref();
    // 1: on the shortened formula, every clause a line names, derived from
    // the input first
    let mut bplan = Plan::default();
    if let Some(b) = book.as_deref_mut() {
        clock.step("lift-derive");
        let nh = ls.map_or(0, |l| l.hints.len());
        clock.pay((ts.rows.len() + ts.ids.len() + nh) as u64 + 1)?;
        for &i in ts.rows.iter() {
            b.want(i as usize, clock)?;
        }
        for &i in ts.ids.iter() {
            b.want(i as usize, clock)?;
        }
        if let Some(l) = ls {
            for &i in l.hints.iter() {
                b.want(i as usize, clock)?;
            }
        }
        bplan = b.close(file, Some(f), lift, clock)?;
    }
    clock.step("lift-proof");
    // 2: the tree over the columns, and over the rows with R(root) where a
    // column's line needs it
    let ct = match ls {
        Some(l) => Some(ColTree::new(t, l, clock)?),
        None => None,
    };
    let root = nu > 0 || (t >= 2 && ct.as_ref().is_some_and(|c| c.hneed[1]));
    let tree = match tree0 {
        Some(tr) if tr.need[1] == root => tr,
        _ => Tree::new(ts, root, clock)?,
    };
    let size = tree.size;
    // the columns whose "at most one" is written: every one for (a) and
    // (b), else those whose A a column's line needs
    let mut chains: Table<bool> = ttable_of(clock, t, today)?;
    if !today {
        if let (Some(ct), Some(l)) = (ct.as_ref(), ls) {
            for c in 0..t {
                chains[c] = ct.aneed[ct.size + c] && l.of(c).len() >= 2;
            }
        }
    }
    // 3: the lines and their terms, less what `hand` paid
    clock.pay(2 * size as u64 + ct.as_ref().map_or(0, |c| 2 * c.size as u64) + t as u64)?;
    let pe = emit_counts(ts, &tree, Some(&chains), today);
    let pl = match (ct.as_ref(), ls) {
        (Some(ct), Some(l)) => lift_counts(ts, l, ct),
        _ => Counts::default(),
    };
    let made_l = pl.made + bplan.lines;
    let dels_l = (made_l as usize).div_ceil(DELETE_LINE) as u64;
    let terms = pe.terms.saturating_add(pl.terms).saturating_add(bplan.terms).saturating_add(made_l + 3 * dels_l);
    let lines = pe.lines + pl.lines + bplan.lines;
    let cost = WRITE.saturating_mul(terms).saturating_add(lines + pe.dels + dels_l);
    let paid = WRITE.saturating_mul(p0.terms).saturating_add(p0.lines + p0.dels);
    clock.pay(cost.saturating_sub(paid))?;
    // 4: the clauses for the search, their room from then on, and the tables
    let (nc, nlu) = ls.map_or((0, 0), |l| (l.clauses, l.units.len()));
    let clits: usize = ls.map_or(0, |l| (0..t).filter(|&c| l.line[c] == 2).map(|c| l.of(c).len() + 1).sum());
    let nlits = 3 * np + 2 * nu + clits + 2 * nlu;
    let nkept = np + nu + nc + nlu;
    let mut kept_lits: Table<i32> = ttable(clock, nlits)?;
    let mut kept_ids: Table<u64> = ttable(clock, nkept)?;
    clock.pay((nlits + nkept) as u64)?;
    may_ask(clock)?;
    let held = HAND_CLAUSE.saturating_mul(nkept as u64).saturating_add(HAND_LITERAL.saturating_mul((nlits - nkept) as u64));
    if crate::room::ask(held).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    let mut ids = Ids { rid: ttable_of(clock, 2 * size, 0)?, gid: ttable_of(clock, 2 * size, 0)?, amo: ttable_of(clock, t, 0)?, made: ttable(clock, pe.made as usize)? };
    let nodes = ct.as_ref().map_or(0, |c| 2 * c.size);
    let most = ls.map_or(0, |l| (0..t).map(|c| l.of(c).len()).max().unwrap_or(0));
    let mut lt = LiftIds { a: ttable_of(clock, nodes, Term::None)?, h: ttable_of(clock, nodes, Term::None)?, leaf: ttable_of(clock, t, 0)?, made: ttable(clock, made_l as usize)?, hints: ttable(clock, most + 2)? };
    tgrow(clock, &mut lift.handed, nu + nlu)?;
    // (a token is a line number, a literal or an operator: 21 characters at the most)
    let longest = 24 * (pe.longest.max(pl.longest).max(bplan.longest) + 4);
    let mut line = String::new();
    may_ask(clock)?;
    if crate::room::ask(longest as u64).is_err() || line.try_reserve_exact(longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    if derived.proof.as_ref().is_some_and(|w| w.failed) {
        return Err(clock.end(Why::Proof));
    }
    // 5: the lines: the shortened clauses, the tight set's, the step's own,
    // and the deletions
    let mut w = derived.proof.as_mut();
    let written = match write_own(&mut w, ts, &tree, &mut ids, &mut lt, ct.as_ref(), book, file, lift, &mut line, &mut kept_lits, &mut kept_ids, &chains, today) {
        Ok(n) => n,
        Err(_) => {
            if let Some(w) = w {
                w.failed = true;
            }
            return Err(clock.end(Why::Proof));
        }
    };
    // (what was paid for is what was written, and the clauses listed are
    // the clauses counted)
    if written != lines || ids.made.len() as u64 != pe.made || lt.made.len() as u64 != made_l || kept_ids.len() != nkept || kept_lits.len() != nlits {
        if let Some(w) = derived.proof.as_mut() {
            w.failed = true;
        }
        return Err(clock.end(Why::Check));
    }
    // all together or not at all, as in `hand`
    if !derived.add_all(&kept_lits, &kept_ids, &mut || clock.poll().is_ok()) {
        return Err(if clock.over.is_some() { End } else { clock.end(Why::NoRoom) });
    }
    // the units handed, for the shortened reads of the rounds after
    for (k, &x) in ts.units.iter().enumerate() {
        lift.handed.push((x ^ 1, kept_ids[np + k]));
    }
    if let Some(l) = ls {
        for (k, &(_, x, _)) in l.units.iter().enumerate() {
            lift.handed.push((x, kept_ids[np + nu + nc + k]));
        }
    }
    lift.clauses += nc as u64;
    lift.units += nlu as u64;
    lift.lines += written.saturating_sub(p0.lines);
    Ok(Given { lines: written, pairs: np as u64, units: nu as u64 })
}

/// The lines of `hand_own`, in their order; returns them, deletions apart.
#[allow(clippy::too_many_arguments)]
fn write_own(w: &mut Option<&mut Writer>, ts: &TightSet, tree: &Tree, ids: &mut Ids, lt: &mut LiftIds, ct: Option<&ColTree>, book: Option<&mut Book>, file: &Formula, lift: &Lift, line: &mut String, lits: &mut Table<i32>, kept: &mut Table<u64>, chains: &[bool], today: bool) -> std::io::Result<u64> {
    let mut n = 0u64;
    // the clauses of the shortened formula the lines name, first
    let names = match book {
        Some(b) => {
            n += b.write(w, file, lift, line, Some(&mut lt.made))?;
            let b: &Book = b;
            b.names()
        }
        None => Names::FILE,
    };
    n += emit(w, ts, tree, ids, line, lits, kept, names, Some(chains), today)?;
    if let (Some(ct), Some(ls)) = (ct, ts.lift.as_ref()) {
        n += emit_lift(w, ts, ls, ct, &ids.amo, ids.rid[1], names, lt, line, lits, kept)?;
    }
    delete_lines(w, &ids.made)?;
    delete_lines(w, &lt.made)?;
    // a line that only sits in the writer's buffer is not written yet
    if let Some(w) = w.as_mut() {
        w.flush()?;
    }
    Ok(n)
}

/// The proof's ids of a tight set: by node of the tree its R and its G, by
/// column its "at most one", and the lines to delete at the end.
struct Ids {
    rid: Table<u64>,
    gid: Table<u64>,
    amo: Table<u64>,
    made: Table<u64>,
}

/// A `pol` line when there is a proof file; its id, or 0 without one.
fn pol_line(w: &mut Option<&mut Writer>, line: &str) -> std::io::Result<u64> {
    match w {
        Some(w) => w.pol(line),
        None => Ok(0),
    }
}

/// The lines `made` deleted, `DELETE_LINE` ids to a line.
fn delete_lines(w: &mut Option<&mut Writer>, made: &[u64]) -> std::io::Result<()> {
    if let Some(w) = w.as_mut() {
        for chunk in made.chunks(DELETE_LINE) {
            w.delete(chunk)?;
        }
    }
    Ok(())
}

/// The lines of `hand` (written when there is a proof file), and the
/// clauses for the search with their ids (0 without a proof file). Returns
/// the lines, deletions apart (`delete_lines` writes those). `names` names
/// the clauses of the formula the round read; with `chains`, only the
/// columns it marks get their "at most one"; without `today` (nothing of
/// (a) or (b) to hand) there is no E.
#[allow(clippy::too_many_arguments)]
fn emit(w: &mut Option<&mut Writer>, ts: &TightSet, tree: &Tree, ids: &mut Ids, line: &mut String, lits: &mut Table<i32>, kept: &mut Table<u64>, names: Names, chains: Option<&[bool]>, today: bool) -> std::io::Result<u64> {
    use std::fmt::Write as _;
    let t = ts.rows.len();
    let size = tree.size;
    let mut lines = 0u64;
    // 1: every column's "at most one", as `write_proof` writes it (the pair
    // clause itself for a column of two; a column of one gets the axiom of
    // its literal's opposite in E)
    let mut at = 0usize;
    for c in 0..t {
        let m = &ts.members[ts.first[c] as usize..ts.first[c + 1] as usize];
        if m.len() == 1 {
            continue;
        }
        if chains.is_some_and(|ch| !ch[c]) {
            at += m.len() * (m.len() - 1) / 2;
            continue;
        }
        // (on the file, clause i is constraint i + 1)
        let mut cur = names.of(ts.ids[at] as usize);
        at += 1;
        for k in 2..m.len() {
            line.clear();
            let _ = write!(line, "{} {} *", cur, k - 1);
            for _ in 0..k {
                let _ = write!(line, " {} +", names.of(ts.ids[at] as usize));
                at += 1;
            }
            let _ = write!(line, " {} d", k);
            cur = pol_line(w, line.as_str())?;
            ids.made.push(cur);
            lines += 1;
        }
        ids.amo[c] = cur;
    }
    // 2: E, the sum of the columns (those with an "at most one" first), and
    // E' with the axioms of X
    let e = if today && t >= 2 {
        line.clear();
        let mut n = 0usize;
        for c in 0..t {
            if ts.first[c + 1] - ts.first[c] >= 2 {
                let _ = if n == 0 { write!(line, "{}", ids.amo[c]) } else { write!(line, " {} +", ids.amo[c]) };
                n += 1;
            }
        }
        for c in 0..t {
            if ts.first[c + 1] - ts.first[c] == 1 {
                let l = -dimacs(ts.members[ts.first[c] as usize]);
                let _ = write!(line, " {}x{} +", if l < 0 { "~" } else { "" }, l.unsigned_abs());
            }
        }
        let id = pol_line(w, line.as_str())?;
        ids.made.push(id);
        lines += 1;
        id
    } else if today {
        ids.amo[0]
    } else {
        0
    };
    let e2 = if !ts.pairs.is_empty() && !ts.outside.is_empty() {
        line.clear();
        let _ = write!(line, "{}", e);
        for &x in ts.outside.iter() {
            let l = dimacs(x);
            let _ = write!(line, " {}x{} +", if l < 0 { "~" } else { "" }, l.unsigned_abs());
        }
        let id = pol_line(w, line.as_str())?;
        ids.made.push(id);
        lines += 1;
        id
    } else {
        e
    };
    // 3: R bottom up (a row's is its clause), then U, then G top down
    for j in 0..t {
        ids.rid[size + j] = names.of(ts.rows[j] as usize);
    }
    for i in (1..size).rev() {
        if tree.cnt[i] == 0 {
            continue;
        }
        if tree.cnt[2 * i + 1] == 0 {
            ids.rid[i] = ids.rid[2 * i];
        } else if tree.r_line(i) {
            line.clear();
            let _ = write!(line, "{} {} +", ids.rid[2 * i], ids.rid[2 * i + 1]);
            ids.rid[i] = pol_line(w, line.as_str())?;
            ids.made.push(ids.rid[i]);
            lines += 1;
        }
    }
    let u = if !ts.units.is_empty() {
        line.clear();
        let _ = write!(line, "{} {} +", ids.rid[1], e);
        let id = pol_line(w, line.as_str())?;
        ids.made.push(id);
        lines += 1;
        id
    } else {
        0
    };
    ids.gid[1] = e2;
    for v in 2..2 * size {
        if tree.cnt[v] == 0 || !tree.has[v] {
            continue;
        }
        if tree.cnt[v ^ 1] == 0 {
            ids.gid[v] = ids.gid[v / 2];
        } else {
            line.clear();
            let _ = write!(line, "{} {} +", ids.gid[v / 2], ids.rid[v ^ 1]);
            ids.gid[v] = pol_line(w, line.as_str())?;
            ids.made.push(ids.gid[v]);
            lines += 1;
        }
    }
    // 4: the clauses for the search, each a `rup` line with its one hint
    for &(j, a, b) in ts.pairs.iter() {
        let clause = [-dimacs(a), -dimacs(b)];
        let id = match w {
            Some(w) => w.rup_hinted(&clause, &[0, ids.gid[size + j as usize]])?,
            None => 0,
        };
        lits.extend_from_slice(&[clause[0], clause[1], 0]);
        kept.push(id);
        lines += 1;
    }
    for &x in ts.units.iter() {
        let clause = [-dimacs(x)];
        let id = match w {
            Some(w) => w.rup_hinted(&clause, &[0, u])?,
            None => 0,
        };
        lits.extend_from_slice(&[clause[0], 0]);
        kept.push(id);
        lines += 1;
    }
    Ok(lines)
}

// ---------------------------------------------------------------------------
// the column clauses of the tight sets and their units (option
// structmatchlift, bead SAT-playground-d96.134)
// ---------------------------------------------------------------------------
//
// In a model every column of M(T) has its one true literal in a row of T.
// Two more kinds of clause follow from that, past (a) and (b):
//   - the column clause: of S_c, the column's literals that lie in rows of
//     T, one is true (with one literal in S_c, that literal: a unit);
//   - a guard: a literal g that every literal of S_c implies by a
//     two-literal clause (-x v g) of the formula is true.
// The toy is the first system of the relativized pigeonhole formulas: rows
// (x_i1 v .. v x_in) for i = 1..n, columns {x_1j, .., x_nj} with their pair
// clauses, and a guard g_j with the clauses (-x_ij v g_j) for every i. No
// column is free, every row is in T, the column clauses are
// (x_1j v .. v x_nj), and g_1 .. g_n are units. Handed the units, a clause
// learner still does not see what comes next: with every g_j true the
// second system's rows (-g_j v y_j1 v .. v y_j(n-1)) and its clauses
// (-g_a v -g_b v -y_ak v -y_bk) are n rows on n - 1 columns. So once a unit
// was handed, the next round reads the input as unit propagation from every
// unit known leaves it (`shorten`): satisfied clauses out, false literals
// out. There a matching that leaves a row out refutes the formula
// (`refute`), and a conflict of the propagation does too
// (`refute_conflict`).
//
// The proof (VeriPB, into the stage's stream), for the t rows of T and the
// columns of M(T):
//   1. A(c), column c's "at most one" restricted to S_c: its line with the
//      axioms "x >= 0" of its literals in no row of T; with one literal of
//      S_c, the axiom "not x >= 0";
//   2. a balanced tree over the columns: bottom up A(v), the sum of the A of
//      the columns under v; top down H(child) = H(parent) + A(sibling), the
//      sum over every column not under the child;
//   3. at a column, R(root) + H(c), which reads "the literals of S_c add up
//      to at least 1": the column clause itself (R(root), the sum of T's
//      rows, is the tight sets' own);
//   4. a guard: a `rup` line with the clauses (-x v g) and the column
//      clause as its hints;
//   5. on the shortened formula, every clause a line names derived first:
//      its clause of the input and the units of the literals it lost
//      (`Book`).
// That is O(t) lines of a few terms each, deleted at the end but for what is
// handed over.

/// What the column clauses and their units keep over the rounds of a pass.
struct Lift {
    /// 1: the column clauses handed too; 2: the units alone
    mode: i32,
    /// By literal: known true (a unit clause of the input, a unit handed, or
    /// one taken for the set at hand). Made at the first tight set.
    known: Option<Table<bool>>,
    /// The units the tight sets handed, in order: the literal made true, and
    /// its line (0 without a proof file).
    handed: Table<(u32, u64)>,
    /// for the line
    clauses: u64,
    units: u64,
    reads: usize,
    fixed: usize,
    shortened: usize,
    witness: Option<(usize, usize)>,
    lines: u64,
    /// The step's own work in units before its first shortened read, and
    /// what is left of its limit.
    work: u64,
    left: u64,
    /// The clock's work when the first shortened read began: from there on
    /// all of the tight sets' work is the step's.
    since: Option<u64>,
    /// the run's own limit
    cap: u64,
    /// while a piece of the step's own work runs: the clock's work when it
    /// began, and the step that ran before it
    mark: u64,
    step: &'static str,
}

impl Lift {
    /// Option `structmatchlift` (`mode`), with a limit of `ticks`.
    fn new(mode: i32, ticks: u64, cap: u64) -> Lift {
        Lift {
            mode,
            known: None,
            handed: Table::new(),
            clauses: 0,
            units: 0,
            reads: 0,
            fixed: 0,
            shortened: 0,
            witness: None,
            lines: 0,
            work: 0,
            left: ticks.saturating_mul(crate::structpair::UNITS_PER_TICK),
            since: None,
            cap,
            mark: 0,
            step: "",
        }
    }

    /// A piece of the step's own work begins. Before the first shortened
    /// read it runs under what is left of the step's own limit. Returns the
    /// room the tight sets had, which they get back after it.
    fn begin(&mut self, clock: &mut Clock) -> u64 {
        let saved = clock.room.saturating_sub(clock.work);
        self.mark = clock.work;
        self.step = clock.step;
        if self.since.is_none() && clock.over.is_none() {
            clock.room_from_here(self.left, self.cap);
        }
        saved
    }

    /// ... and ends: what it did is the step's own, and the tight sets have
    /// their room again, moved on by that, so that what they do is what they
    /// do with the step off.
    fn end(&mut self, clock: &mut Clock, saved: u64) {
        if self.since.is_none() {
            let used = clock.work - self.mark;
            self.work += used;
            self.left = self.left.saturating_sub(used);
            if clock.over.is_none() {
                clock.room_from_here(saved, self.cap);
            }
        }
        clock.step = self.step;
    }
}

/// The column clauses and units of one tight set.
struct LiftSet {
    /// By column of M(T), in the order of `TightSet::first`: its literals of
    /// rows of T, in rising order; column c holds `lits[at[c]..at[c + 1]]`.
    lits: Table<u32>,
    at: Table<u32>,
    /// By column, its line: 0 none, 1 a hint of its guards (deleted at the
    /// end), 2 its clause, handed (option 1), 3 its one literal, handed.
    line: Table<u8>,
    /// how many column clauses are handed
    clauses: usize,
    /// The units: (column, the literal made true, where the hints of a
    /// guard begin in `hints`; `ONE` for a column's one literal).
    units: Table<(u32, u32, u32)>,
    /// For each guard, by literal x of its column's S_c in that order, the
    /// clause (-x v g) of the formula the round reads.
    hints: Table<u32>,
}

/// In `LiftSet::units`: the unit is the column's one literal of T.
const ONE: u32 = u32::MAX;

impl LiftSet {
    fn of(&self, c: usize) -> &[u32] {
        &self.lits[self.at[c] as usize..self.at[c + 1] as usize]
    }
}

/// The column clauses of a tight set and their units, on the formula `f`
/// the round reads (the input, or the shortened input); `file` is the input,
/// whose unit clauses are known. `rows`, `members`, `first` are the tight
/// set's, `in_t` marks the literals of its rows, `units` are the literals of
/// (b) (their negations are handed with the set), `pairs` the clauses of
/// (a). None: nothing to hand. Paid as it goes; the guards' index is made
/// only for a column with two literals of T or more.
#[allow(clippy::too_many_arguments)]
fn lift_find(f: &Formula, file: &Formula, rows: &[u32], members: &[u32], first: &[u32], in_t: &[bool], units: &[u32], pairs: &[(u32, u32, u32)], before: &Seen, lift: &mut Lift, clock: &mut Clock) -> Result<Option<LiftSet>, End> {
    let t = rows.len();
    let nl = in_t.len();
    // the literals known true: the unit clauses of the input (and later the
    // units handed)
    if lift.known.is_none() {
        let n = file.len();
        clock.pay(n as u64 + 1)?;
        let mut known: Table<bool> = ttable_of(clock, nl, false)?;
        for i in 0..n {
            let c = file.clause(i);
            if c.len() == 1 && !file.taut[i] && !file.dup[i] {
                known[code(c[0])] = true;
            }
        }
        lift.known = Some(known);
    }
    let Some(known) = lift.known.as_mut() else { return Err(clock.end(Why::Check)) };
    // (b)'s literals are false: their negations are handed with this set
    clock.pay(units.len() as u64 + 1)?;
    for &x in units {
        known[(x ^ 1) as usize] = true;
    }
    // S_c: by column, its literals of rows of T
    clock.pay(members.len() as u64 + 2 * t as u64 + 1)?;
    let mut at: Table<u32> = ttable(clock, t + 1)?;
    let mut lits: Table<u32> = ttable(clock, members.len())?;
    let mut two = false;
    for c in 0..t {
        at.push(lits.len() as u32);
        let from = lits.len();
        for &x in &members[first[c] as usize..first[c + 1] as usize] {
            if in_t[x as usize] {
                lits.push(x);
            }
        }
        two |= lits.len() - from >= 2;
    }
    at.push(lits.len() as u32);
    let mut line: Table<u8> = ttable_of(clock, t, 0)?;
    let mut found: Table<(u32, u32, u32)> = Table::new();
    let mut hints: Table<u32> = Table::new();
    // a column's one literal of T is true
    for c in 0..t {
        if at[c + 1] - at[c] != 1 {
            continue;
        }
        let x = lits[at[c] as usize];
        if known[x as usize] {
            continue;
        }
        known[x as usize] = true;
        line[c] = 3;
        if found.len() == found.capacity() {
            tgrow(clock, &mut found, 1)?;
        }
        found.push((c as u32, x, ONE));
    }
    if two {
        // the guards: by literal x of a row of T, every literal g with a
        // clause (-x v g) of the formula, and that clause (counted two
        // entries up, as `columns` counts its lists)
        let n = f.len();
        clock.pay(2 * n as u64 + 2 * nl as u64 + 2)?;
        let mut gstart: Table<u32> = ttable_of(clock, nl + 2, 0)?;
        let mut total = 0usize;
        for i in 0..n {
            if let Some((a, b)) = pair(f, i) {
                if in_t[a] {
                    gstart[a + 2] += 1;
                    total += 1;
                }
                if in_t[b] {
                    gstart[b + 2] += 1;
                    total += 1;
                }
            }
        }
        for x in 2..nl + 2 {
            gstart[x] += gstart[x - 1];
        }
        let mut glist: Table<(u32, u32)> = ttable_of(clock, total, (0, 0))?;
        for i in 0..n {
            if let Some((a, b)) = pair(f, i) {
                // (the clause (-a v -b): a implies -b, and b implies -a)
                if in_t[a] {
                    glist[gstart[a + 1] as usize] = ((b ^ 1) as u32, i as u32);
                    gstart[a + 1] += 1;
                }
                if in_t[b] {
                    glist[gstart[b + 1] as usize] = ((a ^ 1) as u32, i as u32);
                    gstart[b + 1] += 1;
                }
            }
        }
        let gstart = gstart;
        let mut most = 0usize;
        for x in 0..nl {
            let (s, e) = (gstart[x] as usize, gstart[x + 1] as usize);
            if e - s > 1 {
                clock.pay(sort_cost(e - s))?;
                glist[s..e].sort_unstable();
            }
            most = most.max(e - s);
        }
        let look = 2 + bits(most) as u64;
        let len = |x: u32| gstart[x as usize + 1] - gstart[x as usize];
        for c in 0..t {
            let s = &lits[at[c] as usize..at[c + 1] as usize];
            if s.len() < 2 {
                continue;
            }
            // the literal of S_c with the fewest, each of them looked up in
            // the lists of the others
            clock.pay(s.len() as u64 + 1)?;
            let mut x0 = s[0];
            for &x in s {
                if len(x) < len(x0) {
                    x0 = x;
                }
            }
            let mut last = u32::MAX;
            for k in gstart[x0 as usize] as usize..gstart[x0 as usize + 1] as usize {
                let g = glist[k].0;
                clock.pay(1 + (s.len() as u64).saturating_mul(look))?;
                if g == last {
                    continue;
                }
                last = g;
                if known[g as usize] {
                    continue;
                }
                if hints.capacity() - hints.len() < s.len() {
                    tgrow(clock, &mut hints, s.len())?;
                }
                let from = hints.len();
                let mut all = true;
                for &x in s {
                    let list = &glist[gstart[x as usize] as usize..gstart[x as usize + 1] as usize];
                    match list.binary_search_by_key(&g, |p| p.0) {
                        Ok(p) => hints.push(list[p].1),
                        Err(_) => {
                            all = false;
                            break;
                        }
                    }
                }
                if !all {
                    hints.truncate(from);
                    continue;
                }
                known[g as usize] = true;
                line[c] = line[c].max(1);
                if found.len() == found.capacity() {
                    tgrow(clock, &mut found, 1)?;
                }
                found.push((c as u32, g, from as u32));
            }
        }
    }
    // option 1: the column clauses, but for one that a unit known satisfies,
    // that is a row of T, a clause of (a) or one handed before, or a clause
    // of the formula
    let mut clauses = 0usize;
    if lift.mode == 1 && t >= 2 && two {
        let size: usize = rows.iter().map(|&i| f.clause(i as usize).len()).sum();
        clock.pay(nl as u64 + size as u64 + 1)?;
        let mut want: Table<bool> = ttable_of(clock, t, false)?;
        let mut row_of: Table<u32> = ttable_of(clock, nl, 0)?;
        for (j, &i) in rows.iter().enumerate() {
            for &l in f.clause(i as usize) {
                row_of[code(l)] = j as u32 + 1;
            }
        }
        // (a)'s clauses as "not both" of two literals, for a column clause of two
        let mut keys: Table<(u32, u32)> = Table::new();
        if !pairs.is_empty() && (0..t).any(|c| at[c + 1] - at[c] == 2) {
            clock.pay(pairs.len() as u64 + sort_cost(pairs.len()))?;
            keys = ttable(clock, pairs.len())?;
            for &(_, a, b) in pairs {
                keys.push((a.min(b), a.max(b)));
            }
            keys.sort_unstable();
        }
        for c in 0..t {
            let s = &lits[at[c] as usize..at[c + 1] as usize];
            if s.len() < 2 {
                continue;
            }
            clock.pay(s.len() as u64 + 2 + before.look() + bits(keys.len()) as u64)?;
            if s.iter().any(|&x| known[x as usize]) {
                continue;
            }
            let r = row_of[s[0] as usize];
            if r != 0 && s.iter().all(|&x| row_of[x as usize] == r) && f.clause(rows[r as usize - 1] as usize).len() == s.len() {
                continue;
            }
            if s.len() == 2 {
                // (x v y) is "not both -x and -y"
                let (p, q) = (s[0] ^ 1, s[1] ^ 1);
                if (!keys.is_empty() && keys.binary_search(&(p.min(q), p.max(q))).is_ok()) || before.covers(p, q) {
                    continue;
                }
            }
            want[c] = true;
            clauses += 1;
        }
        if clauses > 0 {
            // a clause of the formula with every literal in one column's
            // S_c, as many as it has, is that column's clause
            clock.pay(nl as u64 + lits.len() as u64 + f.len() as u64 + 1)?;
            let mut col: Table<u32> = ttable_of(clock, nl, 0)?;
            for c in (0..t).filter(|&c| want[c]) {
                for &x in &lits[at[c] as usize..at[c + 1] as usize] {
                    col[x as usize] = c as u32 + 1;
                }
            }
            for i in 0..f.len() {
                let d = f.clause(i);
                let Some(&l0) = d.first() else { continue };
                let k = col[code(l0)] as usize;
                if k == 0 || !want[k - 1] || (at[k] - at[k - 1]) as usize != d.len() {
                    continue;
                }
                clock.pay(d.len() as u64)?;
                if d.iter().all(|&l| col[code(l)] as usize == k) {
                    want[k - 1] = false;
                    clauses -= 1;
                }
            }
            for c in (0..t).filter(|&c| want[c]) {
                line[c] = 2;
            }
        }
    }
    if found.is_empty() && clauses == 0 {
        return Ok(None);
    }
    Ok(Some(LiftSet { lits, at, line, clauses, units: found, hints }))
}

/// An operand of a `pol` line: none, a line, or the axiom "l >= 0" of a
/// literal.
#[derive(Clone, Copy)]
enum Term {
    None,
    Id(u64),
    Axiom(i32),
}

impl std::fmt::Display for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match *self {
            Term::None => Ok(()),
            Term::Id(id) => write!(f, "{}", id),
            Term::Axiom(l) if l < 0 => write!(f, "~x{}", l.unsigned_abs()),
            Term::Axiom(l) => write!(f, "x{}", l),
        }
    }
}

/// The tree over the columns of a tight set, as `Tree` is over its rows:
/// node 1 the root, node i the parent of 2i and 2i + 1, the columns the
/// nodes `size .. size + t`.
struct ColTree {
    size: usize,
    /// by node: its columns
    cnt: Table<u32>,
    /// by node: a column under it has a line (its H is needed)
    hneed: Table<bool>,
    /// by node: its A is needed (for its sibling's H, or its parent's A)
    aneed: Table<bool>,
    /// by node: its H is a sum of something
    hsome: Table<bool>,
}

impl ColTree {
    fn new(t: usize, ls: &LiftSet, clock: &mut Clock) -> Result<ColTree, End> {
        let size = t.next_power_of_two();
        let nodes = 2 * size;
        let mut cnt: Table<u32> = ttable_of(clock, nodes, 0)?;
        let mut hneed: Table<bool> = ttable_of(clock, nodes, false)?;
        let mut aneed: Table<bool> = ttable_of(clock, nodes, false)?;
        let mut hsome: Table<bool> = ttable_of(clock, nodes, false)?;
        clock.pay(5 * nodes as u64)?;
        for c in 0..t {
            cnt[size + c] = 1;
            hneed[size + c] = ls.line[c] != 0;
        }
        for i in (1..size).rev() {
            cnt[i] = cnt[2 * i] + cnt[2 * i + 1];
            hneed[i] = hneed[2 * i] || hneed[2 * i + 1];
        }
        for v in 2..nodes {
            aneed[v] = cnt[v] > 0 && (aneed[v / 2] || hneed[v ^ 1]);
            hsome[v] = cnt[v] > 0 && (cnt[v ^ 1] > 0 || hsome[v / 2]);
        }
        Ok(ColTree { size, cnt, hneed, aneed, hsome })
    }

    /// An inner node whose A is a line: needed, and two children.
    fn a_line(&self, v: usize) -> bool {
        self.aneed[v] && self.cnt[2 * v + 1] > 0
    }

    /// A node whose H is a line: needed, a sibling with columns, and a
    /// parent whose H is a sum of something.
    fn h_line(&self, v: usize) -> bool {
        self.hneed[v] && self.cnt[v] > 0 && self.cnt[v ^ 1] > 0 && self.hsome[v / 2]
    }
}

/// The proof's operands and ids of the column clauses: by node A and H, by
/// column its line, the lines to delete at the end, and room for a guard's
/// hints.
struct LiftIds {
    a: Table<Term>,
    h: Table<Term>,
    leaf: Table<u64>,
    made: Table<u64>,
    hints: Table<u64>,
}

/// What `emit_lift` writes, as `emit_counts` counts `emit` (the deletions
/// are counted by `hand_own`).
fn lift_counts(ts: &TightSet, ls: &LiftSet, ct: &ColTree) -> Counts {
    let t = ts.rows.len();
    let size = ct.size;
    let mut n = Counts { longest: 8, ..Counts::default() };
    for c in 0..t {
        let (s, m) = (ls.of(c).len(), (ts.first[c + 1] - ts.first[c]) as usize);
        if ct.aneed[size + c] && s >= 2 && m > s {
            // the column's "at most one" and the axioms of its other literals
            n.lines += 1;
            n.made += 1;
            n.terms = n.terms.saturating_add(2 + 2 * (m - s) as u64);
            n.longest = n.longest.max(2 * (m - s) + 2);
        }
    }
    for v in 1..size {
        if ct.a_line(v) {
            n.lines += 1;
            n.made += 1;
            n.terms += 4;
        }
    }
    for v in 2..2 * size {
        if ct.h_line(v) {
            n.lines += 1;
            n.made += 1;
            n.terms += 4;
        }
    }
    if t >= 2 {
        for c in 0..t {
            if ls.line[c] != 0 {
                n.lines += 1;
                n.terms += 4;
                n.made += (ls.line[c] == 1) as u64;
            }
        }
    }
    for &(c, _, from) in ls.units.iter() {
        if from != ONE {
            let s = ls.of(c as usize).len();
            n.lines += 1;
            n.terms = n.terms.saturating_add(9 + s as u64);
            n.longest = n.longest.max(s + 10);
        }
    }
    n
}

/// The lines of the column clauses and their units, after `emit`'s (whose
/// "at most one" of a column is `amo`, and R(root) `root`), and the clauses
/// and units for the search with their ids, after those of (a) and (b).
/// Returns the lines, deletions apart.
#[allow(clippy::too_many_arguments)]
fn emit_lift(w: &mut Option<&mut Writer>, ts: &TightSet, ls: &LiftSet, ct: &ColTree, amo: &[u64], root: u64, names: Names, lt: &mut LiftIds, line: &mut String, lits: &mut Table<i32>, kept: &mut Table<u64>) -> std::io::Result<u64> {
    use std::fmt::Write as _;
    let t = ts.rows.len();
    let size = ct.size;
    let mut lines = 0u64;
    // 1: A of a column: its "at most one" on its literals of T
    for c in 0..t {
        let v = size + c;
        if !ct.aneed[v] {
            continue;
        }
        let s = ls.of(c);
        lt.a[v] = if s.len() == 1 {
            Term::Axiom(-dimacs(s[0]))
        } else {
            let m = &ts.members[ts.first[c] as usize..ts.first[c + 1] as usize];
            if m.len() == s.len() {
                Term::Id(amo[c])
            } else {
                line.clear();
                let _ = write!(line, "{}", amo[c]);
                let mut k = 0usize;
                for &x in m {
                    if k < s.len() && s[k] == x {
                        k += 1;
                        continue;
                    }
                    let _ = write!(line, " {} +", Term::Axiom(dimacs(x)));
                }
                let id = pol_line(w, line.as_str())?;
                lt.made.push(id);
                lines += 1;
                Term::Id(id)
            }
        };
    }
    // 2: A bottom up, H top down
    for v in (1..size).rev() {
        if !ct.aneed[v] || ct.cnt[v] == 0 {
            continue;
        }
        lt.a[v] = if !ct.a_line(v) {
            lt.a[2 * v]
        } else {
            line.clear();
            let _ = write!(line, "{} {} +", lt.a[2 * v], lt.a[2 * v + 1]);
            let id = pol_line(w, line.as_str())?;
            lt.made.push(id);
            lines += 1;
            Term::Id(id)
        };
    }
    lt.h[1] = Term::None;
    for v in 2..2 * size {
        if ct.cnt[v] == 0 || !ct.hneed[v] {
            continue;
        }
        let up = lt.h[v / 2];
        lt.h[v] = if ct.cnt[v ^ 1] == 0 {
            up
        } else if !ct.h_line(v) {
            lt.a[v ^ 1]
        } else {
            line.clear();
            let _ = write!(line, "{} {} +", up, lt.a[v ^ 1]);
            let id = pol_line(w, line.as_str())?;
            lt.made.push(id);
            lines += 1;
            Term::Id(id)
        };
    }
    // 3: a column's line, R(root) + H(column): its clause (with one row,
    // the row itself)
    for c in 0..t {
        if ls.line[c] == 0 {
            continue;
        }
        lt.leaf[c] = if t == 1 {
            names.of(ts.rows[0] as usize)
        } else {
            line.clear();
            let _ = write!(line, "{} {} +", root, lt.h[size + c]);
            let id = pol_line(w, line.as_str())?;
            if ls.line[c] == 1 {
                lt.made.push(id);
            }
            lines += 1;
            id
        };
    }
    // 4: the column clauses handed (option 1), then the units: a column's
    // one literal is its line, a guard a `rup` line
    for c in 0..t {
        if ls.line[c] != 2 {
            continue;
        }
        for &x in ls.of(c) {
            lits.push(dimacs(x));
        }
        lits.push(0);
        kept.push(lt.leaf[c]);
    }
    for &(c, x, from) in ls.units.iter() {
        let c = c as usize;
        let id = if from == ONE {
            lt.leaf[c]
        } else {
            let s = ls.of(c).len();
            lt.hints.clear();
            lt.hints.push(0);
            for k in 0..s {
                lt.hints.push(names.of(ls.hints[from as usize + k] as usize));
            }
            lt.hints.push(lt.leaf[c]);
            lines += 1;
            match w {
                Some(w) => w.rup_hinted(&[dimacs(x)], &lt.hints)?,
                None => 0,
            }
        };
        lits.extend_from_slice(&[dimacs(x), 0]);
        kept.push(id);
    }
    Ok(lines)
}

/// Why a literal of the shortened read is true.
#[derive(Clone, Copy, Debug)]
enum Src {
    /// a unit clause of the input (its index)
    File(u32),
    /// a unit the tight sets handed (its place in `Lift::handed`)
    Handed(u32),
    /// unit propagation over a clause of the input (its index)
    Reason(u32),
}

/// A conflict of the shortened read.
#[derive(Clone, Copy, Debug)]
enum Conflict {
    /// every literal of this clause of the input is false
    Clause(u32),
    /// the literal `lit`, true by `src`, is false by the trail's place `place`
    Clash { lit: u32, src: Src, place: u32 },
}

/// The lines a step of the proof plans: lines, terms, and the longest line
/// in terms.
#[derive(Default, Clone, Copy)]
struct Plan {
    lines: u64,
    terms: u64,
    longest: usize,
}

/// How the clauses of the shortened formula are derived from the input: the
/// trail of the units and why each is true, and for every clause a line
/// asks for, the line that derives it (`Names`).
struct Book {
    /// by clause: units took literals out of it; a line asks for it; the
    /// line that derives it
    changed: Table<bool>,
    asked: Table<bool>,
    id: Table<u64>,
    /// the units in the order they were set, and by literal its place + 1
    /// (0: not true)
    trail: Table<(u32, Src)>,
    at: Table<u32>,
    /// by place: its unit's line is needed; that line (or the unit clause's
    /// of the input, or the handed line)
    umark: Table<bool>,
    uid: Table<u64>,
    /// the clauses asked for, in that order
    clist: Table<u32>,
}

impl Book {
    /// Clause i of the shortened formula is named by a line: when it lost
    /// literals, a line derives it first.
    fn want(&mut self, i: usize, clock: &mut Clock) -> Result<(), End> {
        if self.changed[i] && !self.asked[i] {
            if self.clist.len() == self.clist.capacity() {
                tgrow(clock, &mut self.clist, 1)?;
            }
            self.asked[i] = true;
            self.clist.push(i as u32);
        }
        Ok(())
    }

    /// The lines for the clauses asked for, and for the units they and the
    /// units marked already need, from the last back. Everything is checked
    /// from the input and the trail alone: a clause of the shortened formula
    /// `g` is its clause of the input less the literals the units make
    /// false, none of them true; a unit of propagation has every other
    /// literal of its clause false by a unit set before it; a unit clause of
    /// the input is one; a handed unit is the one handed.
    fn close(&mut self, file: &Formula, g: Option<&Formula>, lift: &Lift, clock: &mut Clock) -> Result<Plan, End> {
        let mut plan = Plan { longest: 8, ..Plan::default() };
        for k in 0..self.clist.len() {
            let i = self.clist[k] as usize;
            let Some(g) = g else { return Err(clock.end(Why::Check)) };
            let (c, s) = (file.clause(i), g.clause(i));
            clock.pay((c.len() + s.len()) as u64 + 1)?;
            if file.taut[i] || file.dup[i] || g.taut[i] || g.dup[i] || s.len() < 2 {
                return Err(clock.end(Why::Check));
            }
            let (mut kept, mut out) = (0usize, 0u64);
            for &l in c {
                let x = code(l);
                if self.at[x] != 0 {
                    return Err(clock.end(Why::Check));
                }
                let q = self.at[x ^ 1];
                if q != 0 {
                    self.umark[q as usize - 1] = true;
                    out += 1;
                    continue;
                }
                if kept >= s.len() || s[kept] != l {
                    return Err(clock.end(Why::Check));
                }
                kept += 1;
            }
            if kept != s.len() || out == 0 {
                return Err(clock.end(Why::Check));
            }
            plan.lines += 1;
            plan.terms = plan.terms.saturating_add(3 + 2 * out);
            plan.longest = plan.longest.max(2 * out as usize + 3);
        }
        clock.pay(self.trail.len() as u64 + 1)?;
        for p in (0..self.trail.len()).rev() {
            if !self.umark[p] {
                continue;
            }
            let (x, src) = self.trail[p];
            match src {
                Src::File(j) => {
                    let j = j as usize;
                    let c = file.clause(j);
                    if c.len() != 1 || code(c[0]) != x as usize || file.taut[j] || file.dup[j] {
                        return Err(clock.end(Why::Check));
                    }
                }
                Src::Handed(k) => {
                    if lift.handed.get(k as usize).map(|h| h.0) != Some(x) {
                        return Err(clock.end(Why::Check));
                    }
                }
                Src::Reason(j) => {
                    let j = j as usize;
                    let c = file.clause(j);
                    clock.pay(c.len() as u64 + 1)?;
                    if file.taut[j] || file.dup[j] || c.len() < 2 {
                        return Err(clock.end(Why::Check));
                    }
                    let mut found = false;
                    for &l in c {
                        let y = code(l);
                        if y == x as usize {
                            if found {
                                return Err(clock.end(Why::Check));
                            }
                            found = true;
                            continue;
                        }
                        let q = self.at[y ^ 1];
                        if q == 0 || q as usize - 1 >= p {
                            return Err(clock.end(Why::Check));
                        }
                        self.umark[q as usize - 1] = true;
                    }
                    if !found {
                        return Err(clock.end(Why::Check));
                    }
                    plan.lines += 1;
                    plan.terms = plan.terms.saturating_add(1 + 2 * c.len() as u64);
                    plan.longest = plan.longest.max(2 * c.len() + 1);
                }
            }
        }
        Ok(plan)
    }

    /// The lines `close` planned: the units in the trail's order, each the
    /// clause of its propagation and the units of its other literals, then
    /// the clauses, each its clause of the input and the units of the
    /// literals it lost. Returns the lines written; their ids go into
    /// `made`, when given, to be deleted at the end.
    fn write(&mut self, w: &mut Option<&mut Writer>, file: &Formula, lift: &Lift, line: &mut String, mut made: Option<&mut Table<u64>>) -> std::io::Result<u64> {
        use std::fmt::Write as _;
        let mut lines = 0u64;
        for p in 0..self.trail.len() {
            if !self.umark[p] {
                continue;
            }
            let (x, src) = self.trail[p];
            self.uid[p] = match src {
                Src::File(j) => j as u64 + 1,
                Src::Handed(k) => lift.handed[k as usize].1,
                Src::Reason(j) => {
                    line.clear();
                    let _ = write!(line, "{}", j as u64 + 1);
                    for &l in file.clause(j as usize) {
                        let y = code(l);
                        if y != x as usize {
                            let _ = write!(line, " {} +", self.uid[self.at[y ^ 1] as usize - 1]);
                        }
                    }
                    let id = pol_line(w, line.as_str())?;
                    if let Some(m) = made.as_deref_mut() {
                        m.push(id);
                    }
                    lines += 1;
                    id
                }
            };
        }
        for k in 0..self.clist.len() {
            let i = self.clist[k] as usize;
            line.clear();
            let _ = write!(line, "{}", i as u64 + 1);
            for &l in file.clause(i) {
                let q = self.at[code(l) ^ 1];
                if q != 0 {
                    let _ = write!(line, " {} +", self.uid[q as usize - 1]);
                }
            }
            let id = pol_line(w, line.as_str())?;
            if let Some(m) = made.as_deref_mut() {
                m.push(id);
            }
            self.id[i] = id;
            lines += 1;
        }
        Ok(lines)
    }

    /// How the proof names the clauses of the shortened formula.
    fn names(&self) -> Names<'_> {
        Names { short: Some((&self.changed[..], &self.asked[..], &self.id[..])) }
    }

    /// Nothing asked for: for a later round on the same shortened formula
    /// (the lines of the round before were deleted).
    fn reset(&mut self, clock: &mut Clock) -> Result<(), End> {
        clock.pay((self.clist.len() + self.umark.len()) as u64 + 1)?;
        for k in 0..self.clist.len() {
            let i = self.clist[k] as usize;
            self.asked[i] = false;
        }
        self.clist.clear();
        for m in self.umark.iter_mut() {
            *m = false;
        }
        Ok(())
    }
}

/// The formula of a later round once units were handed: the input with the
/// clauses that the units known satisfy left out (as empty slots marked
/// `taut`, so that every reader skips them) and the literals they make false
/// taken out; a clause of the input with a literal twice, or a tautology, is
/// an empty slot too. Clause i is clause i of the input. Or, when the
/// propagation ran into a conflict, that conflict (and no formula).
struct Short {
    f: Formula,
    book: Book,
    conflict: Option<Conflict>,
}

impl Drop for Short {
    fn drop(&mut self) {
        // (cut down to a page before it is freed, as `structpair::Table` is)
        cut(&mut self.f.lits);
        cut(&mut self.f.start);
        cut(&mut self.f.taut);
        cut(&mut self.f.dup);
    }
}

fn cut<T>(v: &mut Vec<T>) {
    let keep = (4096 / std::mem::size_of::<T>().max(1)).max(1);
    if v.capacity() > keep {
        v.clear();
        v.shrink_to(keep);
    }
}

/// An empty list with room for `n` entries, for the shortened formula: paid
/// and asked of the memory guard as `ttable` makes a table.
fn tvec<T>(clock: &mut Clock, n: usize) -> Result<Vec<T>, End> {
    may_ask(clock)?;
    let bytes = (n as u64).saturating_mul(std::mem::size_of::<T>() as u64);
    clock.pay(bytes / 64 + 1)?;
    let mut v: Vec<T> = Vec::new();
    if crate::room::ask(bytes).is_err() || v.try_reserve_exact(n).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    Ok(v)
}

/// Literal x is true for `src` on the shortened read's trail: one true
/// already is left as it is, and one whose negation is true is a clash.
fn set_true(x: u32, src: Src, at: &mut [u32], trail: &mut Table<(u32, Src)>) -> Option<Conflict> {
    if at[x as usize] != 0 {
        return None;
    }
    if at[(x ^ 1) as usize] != 0 {
        return Some(Conflict::Clash { lit: x, src, place: at[(x ^ 1) as usize] - 1 });
    }
    trail.push((x, src));
    at[x as usize] = trail.len() as u32;
    None
}

/// The input as unit propagation from every unit known leaves it: the unit
/// clauses of the input, then the units the tight sets handed, then what
/// they propagate over the clauses of the input (a clause with a literal
/// twice takes no part). Paid as it goes; every table asked of the memory
/// guard first.
fn shorten(file: &Formula, lift: &mut Lift, clock: &mut Clock) -> Result<Short, End> {
    let n = file.len();
    let nv = file.vars.max(0) as usize;
    let nl = 2 * (nv + 1);
    let usable = |i: usize| !file.taut[i] && !file.dup[i] && !file.clause(i).is_empty();
    // where each literal is, in the clauses of two literals or more (counted
    // two entries up, as `columns` counts its lists)
    clock.pay(3 * n as u64 + 2 * file.lits.len() as u64 + 2 * nl as u64 + 2)?;
    let mut ostart: Table<u32> = ttable_of(clock, nl + 2, 0)?;
    let mut total = 0usize;
    for i in 0..n {
        let c = file.clause(i);
        if c.len() >= 2 && usable(i) {
            for &l in c {
                ostart[code(l) + 2] += 1;
            }
            total += c.len();
        }
    }
    for x in 2..nl + 2 {
        ostart[x] += ostart[x - 1];
    }
    let mut occ: Table<u32> = ttable_of(clock, total, 0)?;
    // by clause: its literals not false yet, and whether one is true
    let mut open: Table<u32> = ttable_of(clock, n, 0)?;
    for i in 0..n {
        let c = file.clause(i);
        if c.len() >= 2 && usable(i) {
            for &l in c {
                let x = code(l) + 1;
                occ[ostart[x] as usize] = i as u32;
                ostart[x] += 1;
            }
            open[i] = c.len() as u32;
        }
    }
    let ostart = ostart;
    let mut sat: Table<bool> = ttable_of(clock, n, false)?;
    let mut at: Table<u32> = ttable_of(clock, nl, 0)?;
    let mut trail: Table<(u32, Src)> = ttable(clock, nv + 1)?;
    // the units: those of the input, then the handed ones
    clock.pay(n as u64 + lift.handed.len() as u64 + 1)?;
    let mut conflict = None;
    'units: {
        for i in 0..n {
            let c = file.clause(i);
            if c.len() == 1 && usable(i) {
                conflict = set_true(code(c[0]) as u32, Src::File(i as u32), &mut at, &mut trail);
                if conflict.is_some() {
                    break 'units;
                }
            }
        }
        for k in 0..lift.handed.len() {
            conflict = set_true(lift.handed[k].0, Src::Handed(k as u32), &mut at, &mut trail);
            if conflict.is_some() {
                break 'units;
            }
        }
    }
    // unit propagation: a clause with no literal true and one not false
    // sets that one, and with none it is the conflict
    let mut head = 0usize;
    'propagate: while conflict.is_none() && head < trail.len() {
        let x = trail[head].0 as usize;
        head += 1;
        let (s, e) = (ostart[x] as usize, ostart[x + 1] as usize);
        let (s2, e2) = (ostart[x ^ 1] as usize, ostart[(x ^ 1) + 1] as usize);
        clock.pay((e - s + e2 - s2) as u64 + 1)?;
        for &i in &occ[s..e] {
            sat[i as usize] = true;
        }
        for k in s2..e2 {
            let i = occ[k] as usize;
            open[i] -= 1;
            if sat[i] || open[i] > 1 {
                continue;
            }
            if open[i] == 0 {
                conflict = Some(Conflict::Clause(i as u32));
                break 'propagate;
            }
            let c = file.clause(i);
            clock.pay(c.len() as u64)?;
            // (none: the last one is false too, and its turn comes)
            let Some(&y) = c.iter().find(|&&y| at[code(y) ^ 1] == 0) else { continue };
            let y = code(y);
            if at[y] == 0 {
                trail.push((y as u32, Src::Reason(i as u32)));
                at[y] = trail.len() as u32;
            }
        }
    }
    drop(occ);
    drop(open);
    drop(sat);
    drop(ostart);
    lift.reads += 1;
    lift.fixed = trail.len();
    let places = trail.len();
    let umark: Table<bool> = ttable_of(clock, places, false)?;
    let uid: Table<u64> = ttable_of(clock, places, 0)?;
    if conflict.is_some() {
        lift.shortened = 0;
        let mut start: Vec<u32> = tvec(clock, 1)?;
        start.push(0);
        let f = Formula { lits: Vec::new(), start, taut: Vec::new(), dup: Vec::new(), vars: file.vars };
        let book = Book { changed: Table::new(), asked: Table::new(), id: Table::new(), trail, at, umark, uid, clist: Table::new() };
        return Ok(Short { f, book, conflict });
    }
    // the shortened formula: a clause a unit satisfies is an empty slot
    // marked `taut`, the others lose their false literals
    clock.pay(2 * (n as u64 + file.lits.len() as u64) + 1)?;
    let mut size = 0usize;
    for i in 0..n {
        let c = file.clause(i);
        if !usable(i) || c.iter().any(|&l| at[code(l)] != 0) {
            continue;
        }
        size += c.iter().filter(|&&l| at[code(l) ^ 1] == 0).count();
    }
    let mut lits: Vec<i32> = tvec(clock, size)?;
    let mut start: Vec<u32> = tvec(clock, n + 1)?;
    let mut taut: Vec<bool> = tvec(clock, n)?;
    let mut dup: Vec<bool> = tvec(clock, n)?;
    let mut changed: Table<bool> = ttable_of(clock, n, false)?;
    let asked: Table<bool> = ttable_of(clock, n, false)?;
    let id: Table<u64> = ttable_of(clock, n, 0)?;
    let mut shortened = 0usize;
    start.push(0);
    for i in 0..n {
        let c = file.clause(i);
        if !usable(i) {
            taut.push(file.taut[i]);
            dup.push(file.dup[i]);
        } else if c.iter().any(|&l| at[code(l)] != 0) {
            taut.push(true);
            dup.push(false);
        } else {
            let from = lits.len();
            for &l in c {
                if at[code(l) ^ 1] == 0 {
                    lits.push(l);
                }
            }
            if lits.len() - from < c.len() {
                changed[i] = true;
                shortened += 1;
            }
            taut.push(false);
            dup.push(false);
        }
        start.push(lits.len() as u32);
    }
    lift.shortened = shortened;
    let f = Formula { lits, start, taut, dup, vars: file.vars };
    Ok(Short { f, book: Book { changed, asked, id, trail, at, umark, uid, clist: Table::new() }, conflict: None })
}

/// A matching of a later round that leaves a row out, on the shortened
/// formula `g` (`book` derives its clauses from the input `file`): the
/// witness and its check read `g`, every clause they name is derived first,
/// and the empty clause is handed over. Counted and paid for before the
/// first line, with a proof file or without one.
#[allow(clippy::too_many_arguments)]
fn refute(file: &Formula, g: &Formula, book: &mut Book, net: &Net, of_col: &[u32], derived: &mut Derived, lift: &mut Lift, run: &mut Run, clock: &mut Clock) -> Result<&'static str, End> {
    clock.step("lift-witness");
    let wit = witness(g, net, of_col, None, clock)?;
    if !wit.failed.is_empty() || !wit.implied.is_empty() {
        return Err(clock.end(Why::Check));
    }
    clock.step("lift-proof");
    clock.pay((wit.rows.len() + wit.ids.len()) as u64 + 1)?;
    for k in 0..wit.rows.len() {
        book.want(wit.rows[k] as usize, clock)?;
    }
    for k in 0..wit.ids.len() {
        book.want(wit.ids[k] as usize, clock)?;
    }
    let plan = book.close(file, Some(g), lift, clock)?;
    // the witness's own lines: for a column of k >= 3 literals k - 2, then
    // the sum and the empty clause
    let wlines = (0..wit.first.len() - 1).map(|c| ((wit.first[c + 1] - wit.first[c]) as u64).saturating_sub(2)).sum::<u64>() + 2;
    clock.pay(WRITE.saturating_mul(wit.terms.saturating_add(plan.terms)).saturating_add(plan.lines + wlines))?;
    let longest = wit.longest.max(24 * (plan.longest + 4));
    let mut line = String::new();
    let mut sum = String::new();
    may_ask(clock)?;
    if crate::room::ask(2 * longest as u64).is_err() || line.try_reserve_exact(longest).is_err() || sum.try_reserve_exact(longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    room_for_empty(derived, clock)?;
    let mut rup: Table<u64> = Table::new();
    let mut id = 0u64;
    if let Some(w) = derived.proof.as_mut() {
        if w.failed {
            return Err(clock.end(Why::Proof));
        }
        let derivations = {
            let mut wo = Some(&mut *w);
            book.write(&mut wo, file, lift, &mut line, None)
        };
        match derivations.and_then(|_| write_proof(w, &wit, &mut line, &mut sum, &mut rup, book.names())) {
            Ok((_, empty)) => id = empty,
            Err(_) => {
                w.failed = true;
                return Err(clock.end(Why::Proof));
            }
        }
    }
    // the empty clause, handed over as the pass hands its own
    derived.add(&[], id);
    lift.witness = Some((wit.rows.len(), wit.first.len() - 1));
    lift.lines += plan.lines + wlines;
    run.lines += plan.lines + wlines;
    Ok("refuted")
}

/// The room for the empty clause that `refute` and `refute_conflict` hand
/// over, asked before their first line: a slot in the stage's derived
/// clauses and one in the proof's kept lines, which the sets handed before
/// may have filled, so that `Derived::add` then grows nothing (Codex review
/// of bead d96.134, round 1). A "no" ends the step as no-room.
fn room_for_empty(derived: &mut Derived, clock: &mut Clock) -> Result<(), End> {
    may_ask(clock)?;
    if !crate::room::try_make_room(&mut derived.clauses, 1) || derived.proof.as_mut().is_some_and(|w| !w.reserve_kept(1)) {
        return Err(clock.end(Why::NoRoom));
    }
    Ok(())
}

/// The units known run into a conflict by unit propagation over the input:
/// its line (the clause all of whose literals are false and their units, or
/// the two units that clash), which reads 0 >= 1, and the empty clause,
/// handed over. Checked from the input and the trail, counted and paid for
/// before the first line.
fn refute_conflict(file: &Formula, s: &mut Short, derived: &mut Derived, lift: &mut Lift, run: &mut Run, clock: &mut Clock) -> Result<&'static str, End> {
    clock.step("lift-conflict");
    let Some(conflict) = s.conflict else { return Err(clock.end(Why::Check)) };
    let b = &mut s.book;
    // what the conflict uses
    let (cterms, clong, other) = match conflict {
        Conflict::Clause(i) => {
            let i = i as usize;
            let c = file.clause(i);
            clock.pay(c.len() as u64 + 1)?;
            if file.taut[i] || file.dup[i] || c.len() < 2 {
                return Err(clock.end(Why::Check));
            }
            for &l in c {
                let q = b.at[code(l) ^ 1];
                if q == 0 {
                    return Err(clock.end(Why::Check));
                }
                b.umark[q as usize - 1] = true;
            }
            (3 + 2 * c.len() as u64, 2 * c.len() + 3, 0)
        }
        Conflict::Clash { lit, src, place } => {
            let ok = b.trail.get(place as usize).is_some_and(|e| e.0 == lit ^ 1)
                && match src {
                    Src::File(j) => {
                        let c = file.clause(j as usize);
                        c.len() == 1 && code(c[0]) == lit as usize && !file.taut[j as usize] && !file.dup[j as usize]
                    }
                    Src::Handed(k) => lift.handed.get(k as usize).is_some_and(|h| h.0 == lit),
                    Src::Reason(_) => false,
                };
            if !ok {
                return Err(clock.end(Why::Check));
            }
            b.umark[place as usize] = true;
            let other = match src {
                Src::File(j) => j as u64 + 1,
                Src::Handed(k) => lift.handed[k as usize].1,
                Src::Reason(_) => 0,
            };
            (5, 5, other)
        }
    };
    let plan = b.close(file, None, lift, clock)?;
    clock.step("lift-proof");
    clock.pay(WRITE.saturating_mul(plan.terms.saturating_add(cterms + 3)).saturating_add(plan.lines + 2))?;
    let longest = 24 * (plan.longest.max(clong) + 4);
    let mut line = String::new();
    may_ask(clock)?;
    if crate::room::ask(longest as u64).is_err() || line.try_reserve_exact(longest).is_err() {
        return Err(clock.end(Why::NoRoom));
    }
    room_for_empty(derived, clock)?;
    let mut id = 0u64;
    if let Some(w) = derived.proof.as_mut() {
        if w.failed {
            return Err(clock.end(Why::Proof));
        }
        match write_conflict(w, b, file, lift, conflict, other, &mut line) {
            Ok(empty) => id = empty,
            Err(_) => {
                w.failed = true;
                return Err(clock.end(Why::Proof));
            }
        }
    }
    derived.add(&[], id);
    lift.lines += plan.lines + 2;
    run.lines += plan.lines + 2;
    Ok("refuted")
}

/// The lines of `refute_conflict`; returns the id of the empty clause.
fn write_conflict(w: &mut Writer, b: &mut Book, file: &Formula, lift: &Lift, conflict: Conflict, other: u64, line: &mut String) -> std::io::Result<u64> {
    use std::fmt::Write as _;
    {
        let mut wo = Some(&mut *w);
        b.write(&mut wo, file, lift, line, None)?;
    }
    line.clear();
    match conflict {
        Conflict::Clause(i) => {
            let _ = write!(line, "{}", i as u64 + 1);
            for &l in file.clause(i as usize) {
                let _ = write!(line, " {} +", b.uid[b.at[code(l) ^ 1] as usize - 1]);
            }
        }
        Conflict::Clash { place, .. } => {
            let _ = write!(line, "{} {} +", other, b.uid[place as usize]);
        }
    }
    w.pol(line.as_str())?;
    let empty = w.rup(&[])?;
    w.flush()?;
    Ok(empty)
}

// ---------------------------------------------------------------------------
// the matching with "not both" clauses implied by unit propagation (option
// structexcl, bead SAT-playground-d96.47; src/structexcl.rs has the probing)
// ---------------------------------------------------------------------------

/// What the step of option `structexcl` found. A field that is None is not
/// printed: it says how far the step came.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct ExclRes {
    pub status: &'static str,
    /// for a step that ended early: where
    pub place: &'static str,
    pub vars: usize,
    pub clauses: usize,
    /// two-literal clauses read as "not both"; the rows as the matching pass
    /// picks them
    pub pairs: Option<u64>,
    pub rows: Option<usize>,
    pub row_literals: Option<u64>,
    /// row literals the probing looked at, and of them the failed ones
    pub probes: Option<u64>,
    pub failed: Option<u64>,
    /// what the probing found: x set true, the row literal y came out false
    pub implied: Option<u64>,
    /// pairs of row literals in the graph the columns come from, and of them
    /// the ones that are no clause of the file
    pub edges: Option<u64>,
    pub new_edges: Option<u64>,
    /// the first cover (the matching pass's rule) and its matching
    pub columns: Option<usize>,
    pub largest_column: Option<usize>,
    pub matched: Option<usize>,
    /// the third cover (option `structexclclique`, the largest cliques
    /// first), which runs before the second: its columns and matching, why
    /// it ended early when it did (`limit`, `size`; the step then went on
    /// without it), and its own work in ticks, its matching's included
    pub columns3: Option<usize>,
    pub largest_column3: Option<usize>,
    pub matched3: Option<usize>,
    pub end3: Option<&'static str>,
    pub work3: Option<u64>,
    /// the same in units (0 when the third cover did not run)
    pub units3: u64,
    /// the second cover (the most neighbours among the open candidates)
    pub columns2: Option<usize>,
    pub largest_column2: Option<usize>,
    pub matched2: Option<usize>,
    /// the witness: its rows and columns, and the implied pairs and failed
    /// literals its proof states
    pub witness: Option<(usize, usize)>,
    pub witness_implied: Option<usize>,
    pub witness_failed: Option<usize>,
    pub proof_lines: Option<u64>,
    /// the step's own work in ticks: what it added to the solver's work clock
    pub work: u64,
    /// the same in units (`structpair::UNITS_PER_TICK` to a tick)
    pub units: u64,
}

impl ExclRes {
    pub fn line(&self) -> String {
        let mut s = format!("c structexcl status={}", self.status);
        let mut add = |k: &str, v: Option<String>| {
            if let Some(v) = v {
                s.push_str(&format!(" {}={}", k, v));
            }
        };
        add("where", (!self.place.is_empty()).then(|| self.place.to_string()));
        add("vars", Some(self.vars.to_string()));
        add("clauses", Some(self.clauses.to_string()));
        add("pairs", self.pairs.map(|v| v.to_string()));
        add("rows", self.rows.map(|v| v.to_string()));
        add("row_literals", self.row_literals.map(|v| v.to_string()));
        add("probes", self.probes.map(|v| v.to_string()));
        add("failed", self.failed.map(|v| v.to_string()));
        add("implied", self.implied.map(|v| v.to_string()));
        add("edges", self.edges.map(|v| v.to_string()));
        add("new_edges", self.new_edges.map(|v| v.to_string()));
        add("columns", self.columns.map(|v| v.to_string()));
        add("largest_column", self.largest_column.map(|v| v.to_string()));
        add("matched", self.matched.map(|v| v.to_string()));
        add("columns3", self.columns3.map(|v| v.to_string()));
        add("largest_column3", self.largest_column3.map(|v| v.to_string()));
        add("matched3", self.matched3.map(|v| v.to_string()));
        add("end3", self.end3.map(|v| v.to_string()));
        add("work3", self.work3.map(|v| v.to_string()));
        add("columns2", self.columns2.map(|v| v.to_string()));
        add("largest_column2", self.largest_column2.map(|v| v.to_string()));
        add("matched2", self.matched2.map(|v| v.to_string()));
        add("witness_rows", self.witness.map(|v| v.0.to_string()));
        add("witness_columns", self.witness.map(|v| v.1.to_string()));
        add("witness_implied", self.witness_implied.map(|v| v.to_string()));
        add("witness_failed", self.witness_failed.map(|v| v.to_string()));
        add("proof_lines", self.proof_lines.map(|v| v.to_string()));
        add("work", Some(self.work.to_string()));
        s
    }
}

/// The step's graph: what a row literal excludes among the rows' literals,
/// from the pair clauses of the file (with the clause) and from the pairs the
/// probing found (`IMPLIED`), a failed literal left out. Built as `columns`
/// builds it from the file alone. Returns `start`, `nbr`, the longest list,
/// the pairs in the graph and of them the ones that are no clause of the file.
fn graph(f: &Formula, row_of: &[u32], probed: &Probed, clock: &mut Clock) -> Result<(Table<u32>, Table<(u32, u32)>, usize, u64, u64), End> {
    let n = f.len();
    let nl = row_of.len();
    let found = probed.pairs.len();
    clock.step("graph");
    clock.pay(n as u64 + 3 * nl as u64 + found as u64)?;
    let live = |x: usize| row_of[x] != 0 && !probed.failed[x];
    let mut start: Table<u32> = table_of(clock, nl + 2, 0)?;
    let mut edges = 0usize;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            if live(a) && live(b) {
                start[a + 2] += 1;
                start[b + 2] += 1;
                edges += 1;
            }
        }
    }
    for &(x, y) in probed.pairs.iter() {
        let (x, y) = (x as usize, y as usize);
        if live(x) && live(y) {
            start[x + 2] += 1;
            start[y + 2] += 1;
            edges += 1;
        }
    }
    // (the places in the lists are 32 bits wide)
    if edges >= (u32::MAX / 4) as usize {
        return Err(clock.end(Why::Size));
    }
    for x in 2..nl + 2 {
        start[x] += start[x - 1];
    }
    // the lists' fill and their sorting, paid in one piece (a graph the
    // limit does not cover is not made)
    let mut sorting = 0u64;
    for x in 0..nl {
        sorting = sorting.saturating_add(sort_cost((start[x + 2] - start[x + 1]) as usize));
    }
    clock.pay((n as u64 + found as u64).saturating_add(sorting))?;
    let mut nbr: Table<(u32, u32)> = table_of(clock, 2 * edges, (0, 0))?;
    for i in 0..n {
        if let Some((a, b)) = pair(f, i) {
            if live(a) && live(b) {
                nbr[start[a + 1] as usize] = (b as u32, i as u32);
                start[a + 1] += 1;
                nbr[start[b + 1] as usize] = (a as u32, i as u32);
                start[b + 1] += 1;
            }
        }
    }
    for &(x, y) in probed.pairs.iter() {
        let (a, b) = (x as usize, y as usize);
        if live(a) && live(b) {
            nbr[start[a + 1] as usize] = (y, IMPLIED);
            start[a + 1] += 1;
            nbr[start[b + 1] as usize] = (x, IMPLIED);
            start[b + 1] += 1;
        }
    }
    // each list in rising order, a partner once (with its first clause, which
    // a clause of the file is before an implied pair)
    let mut kept = 0usize;
    let mut most = 0usize;
    let mut new_entries = 0u64;
    for x in 0..nl {
        let (s, e) = (start[x] as usize, start[x + 1] as usize);
        start[x] = kept as u32;
        if e > s {
            // (paid with the fill)
            nbr[s..e].sort_unstable();
            let mut last = u32::MAX;
            for k in s..e {
                let entry = nbr[k];
                if entry.0 != last {
                    nbr[kept] = entry;
                    kept += 1;
                    last = entry.0;
                    new_entries += (entry.1 == IMPLIED) as u64;
                }
            }
        }
        most = most.max(kept - start[x] as usize);
    }
    start[nl] = kept as u32;
    nbr.truncate(kept);
    // (a pair is in the lists of both its literals)
    Ok((start, nbr, most, kept as u64 / 2, new_entries / 2))
}

/// The step's second cover: as `cover`, but a column grows by the open
/// candidate that excludes the most of the other open candidates (a literal
/// of a row that has none in the column yet first, then that count, then the
/// most partners). The first rule takes the candidate with the most partners
/// in the whole graph: on the mutilated chessboards that is often a literal
/// joined to the column's first one by a symmetry-breaking pair of the file,
/// and after it the column can take no more of its own square.
#[allow(clippy::too_many_arguments)]
fn cover_grow(f: &Formula, rows: &[u32], row_of: &[u32], row_literals: u64, failed: &[bool], start: &[u32], nbr: &[(u32, u32)], most: usize, clock: &mut Clock) -> Result<(Table<u32>, usize, usize), End> {
    let nl = row_of.len();
    let range = |x: usize| (start[x] as usize, start[x + 1] as usize);
    // the rows' literals that are not failed, the one with the most partners first
    let mut order: Table<u32> = table(clock, row_literals as usize)?;
    clock.pay(sort_cost(row_literals as usize) + 3 * row_literals)?;
    for &i in rows.iter() {
        for &l in f.clause(i as usize) {
            if !failed[code(l)] {
                order.push(code(l) as u32);
            }
        }
    }
    order.sort_unstable_by_key(|&x| (std::cmp::Reverse(start[x as usize + 1] - start[x as usize]), x));
    let mut rank: Table<u32> = table_of(clock, nl, 0)?;
    for (k, &x) in order.iter().enumerate() {
        rank[x as usize] = k as u32;
    }
    let mut col_of: Table<u32> = table_of(clock, nl, 0)?;
    // by literal: the column for which it is an open candidate; a stamp of
    // the last pick's partners; how many open candidates it excludes
    let mut open_for: Table<u32> = table_of(clock, nl, 0)?;
    let mut stamp: Table<u32> = table_of(clock, nl, 0)?;
    let mut count: Table<u32> = table_of(clock, nl, 0)?;
    let mut open: Table<u32> = table(clock, most)?;
    // by row: the last column that took one of its literals
    let mut taken_by: Table<u32> = table_of(clock, rows.len(), 0)?;
    let mut columns = 0u32;
    let mut largest = 0usize;
    let mut round = 0u32;
    for &x in order.iter() {
        let x = x as usize;
        if col_of[x] != 0 {
            continue;
        }
        columns += 1;
        col_of[x] = columns;
        taken_by[row_of[x] as usize - 1] = columns;
        let mut size = 1usize;
        let (s, e) = range(x);
        clock.pay((e - s) as u64 + 1)?;
        open.clear();
        for &(y, _) in &nbr[s..e] {
            if col_of[y as usize] == 0 {
                open.push(y);
                open_for[y as usize] = columns;
            }
        }
        // how many of the open candidates each one excludes
        for &z in open.iter() {
            let (s, e) = range(z as usize);
            clock.pay((e - s) as u64 + 1)?;
            count[z as usize] = nbr[s..e].iter().filter(|&&(w, _)| open_for[w as usize] == columns).count() as u32;
        }
        while !open.is_empty() {
            clock.pay(open.len() as u64)?;
            let key = |z: u32| (taken_by[row_of[z as usize] as usize - 1] == columns, std::cmp::Reverse(count[z as usize]), rank[z as usize]);
            let mut y = open[0];
            for &z in open.iter() {
                if key(z) < key(y) {
                    y = z;
                }
            }
            col_of[y as usize] = columns;
            taken_by[row_of[y as usize] as usize - 1] = columns;
            size += 1;
            // y's partners stay open; y and every other candidate leave
            round += 1;
            let (s, e) = range(y as usize);
            clock.pay((e - s) as u64 + 2 * open.len() as u64)?;
            for &(z, _) in &nbr[s..e] {
                stamp[z as usize] = round;
            }
            for &z in open.iter() {
                if z == y || stamp[z as usize] != round {
                    open_for[z as usize] = 0;
                }
            }
            // the counts of the ones that stay lose the ones that left
            for &z in open.iter() {
                if open_for[z as usize] == 0 {
                    let (s, e) = range(z as usize);
                    clock.pay((e - s) as u64 + 1)?;
                    for &(w, _) in &nbr[s..e] {
                        if open_for[w as usize] == columns {
                            count[w as usize] -= 1;
                        }
                    }
                }
            }
            open.retain(|&z| open_for[z as usize] == columns);
        }
        largest = largest.max(size);
    }
    Ok((col_of, columns as usize, largest))
}

/// The third cover's own room (option `structexclclique`): `units` of work
/// (`structexclcliqueticks` in units), and the solver's clock may not pass
/// `cap`, the run's own limit.
#[derive(Clone, Copy, Debug)]
pub struct Third {
    pub units: u64,
    pub cap: u64,
}

/// The step's third cover (option `structexclclique`, bead
/// SAT-playground-d96.134.4): a clique grown from every row literal that is
/// not failed, and the cliques taken largest first. First, for every pair
/// of partners, how many partners they share. The clique of x starts as
/// {x}; x's partners are then taken in turn, the one that shares the most
/// partners with x first (then the one with the most partners in the
/// graph, then the smaller literal), and each joins the clique when it
/// excludes every member so far. Then the cliques, the largest first (of
/// one size, the one whose members have the fewest partners in all, then
/// the one grown first), each make a column of their literals
/// that have none yet: a column is part of a clique, and every literal is
/// in its own clique. The other two covers start a column from one literal
/// and grow it, so a literal that a large at-most-one constraint holds can
/// go first into a smaller clique that cuts across that constraint; here
/// every literal's clique is known before a column is made. Returns, by
/// literal, its column + 1, the number of columns and the size of the
/// largest.
#[allow(clippy::too_many_arguments)]
fn cover_cliques(f: &Formula, rows: &[u32], row_of: &[u32], row_literals: u64, failed: &[bool], start: &[u32], nbr: &[(u32, u32)], most: usize, clock: &mut Clock) -> Result<(Table<u32>, usize, usize), End> {
    let nl = row_of.len();
    let range = |x: usize| (start[x] as usize, start[x + 1] as usize);
    let deg = |x: usize| (start[x + 1] - start[x]) as u64;
    // the seeds: the rows' literals that are not failed, the one with the
    // most partners first (their rank breaks ties)
    let mut order: Table<u32> = table(clock, row_literals as usize)?;
    clock.pay(sort_cost(row_literals as usize) + 3 * row_literals)?;
    for &i in rows.iter() {
        for &l in f.clause(i as usize) {
            if !failed[code(l)] {
                order.push(code(l) as u32);
            }
        }
    }
    order.sort_unstable_by_key(|&x| (std::cmp::Reverse(start[x as usize + 1] - start[x as usize]), x));
    let mut rank: Table<u32> = table_of(clock, nl, 0)?;
    for (k, &x) in order.iter().enumerate() {
        rank[x as usize] = k as u32;
    }
    // for every pair of partners, the partners they share, at both places
    // of the pair in the lists (each pair counted once)
    let mut stamp: Table<u32> = table_of(clock, nl, 0)?;
    let mut round = 0u32;
    let mut shared: Table<u32> = table_of(clock, nbr.len(), 0)?;
    // (the scan over every literal is paid first: most literals of a formula
    // can have no partner, and the loop skips them)
    clock.pay(nl as u64 + 1)?;
    for x in 0..nl {
        let (s, e) = range(x);
        if s == e {
            continue;
        }
        clock.pay(deg(x) + 1)?;
        round += 1;
        for &(z, _) in &nbr[s..e] {
            stamp[z as usize] = round;
        }
        for k in s..e {
            let z = nbr[k].0 as usize;
            if z <= x {
                continue;
            }
            let (zs, ze) = range(z);
            clock.pay(deg(z) + 2 + (usize::BITS - (ze - zs).leading_zeros()) as u64)?;
            let c = nbr[zs..ze].iter().filter(|&&(w, _)| stamp[w as usize] == round).count() as u32;
            shared[k] = c;
            // (x is in z's list: a pair is in the lists of both its literals)
            if let Ok(at_x) = nbr[zs..ze].binary_search_by_key(&(x as u32), |p| p.0) {
                shared[zs + at_x] = c;
            }
        }
    }
    // by literal: the clique it may still join (the seed's turn, a number
    // that only grows, so that an old turn is never taken for this one)
    let mut open_for: Table<u32> = table_of(clock, nl, 0)?;
    let mut sorted: Table<(u32, u32, u32)> = table(clock, most)?;
    // the cliques, one after the other: clique k is members[at[k]..at[k + 1]]
    let mut members: Table<u32> = table(clock, order.len())?;
    let mut at: Table<u32> = table(clock, order.len() + 1)?;
    at.push(0);
    let mut turn = 0u32;
    for &x in order.iter() {
        let x = x as usize;
        // (the places in `at` are 32 bits wide)
        if members.len() >= (u32::MAX / 4) as usize {
            return Err(clock.end(Why::Size));
        }
        if members.len() == members.capacity() {
            grow(clock, &mut members, 1)?;
        }
        members.push(x as u32);
        let (s, e) = range(x);
        clock.pay(sort_cost(e - s) + 2 * deg(x) + 1)?;
        turn += 1;
        sorted.clear();
        for k in s..e {
            let z = nbr[k].0;
            sorted.push((u32::MAX - shared[k], rank[z as usize], z));
            open_for[z as usize] = turn;
        }
        sorted.sort_unstable();
        let mut i = 0usize;
        while i < sorted.len() {
            let z = sorted[i].2;
            i += 1;
            if open_for[z as usize] != turn {
                continue;
            }
            if members.len() == members.capacity() {
                grow(clock, &mut members, 1)?;
            }
            members.push(z);
            open_for[z as usize] = 0;
            // the partners of x that z does not exclude cannot join
            round += 1;
            let (zs, ze) = range(z as usize);
            clock.pay(deg(z as usize) + (sorted.len() - i) as u64 + 1)?;
            for &(w, _) in &nbr[zs..ze] {
                stamp[w as usize] = round;
            }
            for &(_, _, w) in &sorted[i..] {
                if open_for[w as usize] == turn && stamp[w as usize] != round {
                    open_for[w as usize] = 0;
                }
            }
        }
        at.push(members.len() as u32);
    }
    drop(sorted);
    drop(open_for);
    drop(shared);
    drop(stamp);
    drop(rank);
    // the cliques, the largest first; of one size, the one whose members
    // have the fewest partners in all, then the one grown first. Two
    // cliques of one size can share members: a hole of the formula and a
    // clique of most of the hole and a few literals that exclude much of
    // the graph. The hole's members have fewer partners, and it comes
    // first whatever the literals' numbers (by grown order alone, the
    // other came first when its seed had the most partners; the README,
    // "The third cover", renamed copies)
    let cliques = at.len() - 1;
    let mut by_size: Table<u32> = table(clock, cliques)?;
    let mut weight: Table<u64> = table(clock, cliques)?;
    clock.pay(sort_cost(cliques) + 2 * cliques as u64 + members.len() as u64)?;
    for k in 0..cliques {
        by_size.push(k as u32);
        weight.push(members[at[k] as usize..at[k + 1] as usize].iter().map(|&x| deg(x as usize)).sum());
    }
    by_size.sort_unstable_by_key(|&k| (std::cmp::Reverse(at[k as usize + 1] - at[k as usize]), weight[k as usize], k));
    drop(weight);
    let mut col_of: Table<u32> = table_of(clock, nl, 0)?;
    let mut columns = 0u32;
    let mut largest = 0usize;
    for &k in by_size.iter() {
        let m = &members[at[k as usize] as usize..at[k as usize + 1] as usize];
        clock.pay(m.len() as u64 + 1)?;
        let mut size = 0usize;
        for &x in m {
            if col_of[x as usize] == 0 {
                if size == 0 {
                    columns += 1;
                }
                col_of[x as usize] = columns;
                size += 1;
            }
        }
        largest = largest.max(size);
    }
    Ok((col_of, columns as usize, largest))
}

/// The third cover and its matching, with a room of their own: from here
/// they may do `third.units` units of work, and the solver's clock may not
/// pass `third.cap`. After them the step has the room it had, moved on by
/// what they did, so that the second cover does what it does without them.
/// Returns the matching when it leaves a row out (and `net` has the third
/// cover's columns), None when it leaves none out or the cover ended at its
/// own limit (`end3`): the step then goes on to the second cover. A stop
/// flag or a "no" about memory ends the step, as anywhere in it.
#[allow(clippy::too_many_arguments)]
fn third_cover(f: &Formula, net: &mut Net, row_of: &[u32], row_literals: u64, failed: &[bool], most: usize, third: Third, clock: &mut Clock, res: &mut ExclRes) -> Result<Option<Table<u32>>, End> {
    // (a stop flag that is up already ends the step here)
    clock.poll()?;
    let saved = clock.room.saturating_sub(clock.work);
    let mark = clock.work;
    clock.room_from_here(third.units, third.cap);
    let outcome = (|| -> Result<Option<Table<u32>>, End> {
        clock.step("columns3");
        let (col_of, columns, largest) = cover_cliques(f, &net.rows, row_of, row_literals, failed, &net.start, &net.nbr, most, clock)?;
        (res.columns3, res.largest_column3) = (Some(columns), Some(largest));
        (net.col_of, net.columns) = (col_of, columns);
        clock.step("matching3");
        let (of_col, matched) = matching(f, net, clock)?;
        res.matched3 = Some(matched);
        Ok((matched < net.rows.len()).then_some(of_col))
    })();
    res.units3 = clock.work - mark;
    res.work3 = Some(res.units3 / crate::structpair::UNITS_PER_TICK);
    match outcome {
        Ok(found) => {
            clock.room_from_here(saved, third.cap);
            Ok(found)
        }
        Err(end) => match clock.over {
            Some(Why::Limit) | Some(Why::Size) => {
                // its own limit, or a size its numbers do not hold: the step
                // goes on without it
                res.end3 = Some(if clock.over == Some(Why::Size) { "size" } else { "limit" });
                clock.over = None;
                clock.at = "";
                clock.room_from_here(saved, third.cap);
                Ok(None)
            }
            _ => Err(end),
        },
    }
}

/// The step of option `structexcl` on the formula `f`, up to the tick count
/// `budget`: the matching pass's rows, every row literal probed by unit
/// propagation (src/structexcl.rs), the columns from the file's pairs and the
/// implied ones, two covers (three with `third`, the room of option
/// `structexclclique`), and the matching pass's witness, check and proof.
/// Returns what it found; when that is `refuted`, the empty clause is in
/// `derived` and every line of its proof is in the stage's stream.
pub fn excl_work(f: &Formula, derived: &mut Derived, budget: u64, third: Option<Third>, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) -> ExclRes {
    let mut clock = Clock::new(ticks, stop, short, budget);
    excl_go(f, derived, third, &mut clock)
}

/// `excl_work`, on a clock that is already made.
fn excl_go(f: &Formula, derived: &mut Derived, third: Option<Third>, clock: &mut Clock) -> ExclRes {
    let mut res = ExclRes { status: "none", vars: f.vars.max(0) as usize, clauses: f.len(), ..ExclRes::default() };
    let started = std::time::Instant::now(); // for the debug report alone
    let outcome = excl_steps(f, derived, third, clock, &mut res);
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
    // exactly what the step added to the solver's work clock
    res.work = clock.ticks_done();
    res.units = clock.work;
    if std::env::var_os("SAT_STRUCT_DEBUG").is_some() {
        let mut text = String::new();
        for (i, &(name, at)) in clock.began.iter().enumerate() {
            let end = clock.began.get(i + 1).map_or(clock.work, |next| next.1);
            text.push_str(&format!(" {}={}", name, end - at));
        }
        eprintln!("structexcl: units by step:{} (of all {} units); ms {}", text, clock.work, started.elapsed().as_millis());
    }
    res
}

fn excl_steps(f: &Formula, derived: &mut Derived, third: Option<Third>, clock: &mut Clock, res: &mut ExclRes) -> Result<(), End> {
    // 1 and 2: the matching pass's pairs and rows
    let mut first = Res::default();
    let read = rows(f, clock, &mut first)?;
    (res.pairs, res.rows, res.row_literals) = (first.pairs, first.rows, first.row_literals);
    let Some(Rows { rows, row_of, row_literals, deg }) = read else { return Ok(()) };
    drop(deg);
    // every row literal probed
    let probed = match crate::structexcl::probe(f, &rows, &row_of, clock)? {
        Some(p) => p,
        None => {
            // the units alone run into a conflict: the search refutes it at once
            res.status = "root-conflict";
            return Ok(());
        }
    };
    res.probes = Some(probed.probes);
    res.failed = Some(probed.failed_count);
    res.implied = Some(probed.pairs.len() as u64);
    // 3: the graph of the file's pairs and the implied ones, and the first
    // cover by the matching pass's own rule
    let (start, nbr, most, edges, new_edges) = graph(f, &row_of, &probed, clock)?;
    (res.edges, res.new_edges) = (Some(edges), Some(new_edges));
    let Probed { pairs, failed, .. } = probed;
    drop(pairs);
    clock.step("columns");
    let scratch: Table<u32> = table_of(clock, row_of.len(), 0)?;
    let (col_of, columns, largest) = cover(f, &rows, &row_of, row_literals, scratch, &start, &nbr, most, Some(&failed[..]), clock)?;
    (res.columns, res.largest_column) = (Some(columns), Some(largest));
    let mut net = Net { rows, col_of, columns, start, nbr };
    // 4: the matching
    clock.step("matching");
    let (mut of_col, matched) = matching(f, &net, clock)?;
    res.matched = Some(matched);
    if matched >= net.rows.len() {
        drop(of_col);
        // the third cover (option `structexclclique`), with a room of its
        // own; where its matching leaves no row out, or it ends at its own
        // limit, the second cover follows as without it
        let found = match third {
            Some(third) => third_cover(f, &mut net, &row_of, row_literals, &failed, most, third, clock, res)?,
            None => None,
        };
        if let Some(found) = found {
            of_col = found;
        } else {
            // the second cover, and its matching
            clock.step("columns2");
            let (col_of, columns, largest) = cover_grow(f, &net.rows, &row_of, row_literals, &failed, &net.start, &net.nbr, most, clock)?;
            (res.columns2, res.largest_column2) = (Some(columns), Some(largest));
            (net.col_of, net.columns) = (col_of, columns);
            clock.step("matching2");
            let (again, matched) = matching(f, &net, clock)?;
            res.matched2 = Some(matched);
            if matched >= net.rows.len() {
                return Ok(());
            }
            of_col = again;
        }
    }
    // 5: the witness, its check from the file, and every implied pair and
    // failed literal it uses derived again by propagation over the input
    let wit = witness(f, &net, &of_col, Some(&failed[..]), clock)?;
    drop(of_col);
    drop(net);
    drop(failed);
    drop(row_of);
    if !wit.failed.is_empty() || !wit.implied.is_empty() {
        match recheck(f, &wit, clock)? {
            None => {
                res.status = "root-conflict";
                return Ok(());
            }
            Some(false) => return Err(clock.end(Why::Check)),
            Some(true) => {}
        }
    }
    // 6: the proof
    let lines = prove(derived, &wit, clock)?;
    res.status = "refuted";
    res.witness = Some((wit.rows.len(), wit.first.len() - 1));
    res.witness_implied = Some(wit.implied.len());
    res.witness_failed = Some(wit.failed.len());
    res.proof_lines = Some(lines);
    derived.notes.push(format!(
        "implied pairs: {} rows, {} pairs found by propagation ({} of them no clause of the file); {} of the rows have {} columns between them, refuted",
        res.rows.unwrap_or(0),
        edges,
        new_edges,
        wit.rows.len(),
        wit.first.len() - 1
    ));
    Ok(())
}

/// The step as the stage calls it: `excl_work`, and its line.
pub fn excl_run(f: &Formula, derived: &mut Derived, budget: u64, third: Option<Third>, ticks: &mut u64, stop: &AtomicBool, short: &dyn Fn() -> bool) {
    let res = excl_work(f, derived, budget, third, ticks, stop, short);
    if res.status != "refuted" {
        // what the step cost where it refuted nothing, for the reports
        derived.notes.push(format!("implied pairs: nothing refuted ({}), work {}K", res.status, res.work / 1000));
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

    fn nothing_derived(proof: Option<Writer>) -> Derived {
        Derived { clauses: Vec::new(), proof, refuted: false, notes: Vec::new(), last_var: 0 }
    }

    /// Guests and chairs: guest g may sit on the chairs of `lists[g]`, one
    /// guest a chair. A variable for every allowed pair, numbered guest by
    /// guest; a clause for every guest (first in the file), and "not both"
    /// for every two guests of a chair.
    fn seating(lists: &[Vec<usize>]) -> Vec<Vec<i32>> {
        let mut var = std::collections::BTreeMap::new();
        for (g, list) in lists.iter().enumerate() {
            for &c in list {
                var.insert((g, c), var.len() as i32 + 1);
            }
        }
        let mut clauses: Vec<Vec<i32>> = lists.iter().enumerate().map(|(g, list)| list.iter().map(|&c| var[&(g, c)]).collect()).collect();
        let chairs = lists.iter().flatten().copied().max().map_or(0, |c| c + 1);
        for c in 0..chairs {
            let on: Vec<i32> = (0..lists.len()).filter(|&g| lists[g].contains(&c)).map(|g| var[&(g, c)]).collect();
            for a in 0..on.len() {
                for b in a + 1..on.len() {
                    clauses.push(vec![-on[a], -on[b]]);
                }
            }
        }
        clauses
    }

    /// `guests` guests who may each sit on any of `chairs` chairs.
    fn everyone_anywhere(guests: usize, chairs: usize) -> Vec<Vec<i32>> {
        seating(&vec![(0..chairs).collect::<Vec<usize>>(); guests])
    }

    /// The pass on `clauses` with `room` units of work at the most.
    fn pass_units(clauses: &[Vec<i32>], room: u64, proof: Option<Writer>) -> (Res, Derived) {
        let f = formula(clauses);
        let mut derived = nothing_derived(proof);
        let stop = AtomicBool::new(false);
        let mut ticks = 1000u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.room = room;
        clock.next = STEP.min(room.saturating_add(1));
        let res = go(&f, &mut derived, &mut clock);
        assert_eq!(ticks, 1000 + res.work, "the solver's clock shows the pass's work and nothing else");
        assert_eq!(res.work, res.units / UNITS_PER_TICK);
        assert!(res.units <= room, "{} units of work past a limit of {}", res.units, room);
        assert_eq!(derived.refuted, res.status == "refuted");
        if res.status == "refuted" {
            assert_eq!(derived.clauses, vec![Vec::<i32>::new()], "the empty clause and nothing else");
        } else {
            assert!(derived.clauses.is_empty(), "nothing is derived unless the pass refutes");
        }
        (res, derived)
    }

    fn pass(clauses: &[Vec<i32>]) -> (Res, Derived) {
        pass_units(clauses, u64::MAX, None)
    }

    fn has_model(vars: usize, clauses: &[Vec<i32>]) -> bool {
        assert!(vars <= 22);
        (0u32..1 << vars).any(|m| clauses.iter().all(|c| c.iter().any(|&l| (m >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0))))
    }

    #[test]
    fn one_guest_too_many() {
        // four guests, each with the same three chairs on the list
        let (res, _) = pass(&everyone_anywhere(4, 3));
        assert_eq!(res.status, "refuted");
        assert_eq!((res.pairs, res.candidates, res.rows, res.row_literals), (Some(18), Some(4), Some(4), Some(12)));
        assert_eq!((res.columns, res.largest_column, res.matched, res.witness), (Some(3), Some(4), Some(3), Some((4, 3))));
        for (guests, chairs) in [(2, 1), (6, 5), (9, 8), (9, 4), (30, 29)] {
            let (res, _) = pass(&everyone_anywhere(guests, chairs));
            assert_eq!(res.status, "refuted", "{} guests, {} chairs", guests, chairs);
            assert_eq!((res.rows, res.columns, res.matched), (Some(guests), Some(chairs), Some(chairs)));
            // the search from the first guest without a chair reaches every
            // chair, and the guests on them
            assert_eq!(res.witness, Some((chairs + 1, chairs)));
        }
    }

    #[test]
    fn a_clause_of_two_literals_is_a_pair_whatever_its_signs() {
        // three guests with two chairs each: a guest's clause (a v b) also
        // says "not both" of the opposites of a and b. So the chairs' pair
        // clauses (-a v -c) find partners for their own literals and are
        // rows too, over the opposite literals: five rows in all, and the
        // shortage is still the three guests on their two chairs
        let (res, _) = pass(&everyone_anywhere(3, 2));
        assert_eq!(res.status, "refuted");
        assert_eq!((res.pairs, res.candidates, res.rows, res.row_literals), (Some(9), Some(9), Some(5), Some(10)));
        assert_eq!((res.columns, res.matched, res.witness), (Some(4), Some(4), Some((3, 2))));
        // one of x and y, and not both: two rows, two columns, a model
        let (res, _) = pass(&[vec![1, 2], vec![-1, -2]]);
        assert_eq!((res.status, res.rows, res.columns, res.matched), ("none", Some(2), Some(2), Some(2)));
    }

    #[test]
    fn a_seating_that_fits_is_left_alone() {
        assert_eq!(pass(&everyone_anywhere(2, 2)).0.status, "none");
        for (guests, chairs) in [(3, 3), (5, 5), (5, 9), (30, 30)] {
            let (res, derived) = pass(&everyone_anywhere(guests, chairs));
            assert_eq!(res.status, "none", "{} guests, {} chairs", guests, chairs);
            assert_eq!((res.rows, res.matched, res.witness, res.proof_lines), (Some(guests), Some(guests), None, None));
            assert!(derived.notes.is_empty());
        }
        // a seating the first-come matching gets wrong and the search for a
        // better one puts right: guest 0 may take chair 0 or 1, guest 1 only
        // chair 0, guest 2 chair 1 or 2, guest 3 only chair 1 ... a chain
        let n = 12;
        let lists: Vec<Vec<usize>> = (0..n).map(|g| if g % 2 == 0 { vec![g / 2, g / 2 + 1] } else { vec![g / 2] }).collect();
        // (guests 2k and 2k + 1 both want chair k; 2k may move on to k + 1,
        // where 2k + 2 and 2k + 3 are: every guest but the last pair fits)
        let clauses = seating(&lists);
        let (res, _) = pass(&clauses);
        assert_eq!(has_model(clauses.iter().flatten().map(|l| l.abs()).max().unwrap() as usize, &clauses), res.status != "refuted");
    }

    #[test]
    fn the_shortage_is_found_inside_a_larger_seating() {
        // three guests have three chairs between them and could all sit;
        // guests 3 to 6 know only chairs 3, 4 and 5
        let mut lists = vec![vec![0, 1, 2]; 3];
        lists.extend(vec![vec![3, 4, 5]; 4]);
        let clauses = seating(&lists);
        assert!(!has_model(21, &clauses));
        let (res, _) = pass(&clauses);
        assert_eq!(res.status, "refuted");
        assert_eq!((res.rows, res.columns, res.matched, res.witness), (Some(7), Some(6), Some(6), Some((4, 3))));
        // with a chair of their own for the last guest there is room for all
        lists[6].push(6);
        let clauses = seating(&lists);
        assert!(has_model(22, &clauses));
        assert_eq!(pass(&clauses).0.status, "none");
    }

    #[test]
    fn two_literals_of_a_row_may_share_a_column() {
        // every guest has two variables for every chair ("on it early" and
        // "on it late"), and a chair takes one of all of them
        let (guests, chairs) = (4usize, 3usize);
        let var = |g: usize, c: usize, late: usize| (1 + 2 * (g * chairs + c) + late) as i32;
        let mut clauses: Vec<Vec<i32>> = (0..guests).map(|g| (0..chairs).flat_map(|c| [var(g, c, 0), var(g, c, 1)]).collect()).collect();
        for c in 0..chairs {
            let on: Vec<i32> = (0..guests).flat_map(|g| [var(g, c, 0), var(g, c, 1)]).collect();
            for a in 0..on.len() {
                for b in a + 1..on.len() {
                    clauses.push(vec![-on[a], -on[b]]);
                }
            }
        }
        let (res, _) = pass(&clauses);
        assert_eq!(res.status, "refuted");
        assert_eq!((res.rows, res.columns, res.largest_column, res.witness), (Some(4), Some(3), Some(8), Some((4, 3))));
    }

    #[test]
    fn one_chair_a_guest_does_not_hide_the_shortage() {
        // the seating with "not both" for every two chairs of a guest as
        // well (a guest sits on one chair at most): a guest's own chairs
        // exclude each other now, and a column grown from them alone would
        // be a column for one guest. The columns are still the chairs
        for (guests, chairs) in [(4usize, 3usize), (9, 8), (16, 15)] {
            let mut clauses = everyone_anywhere(guests, chairs);
            for g in 0..guests {
                for a in 0..chairs {
                    for b in a + 1..chairs {
                        clauses.push(vec![-((g * chairs + a + 1) as i32), -((g * chairs + b + 1) as i32)]);
                    }
                }
            }
            let (res, _) = pass(&clauses);
            assert_eq!((res.status, res.rows, res.columns, res.largest_column), ("refuted", Some(guests), Some(chairs), Some(guests)), "{} guests", guests);
            assert_eq!(res.witness, Some((chairs + 1, chairs)));
            // and with a chair for everyone nothing is refuted
            let mut fits = everyone_anywhere(chairs, chairs);
            for g in 0..chairs {
                for a in 0..chairs {
                    for b in a + 1..chairs {
                        fits.push(vec![-((g * chairs + a + 1) as i32), -((g * chairs + b + 1) as i32)]);
                    }
                }
            }
            assert_eq!(pass(&fits).0.status, "none", "{} guests on {} chairs", chairs, chairs);
        }
    }

    #[test]
    fn signs_and_the_order_of_the_file_do_not_matter() {
        let plain = everyone_anywhere(5, 4);
        let (want, _) = pass(&plain);
        assert_eq!(want.status, "refuted");
        // every third variable stands for its opposite, the clauses are in
        // another order and so are the literals inside them
        let flip = |l: i32| if l.abs() % 3 == 0 { -l } else { l };
        let mut other: Vec<Vec<i32>> = plain.iter().map(|c| c.iter().rev().map(|&l| flip(l)).collect()).collect();
        other.reverse();
        let (res, _) = pass(&other);
        assert_eq!((res.status, res.rows, res.columns, res.matched, res.witness), (want.status, want.rows, want.columns, want.matched, want.witness));
    }

    #[test]
    fn what_is_no_row_and_no_pair() {
        // a guest with one chair is a row of one literal
        let (res, _) = pass(&seating(&[vec![0], vec![0]]));
        assert_eq!((res.status, res.rows, res.witness), ("refuted", Some(2), Some((2, 1))));
        // a literal that nothing excludes could always be the true one: the
        // guest with a chair of their own is no row, and the other three
        // still have two chairs
        let mut lists = vec![vec![0, 1, 2]; 4];
        lists.push(vec![0, 1, 9]);
        let (res, _) = pass(&seating(&lists));
        assert_eq!((res.status, res.candidates, res.rows), ("refuted", Some(4), Some(4)));
        // ... and with that guest as the fourth, nothing is left to refute
        let (res, _) = pass(&seating(&[vec![0, 1, 2], vec![0, 1, 2], vec![0, 1, 2], vec![0, 1, 9]]));
        assert_eq!((res.status, res.candidates), ("none", Some(3)));
        // a clause with a literal twice is no row and no pair (its line in
        // the proof would count the literal twice), nor is one with x and
        // not x
        let mut clauses = everyone_anywhere(4, 3);
        clauses[0] = vec![1, 2, 3, 3];
        let (res, _) = pass(&clauses);
        assert_eq!((res.status, res.candidates), ("none", Some(3)));
        let mut clauses = everyone_anywhere(4, 3);
        let k = clauses.iter().position(|c| c == &vec![-1, -4]).unwrap();
        clauses[k] = vec![-1, -4, -4];
        let (res, _) = pass(&clauses);
        assert_eq!((res.status, res.pairs, res.columns), ("none", Some(17), Some(4)));
        let mut clauses = everyone_anywhere(4, 3);
        clauses.push(vec![1, -1]);
        clauses.push(vec![-1, -1]);
        let (res, _) = pass(&clauses);
        assert_eq!((res.status, res.pairs), ("refuted", Some(18)));
        // a pair clause twice is one exclusion, a row twice is one row
        let mut clauses = everyone_anywhere(4, 3);
        clauses.extend(everyone_anywhere(4, 3));
        let (res, _) = pass(&clauses);
        assert_eq!((res.status, res.pairs, res.candidates, res.rows, res.witness), ("refuted", Some(36), Some(8), Some(4), Some((4, 3))));
        // no clause, no pair, an empty clause
        assert_eq!(pass(&[]).0.status, "none");
        assert_eq!(pass(&[vec![1, 2, 3]]).0.status, "none");
        assert_eq!(pass(&[vec![], vec![1, 2], vec![-1, -2]]).0.status, "none");
    }

    #[test]
    fn the_line() {
        let (res, _) = pass(&everyone_anywhere(4, 3));
        assert!(
            res.line().starts_with("c structmatch status=refuted vars=12 clauses=22 pairs=18 candidates=4 rows=4 row_literals=12 columns=3 largest_column=4 matched=3 witness_rows=4 witness_columns=3 proof_lines=0 work="),
            "{}",
            res.line()
        );
        let (res, _) = pass(&everyone_anywhere(3, 3));
        assert!(res.line().starts_with("c structmatch status=none vars=9 clauses=12 pairs=9 candidates=3 rows=3 row_literals=9 columns=3 largest_column=3 matched=3 work="), "{}", res.line());
        // a pass that ended early says where, and only how far it came
        let (res, _) = pass_units(&everyone_anywhere(3, 2), 20, None);
        assert!(res.line().starts_with("c structmatch status=limit where="), "{}", res.line());
        assert!(!res.line().contains(" matched=") && !res.line().contains(" witness_rows="), "{}", res.line());
    }

    #[test]
    fn a_raised_stop_flag_ends_the_pass_with_nothing_derived() {
        let f = formula(&everyone_anywhere(40, 39));
        for (memory, want) in [(false, "stopped"), (true, "no-room")] {
            let mut derived = nothing_derived(None);
            let stop = AtomicBool::new(true);
            let mut ticks = 0u64;
            let short = move || memory;
            let res = work(&f, &mut derived, u64::MAX, &Tight::OFF, &mut ticks, &stop, &short);
            assert_eq!(res.status, want);
            assert!(!derived.refuted && derived.clauses.is_empty());
            assert!(res.units <= 2 * STEP, "ended {} units after the flag went up", res.units);
        }
    }

    /// Every limit from nothing to the pass's whole work, `stride` units
    /// apart: the pass says `limit` and has derived nothing, or it says what
    /// it says with no limit, with every count the same.
    fn sweep(clauses: &[Vec<i32>], stride: u64, what: &str) {
        let (full, _) = pass(clauses);
        assert!(matches!(full.status, "refuted" | "none"), "{}: {}", what, full.status);
        let mut whole_from = None;
        let mut room = 0u64;
        loop {
            let (res, derived) = pass_units(clauses, room, None);
            if res.status == "limit" {
                assert!(whole_from.is_none(), "{}: cut at {} units after {:?} sufficed", what, room, whole_from);
                assert!(!derived.refuted && derived.clauses.is_empty(), "{}: something derived at a limit of {}", what, room);
                assert!(room < full.units, "{}: cut with room for all of it ({} of {})", what, room, full.units);
            } else {
                assert_eq!(res, full, "{}: a limit of {} units", what, room);
                assert!(room >= full.units, "{}: the whole result with {} units of {}", what, room, full.units);
                whole_from.get_or_insert(room);
            }
            if room > full.units + stride {
                break;
            }
            room += stride;
        }
        assert!(whole_from.is_some(), "{}", what);
    }

    #[test]
    fn every_limit_gives_the_limit_or_the_whole_result() {
        // unit by unit on the smallest toys of each outcome
        sweep(&everyone_anywhere(3, 2), 1, "three guests, two chairs");
        sweep(&everyone_anywhere(3, 3), 1, "three guests, three chairs");
        sweep(&seating(&[vec![0, 1], vec![0], vec![1, 2], vec![1], vec![2, 3], vec![2]]), 1, "a chain that fits");
        sweep(&seating(&[vec![0, 1], vec![0], vec![1, 2], vec![1], vec![2], vec![2]]), 1, "a chain that does not");
        sweep(&[vec![1, 2, 3]], 1, "no pair");
        // in steps on larger ones (the steps share no factor with 8 or 4,096)
        sweep(&everyone_anywhere(9, 8), 7, "nine guests");
        sweep(&everyone_anywhere(12, 12), 37, "twelve guests who fit");
        sweep(&everyone_anywhere(25, 24), 1009, "twenty-five guests");
    }

    #[test]
    fn large_pieces_of_work_are_paid_before_they_are_done() {
        // the kinds of formula a limit can be slipped past: one clause of
        // 100,000 literals beside a small seating; 100,000 copies of one
        // pair clause; a seating whose variables are numbered from 300,001
        // (huge tables, little formula); one chair for 300 guests (a column
        // of 300, and its 44,850 pair clauses in the proof)
        let mut wide = everyone_anywhere(3, 2);
        wide.push((7..=100_006).collect());
        let mut copies = everyone_anywhere(3, 2);
        copies.extend(std::iter::repeat(vec![-1, -3]).take(100_000));
        let high: Vec<Vec<i32>> = everyone_anywhere(3, 2).iter().map(|c| c.iter().map(|&l| if l > 0 { l + 300_000 } else { l - 300_000 }).collect()).collect();
        let crowd = everyone_anywhere(300, 1);
        for (clauses, what) in [(&wide, "one long clause"), (&copies, "many copies"), (&high, "high variable numbers"), (&crowd, "one chair for 300")] {
            let (full, _) = pass(clauses);
            assert_eq!(full.status, "refuted", "{}", what);
            for step in 0..=40u64 {
                // from nothing to a little past the whole work
                let room = full.units / 39 * step;
                let (res, derived) = pass_units(clauses, room, None);
                if res.status == "limit" {
                    assert!(!derived.refuted && derived.clauses.is_empty(), "{}", what);
                    assert!(room < full.units, "{}: cut with room for all of it", what);
                } else {
                    assert_eq!(res, full, "{}: a limit of {} units of {}", what, room, full.units);
                }
            }
        }
        // the high numbers do not change what is found
        let (plain, _) = pass(&everyone_anywhere(3, 2));
        let (moved, _) = pass(&high);
        assert_eq!((moved.status, moved.rows, moved.columns, moved.witness), (plain.status, plain.rows, plain.columns, plain.witness));
    }

    #[test]
    fn the_same_formula_costs_the_same_every_time() {
        let clauses = everyone_anywhere(20, 19);
        let (first, _) = pass(&clauses);
        for _ in 0..3 {
            assert_eq!(pass(&clauses).0, first);
        }
    }

    fn scratch_file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("sat13-structmatch-{}-{}.pbp", std::process::id(), name))
    }

    #[test]
    fn the_proof_is_written_only_for_a_refutation() {
        // three guests and two chairs: the rows are clauses 1 to 3 of the
        // file, chair 0's pairs clauses 4 to 6, chair 1's 7 to 9
        let path = scratch_file("refuted");
        let clauses = everyone_anywhere(3, 2);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (res, mut derived) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!((res.status, res.proof_lines), ("refuted", Some(4)));
        let text = std::fs::read_to_string(&path).unwrap();
        // each chair's "at most one of three" from its three pairs, then the
        // three guests and the two chairs added up, then the empty clause
        assert_eq!(text, "pseudo-Boolean proof version 3.0\npol 4 1 * 5 + 6 + 2 d ;\npol 7 1 * 8 + 9 + 2 d ;\npol 1 2 + 3 + 10 + 11 + ;\nrup >= 1 ;\n");
        drop(derived.proof.take());
        // a chair with one guest of the witness: the opposite literal's axiom
        let lone = seating(&[vec![0], vec![0]]);
        let w = Writer::create(path.to_str().unwrap(), lone.len() as u64).unwrap();
        let (res, mut derived) = pass_units(&lone, u64::MAX, Some(w));
        assert_eq!((res.status, res.proof_lines), ("refuted", Some(2)));
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\npol 1 2 + 3 + ;\nrup >= 1 ;\n");
        drop(derived.proof.take());
        // nothing found, and every limit short of the whole work: only the
        // stage's heading is in the file
        let (full, _) = pass(&clauses);
        for (clauses, room) in [(everyone_anywhere(3, 3), u64::MAX), (everyone_anywhere(3, 2), full.units - 1), (everyone_anywhere(3, 2), full.units / 2)] {
            let path = scratch_file("not-refuted");
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (res, mut derived) = pass_units(&clauses, room, Some(w));
            assert_ne!(res.status, "refuted");
            drop(derived.proof.take());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "status {}", res.status);
            let _ = std::fs::remove_file(&path);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_work_is_the_same_with_a_proof_file_and_without() {
        let path = scratch_file("same-work");
        for clauses in [everyone_anywhere(3, 2), everyone_anywhere(12, 11), everyone_anywhere(5, 5)] {
            let (plain, _) = pass(&clauses);
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (with, mut derived) = pass_units(&clauses, u64::MAX, Some(w));
            drop(derived.proof.take());
            assert_eq!((with.status, with.units, with.witness), (plain.status, plain.units, plain.witness));
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_proof_line_that_cannot_be_written_means_no_refutation() {
        // a file that takes no byte: the lines sit in the writer's buffer
        // until the pass sends them, and that fails
        let clauses = everyone_anywhere(3, 2);
        let w = Writer::create("/dev/full", clauses.len() as u64).expect("/dev/full opens");
        let (res, derived) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!((res.status, res.place), ("proof-failed", "proof"), "{}", res.line());
        assert!(derived.proof.as_ref().unwrap().failed, "and the stage is told");
        assert_eq!((res.witness, res.proof_lines), (None, None));
        // a writer that failed before the pass: nothing is tried
        let mut w = Writer::create("/dev/full", clauses.len() as u64).unwrap();
        w.failed = true;
        let (res, _) = pass_units(&clauses, u64::MAX, Some(w));
        assert_eq!(res.status, "proof-failed");
    }

    /// A small generator of numbers, the same on every run.
    struct Dice(u64);
    impl Dice {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % n
        }
    }

    /// The largest matching of a seating, the plain way: a path for one
    /// guest at a time.
    fn largest_matching(lists: &[Vec<usize>]) -> usize {
        fn seat(g: usize, lists: &[Vec<usize>], holder: &mut Vec<Option<usize>>, seen: &mut Vec<bool>) -> bool {
            for &c in &lists[g] {
                if seen[c] {
                    continue;
                }
                seen[c] = true;
                if holder[c].is_none() || seat(holder[c].unwrap(), lists, holder, seen) {
                    holder[c] = Some(g);
                    return true;
                }
            }
            false
        }
        let chairs = lists.iter().flatten().copied().max().map_or(0, |c| c + 1);
        let mut holder = vec![None; chairs];
        (0..lists.len()).filter(|&g| seat(g, lists, &mut holder, &mut vec![false; chairs])).count()
    }

    #[test]
    fn the_matching_is_the_largest() {
        // random seatings where every chair on a list is on two lists at
        // least and no list has two chairs (so the guests are the rows and
        // the chairs the columns): the pass matches as many as the plain
        // way, and refutes exactly when a guest is left over
        let mut dice = Dice(7);
        let (mut short, mut fit) = (0, 0);
        for round in 0..4000 {
            let guests = 2 + dice.below(40);
            // every other round with about a chair a guest and longer lists:
            // those mostly fit
            let roomy = round % 2 == 1;
            let chairs = if roomy { guests.saturating_sub(dice.below(3)).max(1) } else { 1 + dice.below(guests + 3) };
            let mut lists: Vec<Vec<usize>> = Vec::new();
            for _ in 0..guests {
                let mut list: Vec<usize> = (0..if roomy { 3 + dice.below(4) } else { 1 + dice.below(5) }).map(|_| dice.below(chairs)).collect();
                list.sort_unstable();
                list.dedup();
                lists.push(list);
            }
            let mut on = vec![0usize; chairs];
            for c in lists.iter().flatten() {
                on[*c] += 1;
            }
            if on.iter().any(|&n| n == 1) || lists.iter().any(|l| l.len() == 2) {
                continue;
            }
            let best = largest_matching(&lists);
            let (res, _) = pass(&seating(&lists));
            assert_eq!((res.rows, res.matched), (Some(guests), Some(best)), "{:?}", lists);
            assert_eq!(res.status == "refuted", best < guests, "{:?}", lists);
            if best < guests {
                short += 1;
                let (rows, columns) = res.witness.unwrap();
                assert!(columns < rows);
            } else {
                fit += 1;
            }
        }
        assert!(short > 100 && fit > 50, "{} short, {} that fit", short, fit);
    }

    #[test]
    fn what_the_pass_refutes_has_no_model() {
        // small seatings, spoiled: pair clauses left out, clauses of any
        // kind put in, variables standing for their opposites. Whatever the
        // pass makes of them, a formula it refutes has no model
        let mut dice = Dice(11);
        let (mut refuted, mut with_model, mut without) = (0, 0, 0);
        for round in 0..4000 {
            let guests = 2 + dice.below(4);
            let chairs = 1 + dice.below(4);
            let lists: Vec<Vec<usize>> = (0..guests)
                .map(|_| {
                    let mut list: Vec<usize> = (0..1 + dice.below(3)).map(|_| dice.below(chairs)).collect();
                    list.sort_unstable();
                    list.dedup();
                    list
                })
                .collect();
            let mut clauses = seating(&lists);
            let vars = clauses.iter().flatten().map(|l| l.abs()).max().unwrap() as usize + dice.below(2);
            if round % 3 != 0 {
                for _ in 0..dice.below(3) {
                    let k = dice.below(clauses.len());
                    clauses.remove(k);
                }
                for _ in 0..dice.below(4) {
                    let len = 1 + dice.below(3);
                    let c: Vec<i32> = (0..len).map(|_| (1 + dice.below(vars) as i32) * if dice.below(2) == 0 { 1 } else { -1 }).collect();
                    clauses.push(c);
                }
                let flipped: Vec<bool> = (0..=vars).map(|_| dice.below(4) == 0).collect();
                for c in clauses.iter_mut() {
                    for l in c.iter_mut() {
                        if flipped[l.unsigned_abs() as usize] {
                            *l = -*l;
                        }
                    }
                    let k = dice.below(c.len().max(1));
                    c.rotate_left(k);
                }
                for i in (1..clauses.len()).rev() {
                    clauses.swap(i, dice.below(i + 1));
                }
            }
            if clauses.is_empty() {
                continue;
            }
            let model = has_model(vars, &clauses);
            let (res, _) = pass(&clauses);
            assert!(matches!(res.status, "refuted" | "none"), "{}: {:?}", res.status, clauses);
            if res.status == "refuted" {
                assert!(!model, "refuted, and it has a model: {:?}", clauses);
                refuted += 1;
            } else if model {
                with_model += 1;
            } else {
                without += 1;
            }
        }
        assert!(refuted > 300 && with_model > 300 && without > 100, "{} refuted, {} with a model, {} without one and not refuted", refuted, with_model, without);
    }

    // -----------------------------------------------------------------------
    // the step with the implied pairs (option structexcl)
    // -----------------------------------------------------------------------

    /// The step on `clauses` with `room` units of work at the most.
    fn excl_units(clauses: &[Vec<i32>], room: u64, proof: Option<Writer>) -> (ExclRes, Derived) {
        excl_third(clauses, room, proof, None)
    }

    /// `excl_units`, with the third cover's room (option `structexclclique`).
    fn excl_third(clauses: &[Vec<i32>], room: u64, proof: Option<Writer>, third: Option<Third>) -> (ExclRes, Derived) {
        let f = formula(clauses);
        let mut derived = nothing_derived(proof);
        let stop = AtomicBool::new(false);
        let mut ticks = 1000u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        clock.room = room;
        clock.next = STEP.min(room.saturating_add(1));
        let res = excl_go(&f, &mut derived, third, &mut clock);
        assert_eq!(ticks, 1000 + res.work, "the solver's clock shows the step's work and nothing else");
        assert_eq!(res.work, res.units / UNITS_PER_TICK);
        // (the third cover's room is on top of the step's)
        let most = room.saturating_add(third.map_or(0, |t| t.units));
        assert!(res.units <= most, "{} units of work past a limit of {}", res.units, most);
        assert_eq!(derived.refuted, res.status == "refuted");
        if res.status == "refuted" {
            assert_eq!(derived.clauses, vec![Vec::<i32>::new()], "the empty clause and nothing else");
        } else {
            assert!(derived.clauses.is_empty(), "nothing is derived unless the step refutes");
        }
        (res, derived)
    }

    fn excl(clauses: &[Vec<i32>]) -> (ExclRes, Derived) {
        excl_units(clauses, u64::MAX, None)
    }

    /// "At most one of `lits`" in one of three encodings: 0 every pair, 1 a
    /// sequential counter, 2 split in two halves joined by one auxiliary
    /// variable. Auxiliary variables are taken from `next`.
    fn at_most_one(lits: &[i32], how: u8, next: &mut i32, out: &mut Vec<Vec<i32>>) {
        let pairwise = |lits: &[i32], out: &mut Vec<Vec<i32>>| {
            for a in 0..lits.len() {
                for b in a + 1..lits.len() {
                    out.push(vec![-lits[a], -lits[b]]);
                }
            }
        };
        let n = lits.len();
        match how {
            0 => pairwise(lits, out),
            1 => {
                // s_i: one of the first i is true
                let s: Vec<i32> = (0..n - 1).map(|k| *next + k as i32).collect();
                *next += n as i32 - 1;
                out.push(vec![-lits[0], s[0]]);
                for i in 1..n - 1 {
                    out.push(vec![-lits[i], s[i]]);
                    out.push(vec![-s[i - 1], s[i]]);
                    out.push(vec![-lits[i], -s[i - 1]]);
                }
                out.push(vec![-lits[n - 1], -s[n - 2]]);
            }
            _ => {
                let t = *next;
                *next += 1;
                let k = n / 2;
                let mut left: Vec<i32> = lits[..k].to_vec();
                left.push(t);
                let mut right: Vec<i32> = vec![-t];
                right.extend_from_slice(&lits[k..]);
                pairwise(&left, out);
                pairwise(&right, out);
            }
        }
    }

    /// Pigeons and holes: a row for every pigeon over its literals x(p, h) =
    /// 1 + p * holes + h (first in the file), and every hole's "at most one"
    /// written as `how[h]` says. Returns the clauses and the variables.
    fn holes(pigeons: usize, how: &[u8]) -> (Vec<Vec<i32>>, usize) {
        let holes = how.len();
        let x = |p: usize, h: usize| (1 + p * holes + h) as i32;
        let mut clauses: Vec<Vec<i32>> = (0..pigeons).map(|p| (0..holes).map(|h| x(p, h)).collect()).collect();
        let mut next = (pigeons * holes) as i32 + 1;
        for (h, &w) in how.iter().enumerate() {
            let lits: Vec<i32> = (0..pigeons).map(|p| x(p, h)).collect();
            at_most_one(&lits, w, &mut next, &mut clauses);
        }
        (clauses, next as usize - 1)
    }

    #[test]
    fn at_most_one_constraints_written_with_auxiliary_variables_are_found() {
        // four pigeons, three holes: hole 1 pairwise, hole 2 a counter, hole
        // 3 split. The matching pass sees hole 1 alone and matches every
        // row; the step finds the other two and refutes
        for how in [vec![0u8, 1, 2], vec![1, 1, 1], vec![2, 2, 1], vec![1, 2, 0]] {
            let (clauses, vars) = holes(how.len() + 1, &how);
            assert!(!has_model(vars, &clauses), "{:?}", how);
            let (plain, _) = pass(&clauses);
            assert_eq!(plain.status, "none", "{:?}: the matching pass alone: {}", how, plain.line());
            let (res, _) = excl(&clauses);
            assert_eq!(res.status, "refuted", "{:?}: {}", how, res.line());
            assert_eq!(res.witness, Some((how.len() + 1, how.len())), "{:?}: {}", how, res.line());
            assert!(res.witness_implied.unwrap() > 0 || how == vec![0, 0, 0], "{:?}: {}", how, res.line());
            assert_eq!(res.witness_failed, Some(0), "{:?}", how);
            // as many pigeons as holes: a model, and the step says so
            let (fits, vars) = holes(how.len(), &how);
            assert!(has_model(vars, &fits));
            let (res, _) = excl(&fits);
            assert_eq!(res.status, "none", "{:?}: {}", how, res.line());
            assert_eq!(res.matched.or(res.matched2), res.rows, "{:?}", how);
        }
        // larger: twelve pigeons, eleven holes in every encoding
        let how: Vec<u8> = (0..11).map(|h| (h % 3) as u8).collect();
        let (clauses, _) = holes(12, &how);
        let (res, _) = excl(&clauses);
        assert_eq!((res.status, res.witness), ("refuted", Some((12, 11))), "{}", res.line());
        let (fits, _) = holes(11, &how);
        assert_eq!(excl(&fits).0.status, "none");
    }

    #[test]
    fn a_failed_literal_leaves_its_row() {
        // four guests on three chairs; guest 0 may also take z, and z implies
        // t and not t: z is false in every model. The matching pass gives z a
        // column of its own and seats everyone; the step drops it
        let mut clauses = everyone_anywhere(4, 3);
        let (z, t) = (13, 14);
        clauses[0].push(z);
        clauses.push(vec![-z, t]);
        clauses.push(vec![-z, -t]);
        assert!(!has_model(14, &clauses));
        assert_eq!(pass(&clauses).0.status, "none");
        let (res, _) = excl(&clauses);
        assert_eq!(res.status, "refuted", "{}", res.line());
        assert_eq!((res.failed, res.witness, res.witness_failed, res.witness_implied), (Some(1), Some((4, 3)), Some(1), Some(0)), "{}", res.line());
        // a guest whose every chair fails: the witness is that guest alone,
        // with no column at all
        let mut clauses = vec![vec![1, 2, 3], vec![4, 5]];
        for (v, w) in [(1, 6), (2, 7), (3, 8)] {
            clauses.push(vec![-v, w]);
            clauses.push(vec![-v, -w]);
        }
        clauses.push(vec![-4, -5]);
        assert!(!has_model(8, &clauses));
        let (res, _) = excl(&clauses);
        assert_eq!((res.status, res.witness, res.witness_failed), ("refuted", Some((1, 0)), Some(3)), "{}", res.line());
    }

    #[test]
    fn pairs_between_columns_do_not_split_them() {
        // the generator of the mutilated chessboards adds "not both" pairs
        // between literals of different columns (to break symmetries; they
        // are no consequence of the formula). The matching pass's rule then
        // grows a column by such a partner first. Random such pairs on n + 1
        // guests and n chairs: the step's second rule refutes where the
        // first does not, and never where there is a model
        let mut dice = Dice(5);
        let (mut steps, mut only_step, mut tried) = (0, 0, 0);
        for round in 0..600 {
            let chairs = 3 + round % 3;
            let guests = chairs + if round % 4 == 0 { 0 } else { 1 };
            let x = |g: usize, c: usize| (1 + g * chairs + c) as i32;
            let mut clauses = everyone_anywhere(guests, chairs);
            for _ in 0..1 + dice.below(2 * guests) {
                let (g, h) = (dice.below(guests), dice.below(guests));
                let (c, d) = (dice.below(chairs), dice.below(chairs));
                if g != h && c != d {
                    clauses.push(vec![-x(g, c), -x(h, d)]);
                }
            }
            let vars = guests * chairs;
            let model = vars <= 22 && has_model(vars, &clauses);
            tried += 1;
            let (res, _) = excl(&clauses);
            if res.status == "refuted" {
                assert!(vars > 22 || !model, "refuted with a model: {:?}", clauses);
                steps += 1;
                if pass(&clauses).0.status != "refuted" {
                    only_step += 1;
                }
            }
        }
        assert!(steps > 300 && only_step > 10, "{} of {} refuted, {} of them by the step alone", steps, tried, only_step);
    }

    #[test]
    fn the_check_turns_down_a_pair_that_does_not_follow() {
        // three guests on two chairs, with the pair of guests 0 and 1 on
        // chair 0 left out of the file: there is a model now. A graph that
        // claims that pair anyway (as a wrong probing would) gives a
        // witness, and the check by propagation over the input turns it down
        let mut clauses = everyone_anywhere(3, 2);
        let gone = clauses.iter().position(|c| c == &vec![-1, -3]).unwrap();
        clauses.remove(gone);
        assert!(has_model(6, &clauses));
        let f = formula(&clauses);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = || false;
        let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
        let mut first = Res::default();
        let Rows { rows, row_of, row_literals, .. } = rows(&f, &mut clock, &mut first).unwrap().unwrap();
        let nl = row_of.len();
        let mut failed: Table<bool> = table_of(&mut clock, nl, false).unwrap();
        let mut pairs: Table<(u32, u32)> = table(&mut clock, 1).unwrap();
        pairs.push((code(1) as u32, code(3) as u32));
        let probed = Probed { pairs, failed: std::mem::replace(&mut failed, Table::new()), probes: 0, failed_count: 0 };
        let (start, nbr, most, _, new_edges) = graph(&f, &row_of, &probed, &mut clock).unwrap();
        assert_eq!(new_edges, 1);
        let scratch: Table<u32> = table_of(&mut clock, nl, 0).unwrap();
        let (col_of, columns, _) = cover(&f, &rows, &row_of, row_literals, scratch, &start, &nbr, most, Some(&probed.failed[..]), &mut clock).unwrap();
        let net = Net { rows, col_of, columns, start, nbr };
        let (of_col, matched) = matching(&f, &net, &mut clock).unwrap();
        assert!(matched < net.rows.len(), "the false pair makes the matching short");
        let wit = witness(&f, &net, &of_col, Some(&probed.failed[..]), &mut clock).unwrap();
        assert_eq!(wit.implied.len(), 1);
        assert_eq!(recheck(&f, &wit, &mut clock).unwrap(), Some(false), "the check took a pair that does not follow");
        // and a failed literal that does not fail is turned down too (guest 0
        // on chair 0 has a model now); one that fails is taken (guest 2 on
        // chair 0 leaves guests 0 and 1 the one chair 1)
        let mut wit = wit;
        wit.implied.clear();
        wit.failed.push(code(1) as u32);
        assert_eq!(recheck(&f, &wit, &mut clock).unwrap(), Some(false));
        wit.failed[0] = code(5) as u32;
        assert_eq!(recheck(&f, &wit, &mut clock).unwrap(), Some(true));
        // a pair that is a clause of the file is taken
        wit.failed.clear();
        wit.implied.push((code(1) as u32, code(5) as u32));
        assert_eq!(recheck(&f, &wit, &mut clock).unwrap(), Some(true));
    }

    #[test]
    fn the_step_refutes_only_what_has_no_model() {
        // small formulas of rows and hidden at-most-one constraints, spoiled:
        // clauses left out, clauses of any kind put in, variables flipped,
        // the order shuffled. Whatever the step makes of them, a formula it
        // refutes has no model (and with no proof file its own check is all
        // there is)
        let mut dice = Dice(23);
        let (mut refuted, mut with_model, mut without) = (0, 0, 0);
        for round in 0..3000 {
            let holes_n = 1 + dice.below(3);
            let how: Vec<u8> = (0..holes_n).map(|_| dice.below(3) as u8).collect();
            let pigeons = 2 + dice.below(3);
            let (mut clauses, vars) = holes(pigeons, &how);
            if vars > 18 {
                continue;
            }
            if round % 3 != 0 {
                for _ in 0..dice.below(3) {
                    let k = dice.below(clauses.len());
                    clauses.remove(k);
                }
                for _ in 0..dice.below(4) {
                    let len = 1 + dice.below(3);
                    let c: Vec<i32> = (0..len).map(|_| (1 + dice.below(vars) as i32) * if dice.below(2) == 0 { 1 } else { -1 }).collect();
                    clauses.push(c);
                }
                let flipped: Vec<bool> = (0..=vars).map(|_| dice.below(4) == 0).collect();
                for c in clauses.iter_mut() {
                    for l in c.iter_mut() {
                        if flipped[l.unsigned_abs() as usize] {
                            *l = -*l;
                        }
                    }
                    let k = dice.below(c.len().max(1));
                    c.rotate_left(k);
                }
                for i in (1..clauses.len()).rev() {
                    clauses.swap(i, dice.below(i + 1));
                }
            }
            if clauses.is_empty() {
                continue;
            }
            let model = has_model(vars, &clauses);
            let (res, _) = excl(&clauses);
            assert!(matches!(res.status, "refuted" | "none" | "root-conflict"), "{}: {:?}", res.line(), clauses);
            if res.status == "refuted" {
                assert!(!model, "refuted, and it has a model: {:?}\n{}", clauses, res.line());
                refuted += 1;
            } else if model {
                with_model += 1;
            } else {
                without += 1;
            }
        }
        assert!(refuted > 300 && with_model > 300 && without > 50, "{} refuted, {} with a model, {} without one and not refuted", refuted, with_model, without);
    }

    /// Every limit from nothing to the step's whole work, `stride` units
    /// apart: the step says `limit` and has derived nothing, or it says what
    /// it says with no limit, with every count the same.
    fn excl_sweep(clauses: &[Vec<i32>], stride: u64, what: &str) {
        let (full, _) = excl(clauses);
        assert!(matches!(full.status, "refuted" | "none"), "{}: {}", what, full.line());
        let mut whole_from = None;
        let mut room = 0u64;
        loop {
            let (res, derived) = excl_units(clauses, room, None);
            if res.status == "limit" {
                assert!(whole_from.is_none(), "{}: cut at {} units after {:?} sufficed", what, room, whole_from);
                assert!(!derived.refuted && derived.clauses.is_empty(), "{}: something derived at a limit of {}", what, room);
                assert!(room < full.units, "{}: cut with room for all of it ({} of {})", what, room, full.units);
            } else {
                assert_eq!(res, full, "{}: a limit of {} units", what, room);
                whole_from.get_or_insert(room);
            }
            if room > full.units + stride {
                break;
            }
            room += stride;
        }
        assert_eq!(whole_from.map(|r| r >= full.units), Some(true), "{}", what);
    }

    #[test]
    fn every_limit_gives_the_step_its_limit_or_its_whole_result() {
        let (counter, _) = holes(4, &[0, 1, 2]);
        excl_sweep(&counter, 1, "four pigeons, three holes in three encodings");
        let (fits, _) = holes(3, &[0, 1, 2]);
        excl_sweep(&fits, 1, "three pigeons, three holes");
        let mut failed = everyone_anywhere(4, 3);
        failed[0].push(13);
        failed.push(vec![-13, 14]);
        failed.push(vec![-13, -14]);
        excl_sweep(&failed, 1, "a failed literal");
        excl_sweep(&[vec![1, 2, 3]], 1, "no pair");
        let how: Vec<u8> = (0..11).map(|h| (h % 3) as u8).collect();
        let (large, _) = holes(12, &how);
        excl_sweep(&large, 97, "twelve pigeons");
    }

    #[test]
    fn large_pieces_of_the_step_are_paid_before_they_are_done() {
        // one clause of 100,000 literals beside the toy; 100,000 copies of a
        // pair clause; the toy's variables numbered from 300,001
        let (toy, _) = holes(4, &[0, 1, 2]);
        let mut wide = toy.clone();
        wide.push((100..100_100).collect());
        let mut copies = toy.clone();
        copies.extend(std::iter::repeat(vec![-1, -4]).take(100_000));
        let high: Vec<Vec<i32>> = toy.iter().map(|c| c.iter().map(|&l| l + l.signum() * 300_000).collect()).collect();
        for (clauses, what) in [(&wide, "one long clause"), (&copies, "many copies"), (&high, "high variable numbers")] {
            let (full, _) = excl(clauses);
            assert_eq!(full.status, "refuted", "{}: {}", what, full.line());
            for step in 0..=40u64 {
                let room = full.units / 39 * step;
                let (res, derived) = excl_units(clauses, room, None);
                if res.status == "limit" {
                    assert!(!derived.refuted && derived.clauses.is_empty(), "{}", what);
                    assert!(room < full.units, "{}: cut with room for all of it", what);
                } else {
                    assert_eq!(res, full, "{}: a limit of {} units of {}", what, room, full.units);
                }
            }
        }
    }

    #[test]
    fn the_step_writes_its_proof_only_for_a_refutation() {
        let path = scratch_file("excl-refuted");
        let (clauses, _) = holes(4, &[0, 1, 2]);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (res, mut derived) = excl_units(&clauses, u64::MAX, Some(w));
        assert_eq!(res.status, "refuted");
        let text = std::fs::read_to_string(&path).unwrap();
        drop(derived.proof.take());
        // the implied pairs first, as rup lines, then the columns' "at most
        // one", the sum and the empty clause
        let lines: Vec<&str> = text.lines().collect();
        let rups = res.witness_implied.unwrap() + res.witness_failed.unwrap();
        assert_eq!(lines.len() as u64, 1 + res.proof_lines.unwrap(), "{}", text);
        assert!(lines[1..=rups].iter().all(|l| l.starts_with("rup 1 ~x") && l.ends_with(">= 1 ;")), "{}", text);
        assert!(lines[rups + 1..lines.len() - 1].iter().all(|l| l.starts_with("pol ")), "{}", text);
        assert_eq!(*lines.last().unwrap(), "rup >= 1 ;");
        // nothing found, or a limit short of the whole work: only the
        // stage's heading is in the file
        let (fits, _) = holes(3, &[0, 1, 2]);
        for (clauses, room) in [(fits, u64::MAX), (clauses.clone(), res.units - 1), (clauses.clone(), res.units / 2)] {
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (res, mut derived) = excl_units(&clauses, room, Some(w));
            assert_ne!(res.status, "refuted");
            drop(derived.proof.take());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "status {}", res.status);
        }
        // the same work with a proof file and without
        let (plain, _) = excl(&clauses);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (with, mut derived) = excl_units(&clauses, u64::MAX, Some(w));
        drop(derived.proof.take());
        assert_eq!((with.units, with.witness), (plain.units, plain.witness));
        let _ = std::fs::remove_file(&path);
        // a file that takes no byte: no refutation
        let w = Writer::create("/dev/full", clauses.len() as u64).expect("/dev/full opens");
        let (res, derived) = excl_units(&clauses, u64::MAX, Some(w));
        assert_eq!((res.status, res.place), ("proof-failed", "proof"), "{}", res.line());
        assert!(derived.proof.as_ref().unwrap().failed);
    }

    #[test]
    fn a_raised_stop_flag_ends_the_step_with_nothing_derived() {
        let how: Vec<u8> = (0..11).map(|h| (h % 3) as u8).collect();
        let (clauses, _) = holes(12, &how);
        let f = formula(&clauses);
        for (memory, want) in [(false, "stopped"), (true, "no-room")] {
            let mut derived = nothing_derived(None);
            let stop = AtomicBool::new(true);
            let mut ticks = 0u64;
            let short = move || memory;
            let res = excl_work(&f, &mut derived, u64::MAX, None, &mut ticks, &stop, &short);
            assert_eq!(res.status, want);
            assert!(!derived.refuted && derived.clauses.is_empty());
            assert!(res.units <= 2 * STEP, "ended {} units after the flag went up", res.units);
        }
    }

    #[test]
    fn the_steps_line() {
        let (clauses, _) = holes(4, &[0, 1, 2]);
        let (res, _) = excl(&clauses);
        let line = res.line();
        assert!(line.starts_with("c structexcl status=refuted vars="), "{}", line);
        for field in ["pairs=", "rows=", "row_literals=", "probes=", "failed=", "implied=", "edges=", "new_edges=", "columns=", "matched=", "witness_rows=4 ", "witness_columns=3 ", "witness_implied=", "witness_failed=0 ", "proof_lines=0 ", "work="] {
            assert!(line.contains(field), "{} not in {}", field, line);
        }
        let (res, _) = excl_units(&clauses, 20, None);
        assert!(res.line().starts_with("c structexcl status=limit where="), "{}", res.line());
        assert!(!res.line().contains(" matched="), "{}", res.line());
        // units that contradict each other: the step steps aside (and with
        // no row it has nothing to probe)
        let (res, _) = excl(&[vec![1, 2, 3], vec![-1, -2], vec![-1, -3], vec![-2, -3], vec![4], vec![-4]]);
        assert_eq!(res.status, "root-conflict", "{}", res.line());
        let (res, _) = excl(&[vec![1, 2, 3], vec![-1, -2], vec![4], vec![-4]]);
        assert_eq!((res.status, res.rows), ("none", None), "{}", res.line());
    }

    // -----------------------------------------------------------------------
    // the third cover (option structexclclique, bead d96.134.4)
    // -----------------------------------------------------------------------

    /// The third cover with a room of `units` and no run limit.
    fn third_units(units: u64) -> Option<Third> {
        Some(Third { units, cap: u64::MAX })
    }

    /// The step with the third cover, with no limit on either.
    fn excl3(clauses: &[Vec<i32>]) -> (ExclRes, Derived) {
        excl_third(clauses, u64::MAX, None, third_units(u64::MAX))
    }

    /// The result less what the third cover added: its fields and its work.
    fn without_third(res: &ExclRes) -> ExclRes {
        let mut r = res.clone();
        r.units -= r.units3;
        r.work = r.units / UNITS_PER_TICK;
        (r.columns3, r.largest_column3, r.matched3, r.end3, r.work3, r.units3) = (None, None, None, None, None, 0);
        r
    }

    /// `pigeons` pigeons in `holes_n` holes: "pigeon p is in some hole" for
    /// every pigeon (first in the file), and each hole's "at most one
    /// pigeon" through code bits: pigeon p in hole h sets the hole's bits to
    /// p's number, so that only unit propagation sees that two pigeons
    /// exclude each other there. `cross` adds "not both" clauses across
    /// holes, (pigeon, hole, pigeon, hole). The variable of pigeon p in hole
    /// h is 1 + h * pigeons + p. Returns the clauses and the variables.
    fn coded(pigeons: usize, holes_n: usize, cross: &[(usize, usize, usize, usize)]) -> (Vec<Vec<i32>>, usize) {
        let x = |p: usize, h: usize| (1 + h * pigeons + p) as i32;
        let bits = (usize::BITS - (pigeons - 1).max(1).leading_zeros()) as usize;
        let bit = |h: usize, j: usize| (1 + pigeons * holes_n + h * bits + j) as i32;
        let mut clauses: Vec<Vec<i32>> = (0..pigeons).map(|p| (0..holes_n).map(|h| x(p, h)).collect()).collect();
        for h in 0..holes_n {
            for p in 0..pigeons {
                for j in 0..bits {
                    clauses.push(vec![-x(p, h), if (p >> j) & 1 == 1 { bit(h, j) } else { -bit(h, j) }]);
                }
            }
        }
        for &(p, h, q, g) in cross {
            clauses.push(vec![-x(p, h), -x(q, g)]);
        }
        (clauses, pigeons * holes_n + holes_n * bits)
    }

    /// Whether `coded` has a model: a hole for every pigeon, no two pigeons
    /// in one hole, no pair of `cross` both taken (a pigeon in two holes
    /// can leave one of them, so one hole a pigeon is enough).
    fn coded_model(pigeons: usize, holes_n: usize, cross: &[(usize, usize, usize, usize)]) -> bool {
        fn place(p: usize, pigeons: usize, holes_n: usize, at: &mut Vec<usize>, cross: &[(usize, usize, usize, usize)]) -> bool {
            if p == pigeons {
                return true;
            }
            for h in 0..holes_n {
                if at.contains(&h) || cross.iter().any(|&(a, b, c, d)| (a == p && b == h && c < p && at[c] == d) || (c == p && d == h && a < p && at[a] == b)) {
                    continue;
                }
                at.push(h);
                if place(p + 1, pigeons, holes_n, at, cross) {
                    return true;
                }
                at.pop();
            }
            false
        }
        place(0, pigeons, holes_n, &mut Vec::new(), cross)
    }

    /// The toy of the solver README: four pigeons, three holes, and the
    /// pairs across the holes 1B-2A, 1B-3C, 2A-3C and 3C-4B.
    const TRAP: [(usize, usize, usize, usize); 4] = [(0, 1, 1, 0), (0, 1, 2, 2), (1, 0, 2, 2), (2, 2, 3, 1)];

    /// Six pigeons, five holes, pairs across them that the first two covers
    /// cut across too (found by a search over random pairs).
    const LARGER: [(usize, usize, usize, usize); 9] = [(1, 3, 3, 1), (1, 3, 4, 1), (4, 0, 2, 1), (2, 1, 1, 3), (4, 4, 2, 1), (1, 2, 0, 3), (5, 1, 0, 4), (4, 4, 1, 3), (1, 3, 5, 1)];

    #[test]
    fn the_models_of_the_coded_holes_are_counted_right() {
        let mut dice = Dice(7);
        for _ in 0..300 {
            let holes_n = 2 + dice.below(2);
            let pigeons = holes_n + dice.below(2);
            let mut cross = Vec::new();
            for _ in 0..dice.below(3 * pigeons) {
                let (p, q, h, g) = (dice.below(pigeons), dice.below(pigeons), dice.below(holes_n), dice.below(holes_n));
                if p != q && h != g {
                    cross.push((p, h, q, g));
                }
            }
            let (clauses, vars) = coded(pigeons, holes_n, &cross);
            assert_eq!(coded_model(pigeons, holes_n, &cross), has_model(vars, &clauses), "{} pigeons, {} holes, {:?}", pigeons, holes_n, cross);
        }
    }

    #[test]
    fn the_third_cover_takes_the_holes_the_other_two_cut_across() {
        let (clauses, vars) = coded(4, 3, &TRAP);
        assert!(!has_model(vars, &clauses));
        // both covers start a column at 3C, which has the most partners, and
        // take 1B and 2A into it: every pigeon then has a column of its own
        let (off, _) = excl(&clauses);
        assert_eq!((off.status, off.columns, off.largest_column, off.matched, off.matched2, off.columns3), ("none", Some(4), Some(3), Some(4), Some(4), None), "{}", off.line());
        // the clique of 1A is hole A, four literals; of 3C, the three across;
        // the holes come first, and four pigeons have three columns
        let (on, derived) = excl3(&clauses);
        assert_eq!((on.status, on.columns3, on.largest_column3, on.matched3, on.witness), ("refuted", Some(3), Some(4), Some(3), Some((4, 3))), "{}", on.line());
        assert_eq!((on.columns2, on.matched2, on.end3), (None, None, None), "{}", on.line());
        assert_eq!(derived.clauses, vec![Vec::<i32>::new()]);
        assert_eq!(on.work3, Some(on.units3 / UNITS_PER_TICK));
        // up to the first matching it is the step without it
        assert_eq!(
            (on.pairs, on.rows, on.row_literals, on.probes, on.failed, on.implied, on.edges, on.new_edges, on.columns, on.largest_column, on.matched),
            (off.pairs, off.rows, off.row_literals, off.probes, off.failed, off.implied, off.edges, off.new_edges, off.columns, off.largest_column, off.matched)
        );
        let line = on.line();
        assert!(line.contains(" matched=4 columns3=3 largest_column3=4 matched3=3 work3="), "{}", line);
        assert!(!line.contains("end3=") && !line.contains("columns2="), "{}", line);
        // with as many pigeons as holes there is a model, and nothing is found
        let (fits, vars) = coded(3, 3, &TRAP[2..3].iter().map(|&(p, h, q, g)| (p.min(2), h, q.min(2), g)).collect::<Vec<_>>());
        assert!(has_model(vars, &fits));
        let (on, _) = excl3(&fits);
        assert_eq!(on.status, "none", "{}", on.line());
        assert_eq!(on.matched3, on.rows);
    }

    #[test]
    fn the_third_cover_pays_for_every_literal_it_looks_at() {
        // the toy and one more clause over two variables numbered 300,000
        // higher: most literals have no partner, and the scan over them is
        // paid all the same, so a room smaller than the literals cuts the
        // cover there (the Codex review of 2026-12-30)
        let (mut clauses, vars) = coded(4, 3, &TRAP);
        let high = vars as i32 + 300_000;
        clauses.push(vec![high, high + 1]);
        let (full, _) = excl3(&clauses);
        assert_eq!((full.status, full.end3), ("refuted", None), "{}", full.line());
        assert!(full.units3 > 600_000, "{} units", full.units3);
        let (cut, derived) = excl_third(&clauses, u64::MAX, None, third_units(300_000));
        assert_eq!((cut.end3, cut.columns3), (Some("limit"), None), "{}", cut.line());
        assert!(cut.units3 <= 300_000 && derived.clauses.is_empty(), "{}", cut.line());
    }

    #[test]
    fn the_third_cover_refutes_only_what_has_no_model_and_loses_nothing() {
        // random pairs across holes whose "at most one" only propagation
        // sees, with one pigeon more than holes or as many. The step with the
        // third cover refutes whatever it refutes without it, never a
        // formula with a model, and where the third cover finds nothing it
        // is the step without it with the cover's work on top
        let mut dice = Dice(31);
        let (mut by_three, mut by_others, mut nothing, mut with_model) = (0, 0, 0, 0);
        for round in 0..2400 {
            let holes_n = 2 + round % 4;
            let pigeons = holes_n + if round % 5 == 0 { 0 } else { 1 };
            let mut cross = Vec::new();
            for _ in 0..dice.below(4 * pigeons) {
                let (p, q, h, g) = (dice.below(pigeons), dice.below(pigeons), dice.below(holes_n), dice.below(holes_n));
                if p != q && h != g {
                    cross.push((p, h, q, g));
                }
            }
            let (mut clauses, _) = coded(pigeons, holes_n, &cross);
            if round % 2 == 1 {
                // the clauses in another order
                for i in (1..clauses.len()).rev() {
                    clauses.swap(i, dice.below(i + 1));
                }
            }
            let model = coded_model(pigeons, holes_n, &cross);
            let (off, _) = excl(&clauses);
            let (on, derived) = excl3(&clauses);
            assert!(matches!(on.status, "refuted" | "none" | "root-conflict"), "{}", on.line());
            if on.status == "refuted" {
                assert!(!model, "refuted, and it has a model: {} pigeons, {} holes, {:?}\n{}", pigeons, holes_n, cross, on.line());
                assert_eq!(derived.clauses, vec![Vec::<i32>::new()]);
            }
            if off.status == "refuted" {
                assert_eq!(on.status, "refuted", "lost: {:?}\n{}\n{}", cross, off.line(), on.line());
            }
            if on.matched3.is_some_and(|m| Some(m) >= on.rows) {
                // the third cover found nothing: the step without it
                assert_eq!(without_third(&on), off, "{:?}", cross);
                nothing += 1;
            } else if on.matched3.is_some() {
                assert_eq!((on.status, on.columns2), ("refuted", None), "{}", on.line());
                if off.status != "refuted" {
                    by_three += 1;
                } else {
                    by_others += 1;
                }
            }
            with_model += model as usize;
        }
        // (2,400 rounds: 7, 1,053, 477 and 457 on 2026-12-30)
        assert!(by_three >= 5 && by_others > 500 && nothing > 300 && with_model > 300, "refuted by the third cover alone {}, by it and another {}, found nothing {}, with a model {}", by_three, by_others, nothing, with_model);
    }

    #[test]
    fn the_third_cover_leaves_the_second_its_refutations() {
        // the chessboard pairs of `pairs_between_columns_do_not_split_them`,
        // which the second cover refutes where the first does not: with the
        // third cover each is refuted still, and never one with a model
        let mut dice = Dice(5);
        let (mut refuted, mut by_second) = (0, 0);
        for round in 0..600 {
            let chairs = 3 + round % 3;
            let guests = chairs + if round % 4 == 0 { 0 } else { 1 };
            let x = |g: usize, c: usize| (1 + g * chairs + c) as i32;
            let mut clauses = everyone_anywhere(guests, chairs);
            for _ in 0..1 + dice.below(2 * guests) {
                let (g, h) = (dice.below(guests), dice.below(guests));
                let (c, d) = (dice.below(chairs), dice.below(chairs));
                if g != h && c != d {
                    clauses.push(vec![-x(g, c), -x(h, d)]);
                }
            }
            let vars = guests * chairs;
            let (off, _) = excl(&clauses);
            let (on, _) = excl3(&clauses);
            if off.status == "refuted" {
                assert_eq!(on.status, "refuted", "{:?}", clauses);
                refuted += 1;
                by_second += off.columns2.is_some() as usize;
            }
            if on.status == "refuted" && vars <= 22 {
                assert!(!has_model(vars, &clauses), "refuted with a model: {:?}", clauses);
            }
            if on.status != "refuted" && on.matched3.is_some() {
                assert_eq!(without_third(&on), off, "{:?}", clauses);
            }
        }
        assert!(refuted > 300 && by_second > 10, "{} refuted, {} of them by the second cover", refuted, by_second);
    }

    /// Every room of the third cover from nothing to its whole work,
    /// `stride` units apart: the step's whole result with it, or the cover
    /// ended at its limit (`end3`) and the step is the step without it, with
    /// the cut cover's work on top.
    fn third_sweep(clauses: &[Vec<i32>], stride: u64, what: &str) {
        let (off, _) = excl(clauses);
        let (full, _) = excl3(clauses);
        assert!(full.matched3.is_some() && full.end3.is_none(), "{}: {}", what, full.line());
        let (mut cut, mut whole) = (0, 0);
        let mut room = 0u64;
        loop {
            let (res, derived) = excl_third(clauses, u64::MAX, None, third_units(room));
            if res.end3.is_some() {
                assert_eq!(res.end3, Some("limit"), "{}: {}", what, res.line());
                assert!(res.units3 <= room && room < full.units3, "{}: cut with room for all of it ({} of {})", what, room, full.units3);
                assert_eq!(without_third(&res), off, "{}: a room of {} units", what, room);
                assert_eq!(derived.refuted, off.status == "refuted", "{}", what);
                cut += 1;
            } else {
                assert_eq!(res, full, "{}: a room of {} units", what, room);
                assert!(room >= full.units3, "{}", what);
                whole += 1;
            }
            if room > full.units3 + stride {
                break;
            }
            room += stride;
        }
        assert!(cut > 0 && whole > 0, "{}: {} cut, {} whole", what, cut, whole);
    }

    #[test]
    fn every_room_of_the_third_cover_gives_its_limit_or_its_whole_result() {
        let (trap, _) = coded(4, 3, &TRAP);
        third_sweep(&trap, 1, "the toy");
        let (fits, _) = coded(4, 4, &TRAP);
        third_sweep(&fits, 1, "four pigeons, four holes");
        let (counter, _) = holes(4, &[0, 1, 2]);
        // (the first cover refutes this one: the third does not run)
        assert_eq!(excl3(&counter).0.matched3, None);
        let (larger, vars) = coded(6, 5, &LARGER);
        assert!(!coded_model(6, 5, &LARGER) && vars > 22);
        assert_eq!((excl(&larger).0.status, excl3(&larger).0.status), ("none", "refuted"));
        third_sweep(&larger, 7, "six pigeons, five holes");
    }

    #[test]
    fn every_limit_of_the_step_with_the_third_cover_gives_its_limit_or_its_whole_result() {
        // the step's own room swept, the third cover's room unlimited: the
        // step's limit holds before and after the third cover
        for (clauses, what) in [(coded(4, 3, &TRAP).0, "the toy"), (coded(4, 4, &TRAP).0, "four pigeons, four holes")] {
            let (full, _) = excl3(&clauses);
            let mut whole_from = None;
            for room in 0..=full.units - full.units3 + 2 {
                let (res, derived) = excl_third(&clauses, room, None, third_units(u64::MAX));
                if res.status == "limit" {
                    assert!(whole_from.is_none(), "{}: cut at {} units after {:?} sufficed", what, room, whole_from);
                    assert!(!derived.refuted && derived.clauses.is_empty(), "{}", what);
                } else {
                    assert_eq!(res, full, "{}: a limit of {} units", what, room);
                    whole_from.get_or_insert(room);
                }
            }
            assert_eq!(whole_from, Some(full.units - full.units3), "{}", what);
        }
    }

    /// The step up to its first matching, by hand, on a clock with a stop
    /// flag of the test's: then `third_cover` with `units` of room.
    fn up_to_third(clauses: &[Vec<i32>], units: u64, stop_before: bool, memory: bool) -> (Result<Option<Table<u32>>, End>, Option<Why>, u64, u64, ExclRes) {
        let f = formula(clauses);
        let stop = AtomicBool::new(false);
        let mut ticks = 0u64;
        let short = move || memory;
        let mut clock = Clock::new(&mut ticks, &stop, &short, 1_000_000);
        let mut first = Res::default();
        let Rows { rows, row_of, row_literals, deg } = rows(&f, &mut clock, &mut first).unwrap().unwrap();
        drop(deg);
        let probed = crate::structexcl::probe(&f, &rows, &row_of, &mut clock).unwrap().unwrap();
        let (start, nbr, most, _, _) = graph(&f, &row_of, &probed, &mut clock).unwrap();
        let Probed { failed, .. } = probed;
        let scratch: Table<u32> = table_of(&mut clock, row_of.len(), 0).unwrap();
        let (col_of, columns, _) = cover(&f, &rows, &row_of, row_literals, scratch, &start, &nbr, most, Some(&failed[..]), &mut clock).unwrap();
        let mut net = Net { rows, col_of, columns, start, nbr };
        let (_, matched) = matching(&f, &net, &mut clock).unwrap();
        assert_eq!(matched, net.rows.len(), "the first cover matches every row");
        let left = clock.room - clock.work;
        if stop_before {
            stop.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        let mut res = ExclRes::default();
        let out = third_cover(&f, &mut net, &row_of, row_literals, &failed, most, Third { units, cap: u64::MAX }, &mut clock, &mut res);
        let over = clock.over;
        // what the step has left after it
        let after = clock.room.saturating_sub(clock.work);
        (out, over, left, after, res)
    }

    #[test]
    fn the_third_cover_hands_the_step_its_room_back() {
        let (trap, _) = coded(4, 3, &TRAP);
        // with room for all of it: the matching, and the step's room as it was
        let (out, over, left, after, res) = up_to_third(&trap, u64::MAX, false, false);
        assert!(matches!(out, Ok(Some(_))) && over.is_none());
        assert_eq!((after, res.end3), (left, None));
        // at its own limit: the step goes on, with its room as it was
        let (out, over, left, after, res) = up_to_third(&trap, 40, false, false);
        assert!(matches!(out, Ok(None)) && over.is_none());
        assert_eq!((after, res.end3), (left, Some("limit")));
        assert!(res.units3 <= 40);
        // a stop flag, or a stop for memory: the step ends
        let (out, over, _, _, res) = up_to_third(&trap, u64::MAX, true, false);
        assert!(out.is_err() && over == Some(Why::Stopped) && res.end3.is_none());
        let (out, over, _, _, _) = up_to_third(&trap, u64::MAX, true, true);
        assert!(out.is_err() && over == Some(Why::NoRoom));
    }

    #[test]
    fn the_third_cover_writes_its_proof_only_for_a_refutation() {
        let path = scratch_file("excl3-refuted");
        let (trap, _) = coded(4, 3, &TRAP);
        let w = Writer::create(path.to_str().unwrap(), trap.len() as u64).unwrap();
        let (res, mut derived) = excl_third(&trap, u64::MAX, Some(w), third_units(u64::MAX));
        assert_eq!(res.status, "refuted");
        drop(derived.proof.take());
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count() as u64, 1 + res.proof_lines.unwrap(), "{}", text);
        assert_eq!(text.lines().last(), Some("rup >= 1 ;"));
        // the same work with a proof file and without
        let (plain, _) = excl3(&trap);
        assert_eq!((res.units, res.units3, res.witness), (plain.units, plain.units3, plain.witness));
        // cut at its own limit, or finding nothing: only the heading
        let (fits, _) = coded(4, 4, &TRAP);
        for (clauses, units) in [(trap.clone(), 40u64), (fits, u64::MAX)] {
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (res, mut derived) = excl_third(&clauses, u64::MAX, Some(w), third_units(units));
            assert_ne!(res.status, "refuted", "{}", res.line());
            drop(derived.proof.take());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "pseudo-Boolean proof version 3.0\n", "{}", res.line());
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_third_cover_costs_the_same_every_time() {
        let (clauses, _) = coded(6, 5, &LARGER);
        let (a, _) = excl3(&clauses);
        for _ in 0..3 {
            assert_eq!(excl3(&clauses).0, a);
        }
    }

    /// Four pigeons, three holes, and pigeon 3's literal in hole 1 excludes
    /// pigeons 0 to 2 in hole 0 by clauses of the file: the clique of that
    /// literal is pigeons 0 to 2 of hole 0 and itself, four literals, as
    /// many as hole 0, and it is grown first (its seed has the most
    /// partners, six).
    const TIE: [(usize, usize, usize, usize); 3] = [(3, 1, 0, 0), (3, 1, 1, 0), (3, 1, 2, 0)];

    /// `clauses` with the variables renamed, about half of them flipped, and
    /// the clauses and their literals in another order.
    fn renamed(vars: usize, clauses: &[Vec<i32>], dice: &mut Dice) -> Vec<Vec<i32>> {
        let mut perm: Vec<i32> = (1..=vars as i32).collect();
        for i in (1..vars).rev() {
            perm.swap(i, dice.below(i + 1));
        }
        let sign: Vec<i32> = (0..vars).map(|_| if dice.below(2) == 0 { -1 } else { 1 }).collect();
        let mut out: Vec<Vec<i32>> = clauses
            .iter()
            .map(|c| {
                let mut d: Vec<i32> = c
                    .iter()
                    .map(|&l| {
                        let v = l.unsigned_abs() as usize - 1;
                        perm[v] * sign[v] * l.signum()
                    })
                    .collect();
                for i in (1..d.len()).rev() {
                    d.swap(i, dice.below(i + 1));
                }
                d
            })
            .collect();
        for i in (1..out.len()).rev() {
            out.swap(i, dice.below(i + 1));
        }
        out
    }

    #[test]
    fn the_third_cover_takes_a_hole_before_a_clique_of_its_size_that_cuts_it() {
        // taken first, the clique across would cut hole 0, and every pigeon
        // would have a column (the rule of grown order alone did that); the
        // hole's members have 15 partners in all and the clique's 18, so the
        // holes are taken first, in every renamed copy (bead d96.134.4)
        let (clauses, vars) = coded(4, 3, &TIE);
        assert!(!has_model(vars, &clauses));
        let (off, _) = excl(&clauses);
        assert_eq!((off.status, off.matched, off.matched2), ("none", Some(4), Some(4)), "{}", off.line());
        let mut dice = Dice(11);
        for copy in 0..20 {
            let dressed = if copy == 0 { clauses.clone() } else { renamed(vars, &clauses, &mut dice) };
            let (on, derived) = excl3(&dressed);
            assert_eq!(
                (on.status, on.columns3, on.largest_column3, on.matched3, on.witness),
                ("refuted", Some(3), Some(4), Some(3), Some((4, 3))),
                "copy {}: {}",
                copy,
                on.line()
            );
            assert_eq!(derived.clauses, vec![Vec::<i32>::new()], "copy {}", copy);
        }
    }

    // -----------------------------------------------------------------------
    // the tight sets (option structmatchtight, bead d96.52)
    // -----------------------------------------------------------------------

    /// The tight sets of `mode`, four rounds at the most, their own limit
    /// `ticks` and no run limit.
    fn tight(mode: i32, ticks: u64) -> Tight {
        Tight { mode, rounds: 4, ticks, cap: u64::MAX, lift: 0, lift_ticks: 0 }
    }

    /// The pass with the tight sets of `t`, on a clock that starts at 1,000
    /// ticks; everything the pass's own steps find is what they find without
    /// the extension, and what the extension hands over is what its line
    /// counts.
    fn tight_pass(clauses: &[Vec<i32>], t: Tight, proof: Option<Writer>) -> (Res, Derived) {
        let f = formula(clauses);
        let mut derived = nothing_derived(proof);
        let stop = AtomicBool::new(false);
        let mut ticks = 1000u64;
        let short = || false;
        let res = {
            let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
            go_with(&f, &mut derived, &mut clock, &t)
        };
        let (plain, plain_derived) = pass(clauses);
        check_tight(&res, &derived, &plain, &plain_derived, ticks, &t);
        (res, derived)
    }

    fn check_tight(res: &Res, derived: &Derived, plain: &Res, plain_derived: &Derived, ticks: u64, t: &Tight) {
        assert_eq!(ticks, 1000 + res.work, "the solver's clock shows the pass's work and nothing else");
        let own = res.tight_work.unwrap_or(0);
        // (the tight sets' own limit, and the column clauses' of their own)
        let most = if t.lift == 0 { t.ticks } else { t.ticks.saturating_add(t.lift_ticks).saturating_add(1) };
        assert!(own <= most, "{} ticks of the tight sets past their limit of {}", own, most);
        assert!(own == 0 || ticks <= t.cap, "the clock at {} past the run's limit {}", ticks, t.cap);
        assert_eq!(res.work - own, plain.work, "the pass's own steps cost what they cost without the extension");
        assert_eq!(
            (res.status, res.place, res.pairs, res.candidates, res.rows, res.row_literals, res.columns, res.largest_column, res.matched, res.witness, res.proof_lines),
            (plain.status, plain.place, plain.pairs, plain.candidates, plain.rows, plain.row_literals, plain.columns, plain.largest_column, plain.matched, plain.witness, plain.proof_lines),
            "the pass's own findings"
        );
        let refuted = res.tight == Some("refuted");
        assert_eq!(derived.refuted, plain_derived.refuted || refuted, "{}", res.line());
        // the extension runs only after a matching that left no row out
        // (with no rows, or cut before its matching, the pass has none)
        if t.mode == 0 || res.matched.is_none() || res.matched < res.rows {
            assert_eq!(res.tight, None);
            assert_eq!(res, plain);
            assert_eq!(derived.clauses, plain_derived.clauses);
            return;
        }
        assert!(res.tight.is_some(), "{}", res.line());
        // the column clauses and their units are on the line with the step
        // on, and only then
        assert_eq!(res.lift_units.is_some(), t.lift != 0, "{}", res.line());
        let (lc, lu) = (res.lift_clauses.unwrap_or(0), res.lift_units.unwrap_or(0));
        if t.lift == 2 {
            assert_eq!(lc, 0, "{}", res.line());
        }
        let handed = res.tight_pairs.unwrap() + res.tight_units.unwrap() + lc + lu;
        assert_eq!(derived.clauses.len() as u64, handed + refuted as u64, "{}", res.line());
        let n0 = derived.clauses.iter().filter(|c| c.is_empty()).count() as u64;
        let n1 = derived.clauses.iter().filter(|c| c.len() == 1).count() as u64;
        assert_eq!(n0, refuted as u64, "{}", res.line());
        assert_eq!(n1, res.tight_units.unwrap() + lu, "{}", res.line());
        assert_eq!(derived.clauses.len() as u64 - n0 - n1, res.tight_pairs.unwrap() + lc, "{}", res.line());
        if lc == 0 {
            assert_eq!(derived.clauses.iter().filter(|c| c.len() == 2).count() as u64, res.tight_pairs.unwrap());
        }
        assert_eq!(res.tight_sets.unwrap() > 0, handed > 0);
        // a refutation of the step comes after a unit
        assert!(!refuted || lu + res.tight_units.unwrap() > 0, "{}", res.line());
        match res.tight {
            Some("handed") => assert!(res.tight_sets.unwrap() > 0 && res.tight_place.is_empty(), "{}", res.line()),
            Some("none") => assert!(res.tight_sets == Some(0) && res.tight_place.is_empty(), "{}", res.line()),
            Some("short") => assert!(res.tight_place.is_empty(), "{}", res.line()),
            Some("refuted") => assert!(res.tight_place.is_empty() && t.lift != 0 && res.lift_reads.unwrap() > 0, "{}", res.line()),
            _ => assert!(!res.tight_place.is_empty(), "{}", res.line()),
        }
    }

    /// Every model of the formula, the plain way.
    fn models(vars: usize, clauses: &[Vec<i32>]) -> Vec<u32> {
        assert!(vars <= 22);
        (0u32..1 << vars).filter(|&m| clauses.iter().all(|c| holds(m, c))).collect()
    }

    fn holds(m: u32, c: &[i32]) -> bool {
        c.iter().any(|&l| (m >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0))
    }

    /// Whether unit propagation over `clauses`, from the literals `set`,
    /// ends in a conflict.
    fn propagation_refutes(clauses: &[Vec<i32>], set: &[i32]) -> bool {
        let mut value: crate::fixedhash::HashMap<u32, bool> = set.iter().map(|&l| (l.unsigned_abs(), l > 0)).collect();
        loop {
            let mut changed = false;
            for c in clauses {
                let mut open = None;
                let mut opens = 0;
                let mut sat = false;
                for &l in c {
                    match value.get(&l.unsigned_abs()) {
                        Some(&v) if v == (l > 0) => sat = true,
                        Some(_) => {}
                        None => {
                            opens += 1;
                            open = Some(l);
                        }
                    }
                }
                if sat {
                    continue;
                }
                if opens == 0 {
                    return true;
                }
                if opens == 1 {
                    let l = open.unwrap();
                    value.insert(l.unsigned_abs(), l > 0);
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
        }
    }

    /// The toy of the unit: four rows of four literals and four columns
    /// (`everyone_anywhere(4, 4)`, variables 1 to 16, x_ij = 4(i-1) + j),
    /// and a fifth row (17 v 18 v 19) whose literal 17 is in column 1 (a
    /// pair clause with each of 1, 5, 9 and 13) and whose literals 18 and 19
    /// have partners 20 and 21 outside every row.
    fn with_a_unit() -> Vec<Vec<i32>> {
        let mut clauses = everyone_anywhere(4, 4);
        clauses.push(vec![17, 18, 19]);
        for x in [1, 5, 9, 13] {
            clauses.push(vec![-17, -x]);
        }
        clauses.push(vec![-18, -20]);
        clauses.push(vec![-19, -21]);
        clauses
    }

    /// The toy of a fruitless first round: three rows of three literals and
    /// three columns (`everyone_anywhere(3, 3)`, variables 1 to 9), and
    /// before them in the file a clause (x_i1 v w_i v u_i) for each row i,
    /// with partners for w_i and u_i outside every row. The first round takes
    /// those clauses as rows (they come first, and the row of x_i1 shares its
    /// literal), and each has two columns to spare; the alternative choice
    /// takes the same three. A second round would take the three rows, all
    /// of them tight; but a round that hands nothing ends the rounds.
    fn in_two_rounds() -> Vec<Vec<i32>> {
        let toy = everyone_anywhere(3, 3);
        let mut clauses = Vec::new();
        for i in 0..3 {
            let (w, u) = (10 + 2 * i, 11 + 2 * i);
            clauses.push(vec![3 * i + 1, w, u]);
        }
        clauses.extend(toy);
        for i in 0..3 {
            let (w, u) = (10 + 2 * i, 11 + 2 * i);
            clauses.push(vec![-w, -(16 + 2 * i)]);
            clauses.push(vec![-u, -(17 + 2 * i)]);
        }
        clauses
    }

    /// The toy of the alternative choice: three rows of three literals and
    /// three columns, and before them in the file the clause (1 v 4 v 7)
    /// (column 1 written as a clause too). The pass's own choice takes it
    /// first and leaves out the three rows that share its literals; it is a
    /// tight set of one row in one column, with nothing new. The choice of
    /// the rows that share literals with the fewest others takes the three
    /// rows.
    fn by_the_other_choice() -> Vec<Vec<i32>> {
        let mut clauses = vec![vec![1, 4, 7]];
        clauses.extend(everyone_anywhere(3, 3));
        clauses
    }

    /// The rows of the toy of two rounds that both hand clauses, in the
    /// file's order: nine literals, and two ways of splitting them into
    /// three rows of one literal of each column (x1 to x3, x4 to x6, x7 to
    /// x9).
    const SPLITS: [[i32; 3]; 6] = [[1, 4, 7], [2, 5, 8], [3, 6, 9], [1, 5, 9], [2, 6, 7], [3, 4, 8]];

    /// That toy: the rows of `SPLITS`, and each column's three pair clauses.
    /// The first round takes the first three rows (they come first, and the
    /// others share their literals), all of them tight; the second round the
    /// other three, all of them tight too. Each round hands the three pairs
    /// inside each of its rows, and no pair of one round is a pair of the
    /// other: 9 and 9.
    fn two_splits() -> Vec<Vec<i32>> {
        let mut clauses: Vec<Vec<i32>> = SPLITS.iter().map(|r| r.to_vec()).collect();
        for g in 0..3 {
            let (a, b, c) = (3 * g + 1, 3 * g + 2, 3 * g + 3);
            clauses.push(vec![-a, -b]);
            clauses.push(vec![-a, -c]);
            clauses.push(vec![-b, -c]);
        }
        clauses
    }

    /// "Not both" of every two literals of each of `rows`, each with its
    /// literals in order.
    fn pairs_in(rows: &[[i32; 3]]) -> std::collections::BTreeSet<Vec<i32>> {
        let mut out = std::collections::BTreeSet::new();
        for r in rows {
            for j in 0..3 {
                for k in j + 1..3 {
                    let (a, b) = (r[j].min(r[k]), r[j].max(r[k]));
                    out.insert(vec![-b, -a]);
                }
            }
        }
        out
    }

    /// The clauses a run handed over, each with its literals in order.
    fn handed(derived: &Derived) -> std::collections::BTreeSet<Vec<i32>> {
        derived
            .clauses
            .iter()
            .map(|c| {
                let mut c = c.clone();
                c.sort_unstable();
                c
            })
            .collect()
    }

    /// The two-literal clauses "not both" of two literals of one row of an
    /// n by n toy: variable n(i-1) + j for row i and column j.
    fn in_row_pairs(n: i32, rows: std::ops::Range<i32>, first: i32) -> std::collections::BTreeSet<Vec<i32>> {
        let mut out = std::collections::BTreeSet::new();
        for i in rows {
            for j in 0..n {
                for k in j + 1..n {
                    let (a, b) = (first + n * i + j, first + n * i + k);
                    out.insert(vec![-b, -a]);
                }
            }
        }
        out
    }

    #[test]
    fn four_rows_in_four_columns_give_the_pairs_of_each_row() {
        let clauses = everyone_anywhere(4, 4);
        let all = models(16, &clauses);
        assert_eq!(all.len(), 24, "the permutations of four");
        for mode in [1, 2] {
            let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            assert_eq!((res.status, res.tight, res.tight_sets, res.tight_rows, res.tight_pairs, res.tight_units), ("none", Some("handed"), Some(1), Some(4), Some(24), Some(0)), "{}", res.line());
            // round 2 finds no row left
            assert_eq!((res.tight_rounds, res.tight_alt), (Some(2), Some(0)), "{}", res.line());
            let got = handed(&derived);
            assert_eq!(got, in_row_pairs(4, 0..4, 1));
            for c in &got {
                assert!(all.iter().all(|&m| holds(m, c)), "{:?} does not hold in every model", c);
                assert!(!clauses.iter().any(|d| d.len() == 2 && handed_eq(d, c)), "{:?} is in the file", c);
                // and unit propagation over the file does not give it
                assert!(!propagation_refutes(&clauses, &[-c[0], -c[1]]), "{:?} follows by propagation", c);
            }
            assert!(derived.notes.iter().any(|n| n.contains("1 tight sets with 4 rows in all, 24 two-literal clauses and 0 units")), "{:?}", derived.notes);
            let line = res.line();
            assert!(!line.contains(" proof_lines") && line.contains(" matched=4 tight=handed tight_rounds=2 tight_alt=0 tight_sets=1 tight_rows=4 tight_pairs=24 tight_units=0 tight_lines="), "{}", line);
            assert!(line.contains(" tight_work=") && line.ends_with(&format!(" work={}", res.work)), "{}", line);
        }
        // with the option off: the pass as it was, to the bit
        let (off, derived) = tight_pass(&clauses, Tight { mode: 0, rounds: 4, ticks: u64::MAX, cap: u64::MAX, lift: 0, lift_ticks: 0 }, None);
        assert_eq!((off.tight, derived.clauses.len()), (None, 0));
        assert!(!off.line().contains("tight"), "{}", off.line());
    }

    fn handed_eq(a: &[i32], b: &[i32]) -> bool {
        let mut a = a.to_vec();
        a.sort_unstable();
        a == b
    }

    #[test]
    fn a_literal_of_a_tight_column_in_another_row_is_false() {
        let clauses = with_a_unit();
        let all = models(21, &clauses);
        assert!(!all.is_empty());
        let (res, derived) = tight_pass(&clauses, tight(2, u64::MAX / 16), None);
        assert_eq!((res.status, res.rows, res.columns, res.matched), ("none", Some(5), Some(6), Some(5)), "{}", res.line());
        assert_eq!((res.tight, res.tight_sets, res.tight_rows, res.tight_pairs, res.tight_units), (Some("handed"), Some(1), Some(4), Some(24), Some(1)), "{}", res.line());
        let got = handed(&derived);
        let mut want = in_row_pairs(4, 0..4, 1);
        want.insert(vec![-17]);
        assert_eq!(got, want);
        for c in &got {
            assert!(all.iter().all(|&m| holds(m, c)), "{:?} does not hold in every model", c);
        }
        assert!(!propagation_refutes(&clauses, &[17]), "not 17 follows by propagation");
        // with no column to spare only: the fifth row leaves a column free,
        // and nothing is handed
        let (res, derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), None);
        assert_eq!((res.status, res.tight, res.tight_sets, res.tight_pairs, res.tight_units), ("none", Some("none"), Some(0), Some(0), Some(0)), "{}", res.line());
        assert!(derived.clauses.is_empty() && derived.notes.iter().all(|n| !n.contains("tight")));
    }

    #[test]
    fn a_later_round_reads_the_rows_an_earlier_one_left_out() {
        let clauses = two_splits();
        let all = models(9, &clauses);
        assert!(!all.is_empty());
        for mode in [1, 2] {
            let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            // round 1: the first three rows in the three columns
            assert_eq!((res.rows, res.columns, res.matched), (Some(3), Some(3), Some(3)), "{}", res.line());
            // round 2: the other three, all of them tight; round 3: none left
            assert_eq!((res.tight, res.tight_rounds, res.tight_alt, res.tight_sets, res.tight_rows, res.tight_pairs, res.tight_units), (Some("handed"), Some(3), Some(0), Some(2), Some(6), Some(18), Some(0)), "mode {}: {}", mode, res.line());
            let got = handed(&derived);
            assert_eq!(got, pairs_in(&SPLITS));
            for c in &got {
                assert!(all.iter().all(|&m| holds(m, c)), "{:?} does not hold in every model", c);
            }
        }
        // one round only: the first three rows' pairs
        let (res, derived) = tight_pass(&clauses, Tight { mode: 2, rounds: 1, ticks: u64::MAX / 16, cap: u64::MAX, lift: 0, lift_ticks: 0 }, None);
        assert_eq!((res.tight, res.tight_rounds, res.tight_sets, res.tight_pairs), (Some("handed"), Some(1), Some(1), Some(9)), "{}", res.line());
        assert_eq!(handed(&derived), pairs_in(&SPLITS[..3]));
    }

    #[test]
    fn a_round_that_hands_nothing_ends_the_rounds() {
        // the first round's three clauses have two columns each to spare,
        // and the alternative choice takes the same three: nothing to hand,
        // and no second round, though it would take three tight rows
        let clauses = in_two_rounds();
        for mode in [1, 2] {
            for rounds in [2, 4, 1000] {
                let (res, derived) = tight_pass(&clauses, Tight { mode, rounds, ticks: u64::MAX / 16, cap: u64::MAX, lift: 0, lift_ticks: 0 }, None);
                assert_eq!((res.rows, res.columns, res.matched), (Some(3), Some(7), Some(3)), "{}", res.line());
                assert_eq!((res.tight, res.tight_rounds, res.tight_alt, res.tight_sets), (Some("none"), Some(1), Some(0), Some(0)), "mode {}, {} rounds: {}", mode, rounds, res.line());
                assert!(derived.clauses.is_empty() && derived.notes.iter().all(|n| !n.contains("tight")), "{:?}", derived.notes);
            }
        }
        // and after a round that handed, a fruitless one ends them too: the
        // alternative choice's three rows, then the clause the pass took
        // first, alone in its column, with nothing new
        let (res, _) = tight_pass(&by_the_other_choice(), tight(2, u64::MAX / 16), None);
        assert_eq!((res.tight, res.tight_rounds, res.tight_sets), (Some("handed"), Some(2), Some(1)), "{}", res.line());
    }

    #[test]
    fn the_other_choice_of_rows_is_tried_when_the_own_one_gives_nothing() {
        let clauses = by_the_other_choice();
        let all = models(9, &clauses);
        assert_eq!(all.len(), 6);
        for mode in [1, 2] {
            let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            // the pass's own rows: the column clause alone, in one column
            assert_eq!((res.rows, res.columns, res.matched), (Some(1), Some(1), Some(1)), "{}", res.line());
            assert_eq!((res.tight, res.tight_alt, res.tight_sets, res.tight_rows, res.tight_pairs, res.tight_units), (Some("handed"), Some(1), Some(1), Some(3), Some(9), Some(0)), "mode {}: {}", mode, res.line());
            let got = handed(&derived);
            assert_eq!(got, in_row_pairs(3, 0..3, 1));
            for c in &got {
                assert!(all.iter().all(|&m| holds(m, c)), "{:?} does not hold in every model", c);
            }
        }
    }

    #[test]
    fn the_extension_does_not_run_where_the_pass_refutes() {
        for clauses in [everyone_anywhere(4, 3), everyone_anywhere(3, 2), seating(&[vec![0, 1], vec![0], vec![1, 2], vec![1], vec![2], vec![2]])] {
            for mode in [0, 1, 2] {
                let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
                assert_eq!((res.status, res.tight), ("refuted", None), "{}", res.line());
                assert_eq!(derived.clauses, vec![Vec::<i32>::new()]);
            }
        }
    }

    #[test]
    fn with_the_option_off_the_pass_is_the_pass_as_it_was() {
        let formulas = [everyone_anywhere(4, 4), with_a_unit(), in_two_rounds(), two_splits(), by_the_other_choice(), everyone_anywhere(5, 4), everyone_anywhere(3, 5), vec![vec![1, 2, 3]]];
        for clauses in formulas.iter() {
            for (rounds, ticks) in [(0, 0), (4, u64::MAX), (1000, 7)] {
                // (`tight_pass` compares the run with the pass's own `go`)
                let (res, _) = tight_pass(clauses, Tight { mode: 0, rounds, ticks, cap: u64::MAX, lift: 0, lift_ticks: 0 }, None);
                assert_eq!(res.tight, None);
            }
        }
    }

    #[test]
    fn a_tight_set_with_a_free_column_elsewhere_counts_in_mode_two_only() {
        // two toys side by side: four rows in four columns, and two rows of
        // three literals in three columns (variables 17 to 22): the second
        // leaves a column free
        let mut clauses = everyone_anywhere(4, 4);
        for c in seating(&[vec![0, 1, 2], vec![0, 1, 2]]) {
            clauses.push(c.iter().map(|&l| if l > 0 { l + 16 } else { l - 16 }).collect());
        }
        let (exact, derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), None);
        assert_eq!((exact.tight, exact.tight_sets), (Some("none"), Some(0)), "{}", exact.line());
        assert!(derived.clauses.is_empty());
        let (every, derived) = tight_pass(&clauses, tight(2, u64::MAX / 16), None);
        assert_eq!((every.tight, every.tight_sets, every.tight_rows, every.tight_pairs), (Some("handed"), Some(1), Some(4), Some(24)), "{}", every.line());
        assert_eq!(handed(&derived), in_row_pairs(4, 0..4, 1));
    }

    /// Every limit of the tight sets' own gives their limit or their whole
    /// result, and once one gives the whole result every larger one does;
    /// what a cut leaves handed is what the whole run handed first. Below
    /// the whole work every limit cuts them; past it only the alternative
    /// choice's bound can (`tight-alt-bound`: the bound is known before its
    /// work, and is more than that work), and some limit past it gives the
    /// whole result.
    fn tight_sweep(clauses: &[Vec<i32>], mode: i32, stride: u64, what: &str) {
        let (full, full_derived) = tight_pass(clauses, tight(mode, u64::MAX / 16), None);
        assert_eq!(full.tight, Some("handed"), "{}: {}", what, full.line());
        let whole = full.tight_work.unwrap();
        let mut whole_from = None;
        let mut a = 0u64;
        loop {
            let (res, derived) = tight_pass(clauses, tight(mode, a), None);
            if res.tight == Some("limit") {
                assert!(whole_from.is_none(), "{}: cut at {} ticks after {:?} sufficed", what, a, whole_from);
                // (the limit counts whole ticks from where the matching ended,
                // the extension's work its units: a cut at exactly its whole
                // work in ticks can be right)
                assert!(a <= whole || res.tight_place == "tight-alt-bound", "{}: cut with {} ticks of {}: {}", what, a, whole, res.line());
                assert!(res.tight_work.unwrap() <= a, "{}: {}", what, res.line());
                assert!(full_derived.clauses.starts_with(&derived.clauses), "{}: a limit of {} handed what the whole run did not", what, a);
            } else {
                assert_eq!(res, full, "{}: a limit of {} ticks", what, a);
                assert_eq!(derived.clauses, full_derived.clauses);
                assert!(a >= whole, "{}: the whole result with {} ticks of {}", what, a, whole);
                whole_from.get_or_insert(a);
            }
            if a > whole + stride && whole_from.is_some() {
                break;
            }
            assert!(a <= 4 * whole + 100 * stride.max(1), "{}: no limit up to {} gives the whole result ({} ticks)", what, a, whole);
            a += stride;
        }
        // (with no bound in the way, the first limit tried past the whole
        // work, ticks and a part of one)
        assert!(whole_from.is_some(), "{}: never the whole result", what);
        if whole_from.unwrap() > whole + stride.max(1) {
            let (res, _) = tight_pass(clauses, tight(mode, whole + stride.max(1)), None);
            assert_eq!((res.tight, res.tight_place), (Some("limit"), "tight-alt-bound"), "{}: {}", what, res.line());
        }
        // and the run's own limit, wherever it falls
        let mut cap = 1000 + full.work - whole;
        let mut whole_at: Option<u64> = None;
        loop {
            let t = Tight { mode, rounds: 4, ticks: u64::MAX / 16, cap, lift: 0, lift_ticks: 0 };
            let (res, derived) = tight_pass(clauses, t, None);
            if res.tight == Some("limit") {
                assert!(whole_at.is_none(), "{}: cut by a run limit of {} after {:?} sufficed", what, cap, whole_at);
                assert!(cap <= 1000 + full.work || res.tight_place == "tight-alt-bound", "{}: cut by a run limit of {} with the whole run at {}: {}", what, cap, 1000 + full.work, res.line());
                assert!(full_derived.clauses.starts_with(&derived.clauses));
            } else {
                assert_eq!(res, full, "{}: a run limit of {}", what, cap);
                whole_at.get_or_insert(cap);
            }
            if cap > 1000 + full.work + stride && whole_at.is_some() {
                break;
            }
            assert!(cap <= 1000 + 4 * full.work + 100 * stride.max(1), "{}: no run limit up to {} gives the whole result", what, cap);
            cap += stride;
        }
    }

    #[test]
    fn every_limit_gives_the_tight_sets_their_limit_or_their_whole_result() {
        tight_sweep(&everyone_anywhere(4, 4), 1, 1, "four by four");
        tight_sweep(&with_a_unit(), 2, 1, "with a unit");
        tight_sweep(&two_splits(), 2, 1, "two splits");
        tight_sweep(&by_the_other_choice(), 1, 1, "the other choice");
        tight_sweep(&everyone_anywhere(12, 12), 2, 13, "twelve by twelve");
        tight_sweep(&everyone_anywhere(40, 40), 1, 9973, "forty by forty");
    }

    #[test]
    fn large_tight_sets_are_paid_before_they_are_handed() {
        // 60 rows in 60 columns: 106,200 pairs, a column of 60 and its
        // 1,770 pair clauses in the proof
        let clauses = everyone_anywhere(60, 60);
        let (full, full_derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), None);
        assert_eq!((full.tight, full.tight_pairs), (Some("handed"), Some(60 * 1770)), "{}", full.line());
        let whole = full.tight_work.unwrap();
        for step in 0..=40u64 {
            let a = whole / 39 * step;
            let (res, derived) = tight_pass(&clauses, tight(1, a), None);
            if res.tight == Some("limit") {
                // the one tight set goes over whole or not at all (a cut
                // after it, in the read of the round after, leaves it handed)
                assert!(derived.clauses.is_empty() || derived.clauses == full_derived.clauses, "a cut at {} of {} handed {} clauses", a, whole, derived.clauses.len());
                assert_eq!(res.tight_sets, Some((!derived.clauses.is_empty()) as usize), "{}", res.line());
            } else {
                assert_eq!(res, full);
                assert_eq!(derived.clauses.len(), full_derived.clauses.len());
            }
        }
    }

    #[test]
    fn a_raised_stop_flag_ends_the_tight_sets_with_nothing_more_handed() {
        for (clauses, mode) in [(everyone_anywhere(4, 4), 1), (with_a_unit(), 2), (two_splits(), 2), (everyone_anywhere(30, 30), 1)] {
            let (full, full_derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            let f = formula(&clauses);
            let mut trip = 1u64;
            loop {
                let mut derived = nothing_derived(None);
                let stop = AtomicBool::new(false);
                let mut ticks = 1000u64;
                let short = || false;
                let (res, polls) = {
                    let mut clock = Clock::new(&mut ticks, &stop, &short, u64::MAX);
                    clock.trip_at = trip;
                    let res = go_with(&f, &mut derived, &mut clock, &tight(mode, u64::MAX / 16));
                    (res, clock.polls)
                };
                if polls < trip {
                    // the flag never went up: the whole run
                    assert_eq!(res, full);
                    break;
                }
                if res.tight.is_none() {
                    // up before the matching ended: the pass's own steps stop
                    assert_eq!(res.status, "stopped", "{}", res.line());
                    assert!(derived.clauses.is_empty());
                } else {
                    assert!(matches!(res.tight, Some("stopped") | Some("handed")), "{}", res.line());
                    assert!(full_derived.clauses.starts_with(&derived.clauses));
                }
                trip += 1;
            }
        }
    }

    #[test]
    fn the_tight_sets_cost_the_same_with_a_proof_file_and_without() {
        let path = scratch_file("tight-same-work");
        for (clauses, mode) in [(everyone_anywhere(4, 4), 1), (with_a_unit(), 2), (two_splits(), 2), (by_the_other_choice(), 2), (everyone_anywhere(25, 25), 1)] {
            let (plain, plain_derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (with, mut derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), Some(w));
            let w = derived.proof.take().unwrap();
            assert!(!w.failed);
            assert_eq!(with, plain);
            assert_eq!(derived.clauses, plain_derived.clauses);
            // a line for each clause handed, and its id kept
            assert_eq!(w.core.len() as u64, with.tight_pairs.unwrap() + with.tight_units.unwrap());
            drop(w);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_proof_of_three_rows_in_three_columns() {
        // the rows are clauses 1 to 3; column 1's pairs (1 4) (1 7) (4 7)
        // are clauses 4 to 6, column 2's 7 to 9, column 3's 10 to 12
        let path = scratch_file("tight-proof");
        let clauses = everyone_anywhere(3, 3);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (res, mut derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), Some(w));
        assert_eq!((res.tight, res.tight_pairs, res.tight_lines), (Some("handed"), Some(9), Some(18)), "{}", res.line());
        drop(derived.proof.take());
        let text = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        // 13 to 15: each column's "at most one"; 16: E, their sum, "of the
        // nine opposite literals at least six"; 17: R of rows 1 and 2; 18
        // and 19: G of rows 1 and 2 together and of row 3; 20 and 21: G of
        // row 1 and of row 2, "at most one of this row"
        assert_eq!(
            &lines[..10],
            &[
                "pseudo-Boolean proof version 3.0",
                "pol 4 1 * 5 + 6 + 2 d ;",
                "pol 7 1 * 8 + 9 + 2 d ;",
                "pol 10 1 * 11 + 12 + 2 d ;",
                "pol 13 14 + 15 + ;",
                "pol 1 2 + ;",
                "pol 16 3 + ;",
                "pol 16 17 + ;",
                "pol 18 2 + ;",
                "pol 18 1 + ;",
            ][..]
        );
        // the nine pairs, each with the G of its row as the hint
        let mut hints: Vec<(Vec<i32>, &str)> = Vec::new();
        for l in &lines[10..19] {
            let (clause, hint) = l.strip_prefix("rup ").unwrap().split_once(" >= 1 : ~ ").unwrap();
            let lits: Vec<i32> = clause.split(" 1 ").map(|t| t.trim_start_matches("1 ")).map(|t| if let Some(v) = t.strip_prefix("~x") { -v.parse::<i32>().unwrap() } else { t.strip_prefix('x').unwrap().parse().unwrap() }).collect();
            hints.push((lits, hint.trim_end_matches(" ;")));
        }
        for (lits, hint) in &hints {
            let row = (lits[0].unsigned_abs() - 1) / 3;
            assert!(lits.iter().all(|l| *l < 0 && (l.unsigned_abs() - 1) / 3 == row), "{:?}", lits);
            assert_eq!(*hint, ["20", "21", "19"][row as usize], "{:?}", lits);
        }
        assert_eq!(lines[19], "del id 13 14 15 16 17 18 19 20 21 ;");
        assert_eq!(lines.len(), 20);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_failed_proof_line_hands_nothing() {
        let clauses = everyone_anywhere(4, 4);
        let w = Writer::create("/dev/full", clauses.len() as u64).expect("/dev/full opens");
        let (res, derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), Some(w));
        assert_eq!((res.status, res.tight, res.tight_place), ("none", Some("proof-failed"), "tight-proof"), "{}", res.line());
        assert!(derived.clauses.is_empty());
        assert!(derived.proof.as_ref().unwrap().failed, "and the stage is told");
        // a writer that failed before: nothing is tried
        let mut w = Writer::create("/dev/full", clauses.len() as u64).unwrap();
        w.failed = true;
        let (res, derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), Some(w));
        assert_eq!(res.tight, Some("proof-failed"));
        assert!(derived.clauses.is_empty());
    }

    #[test]
    fn a_hand_over_without_room_leaves_the_list_as_it_was() {
        let clauses = with_a_unit();
        for fails_at in 1..=25u64 {
            crate::structure::ADD_ALL_FAILS_AT.with(|at| at.set(fails_at));
            let (res, derived) = tight_pass(&clauses, tight(2, u64::MAX / 16), None);
            crate::structure::ADD_ALL_FAILS_AT.with(|at| at.set(0));
            assert_eq!((res.tight, res.tight_place), (Some("no-room"), "tight-proof"), "{}", res.line());
            assert!(derived.clauses.is_empty());
        }
    }

    /// A DIMACS file of the tests' fixtures, as clauses.
    fn dimacs_clauses(text: &str) -> Vec<Vec<i32>> {
        let mut out = Vec::new();
        let mut c = Vec::new();
        for line in text.lines() {
            if line.starts_with('c') || line.starts_with('p') {
                continue;
            }
            for t in line.split_whitespace() {
                let l: i32 = t.parse().unwrap();
                if l == 0 {
                    out.push(std::mem::take(&mut c));
                } else {
                    c.push(l);
                }
            }
        }
        out
    }

    const SGEN1: &str = include_str!("../tests/fixtures/sgen1_sat_180_100.cnf");
    const SGEN3: &str = include_str!("../tests/fixtures/sgen3_n260_s62321009_sat.cnf");

    #[test]
    fn every_question_to_the_memory_guard_answered_no_ends_the_tight_sets() {
        // each question of the tight sets to the memory guard in turn is
        // answered "no": they end as no-room at once, with the sets handed
        // before whole and nothing of the one under way, and the pass's own
        // findings as they were. With the column clauses and their units
        // (option structmatchlift) too: the questions of the step's own and
        // of the shortened reads, and no refutation once one is refused
        let sgen1 = dimacs_clauses(SGEN1);
        let cases = [
            (everyone_anywhere(4, 4), tight(1, u64::MAX / 16), "four by four"),
            (with_a_unit(), tight(2, u64::MAX / 16), "with a unit"),
            (two_splits(), tight(2, u64::MAX / 16), "two splits"),
            (by_the_other_choice(), tight(1, u64::MAX / 16), "the other choice"),
            (sgen1, tight(2, u64::MAX / 16), "sgen1"),
            (rphp(4), lifted(1, 2, u64::MAX / 16), "rphp 4, the units"),
            (rphp(3), lifted(2, 1, u64::MAX / 16), "rphp 3, the column clauses too"),
            (one_in_a_column(), lifted(1, 1, u64::MAX / 16), "one in a column"),
            (guarded(3), lifted(2, 2, u64::MAX / 16), "guarded"),
        ];
        for (clauses, t, what) in cases {
            TIGHT_NO_AT.with(|r| r.set(0));
            TIGHT_ASKED.with(|a| a.set(0));
            let (full, full_derived) = tight_pass(&clauses, t, None);
            let asked = TIGHT_ASKED.with(|a| a.get());
            assert!(matches!(full.tight, Some("handed") | Some("refuted")) && asked >= 10, "{}: {} questions; {}", what, asked, full.line());
            assert!(t.lift == 0 || full.lift_units.unwrap() > 0, "{}: {}", what, full.line());
            for k in 1..=asked + 1 {
                TIGHT_ASKED.with(|a| a.set(0));
                TIGHT_NO_AT.with(|r| r.set(k));
                let (res, derived) = tight_pass(&clauses, t, None);
                TIGHT_NO_AT.with(|r| r.set(0));
                if k > asked {
                    assert_eq!(res, full, "{}: no question refused", what);
                    continue;
                }
                assert_eq!(res.tight, Some("no-room"), "{}: question {} refused: {}", what, k, res.line());
                assert!(!res.tight_place.is_empty() && res.tight_work <= full.tight_work, "{}: {}", what, res.line());
                assert!(full_derived.clauses.starts_with(&derived.clauses), "{}: question {}", what, k);
                assert!(!derived.refuted, "{}: question {}", what, k);
                // (a refutation comes after the sets that came before it)
                let whole = if full.tight == Some("refuted") { &full_derived.clauses[..full_derived.clauses.len() - 1] } else { &full_derived.clauses[..] };
                assert!(res.tight_sets < full.tight_sets || derived.clauses == whole, "{}: question {}: {}", what, k, res.line());
            }
        }
    }

    #[test]
    fn a_later_round_hands_nothing_an_earlier_one_handed() {
        // the two formulas of the bead: two rounds each, whose rows share
        // literals; every clause handed is new: in the file no pair, handed
        // once, and not a pair with a literal a handed unit made false
        for (text, what) in [(SGEN1, "sgen1"), (SGEN3, "sgen3")] {
            let clauses = dimacs_clauses(text);
            let file: std::collections::BTreeSet<Vec<i32>> = clauses
                .iter()
                .map(|c| {
                    let mut c = c.clone();
                    c.sort_unstable();
                    c
                })
                .collect();
            for mode in [1, 2] {
                let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
                assert_eq!((res.tight, res.tight_sets), (Some("handed"), Some(2)), "{} mode {}: {}", what, mode, res.line());
                let mut got: Vec<Vec<i32>> = derived
                    .clauses
                    .iter()
                    .map(|c| {
                        let mut c = c.clone();
                        c.sort_unstable();
                        c
                    })
                    .collect();
                let units: std::collections::BTreeSet<i32> = got.iter().filter(|c| c.len() == 1).map(|c| c[0]).collect();
                assert!(got.iter().all(|c| !file.contains(c)), "{} mode {}: a clause of the file handed", what, mode);
                assert!(got.iter().filter(|c| c.len() == 2).all(|c| !units.contains(&c[0]) && !units.contains(&c[1])), "{} mode {}", what, mode);
                let n = got.len();
                got.sort();
                got.dedup();
                assert_eq!(got.len(), n, "{} mode {}: a clause handed twice", what, mode);
                eprintln!("{} mode {}: {}", what, mode, res.line());
                // one round: the first set alone, as it was handed with two
                let (one, one_derived) = tight_pass(&clauses, Tight { mode, rounds: 1, ticks: u64::MAX / 16, cap: u64::MAX, lift: 0, lift_ticks: 0 }, None);
                assert_eq!((one.tight, one.tight_sets), (Some("handed"), Some(1)), "{}", one.line());
                assert!(derived.clauses.starts_with(&one_derived.clauses));
            }
        }
    }

    #[test]
    fn the_tight_sets_cost_the_same_every_time() {
        for (clauses, mode) in [(everyone_anywhere(20, 20), 1), (two_splits(), 2), (in_two_rounds(), 2), (by_the_other_choice(), 2)] {
            let (first, _) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            for _ in 0..3 {
                assert_eq!(tight_pass(&clauses, tight(mode, u64::MAX / 16), None).0, first);
            }
        }
    }

    #[test]
    fn what_the_tight_sets_hand_holds_in_every_model() {
        // random seatings of up to 16 literals, some with a model and some
        // without, each with its pairs in a random order: every clause the
        // tight sets hand over holds in every model
        let mut dice = Dice(7);
        let mut handed_any = 0;
        for _ in 0..400 {
            let guests = 2 + dice.below(4);
            let chairs = guests + dice.below(2);
            let mut lists: Vec<Vec<usize>> = Vec::new();
            for _ in 0..guests {
                let mut list: Vec<usize> = (0..chairs).filter(|_| dice.below(3) != 0).collect();
                if list.is_empty() {
                    list.push(dice.below(chairs));
                }
                lists.push(list);
            }
            let mut clauses = seating(&lists);
            let vars = lists.iter().map(|l| l.len()).sum::<usize>();
            if vars > 14 {
                continue;
            }
            // a few clauses of other kinds over the same variables
            for _ in 0..dice.below(3) {
                let a = 1 + dice.below(vars) as i32;
                let b = 1 + dice.below(vars) as i32;
                if a != b {
                    clauses.push(vec![-a, -b]);
                }
            }
            for k in (1..clauses.len()).rev() {
                let j = dice.below(k + 1);
                clauses.swap(j, k);
            }
            let all = models(vars, &clauses);
            for mode in [1, 2] {
                let (res, derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
                if res.status == "refuted" {
                    assert!(all.is_empty());
                    continue;
                }
                for c in &derived.clauses {
                    assert!(all.iter().all(|&m| holds(m, c)), "{:?} handed for {:?}", c, clauses);
                }
                handed_any += (!derived.clauses.is_empty()) as usize;
            }
        }
        assert!(handed_any > 50, "the tight sets handed something on {} runs only", handed_any);
    }

    // -----------------------------------------------------------------------
    // the column clauses of the tight sets and their units (option
    // structmatchlift, bead d96.134)
    // -----------------------------------------------------------------------

    /// The tight sets of `mode` with the column clauses and their units of
    /// `lift`, four rounds at the most, and `ticks` for each of the two
    /// limits.
    fn lifted(mode: i32, lift: i32, ticks: u64) -> Tight {
        Tight { mode, rounds: 4, ticks, cap: u64::MAX, lift, lift_ticks: ticks }
    }

    /// The relativized pigeonhole formula of n pigeons, as the 2022 track
    /// writes it: pigeon i sits in one of the holes, x(i,j) (rows of n
    /// literals, first); two pigeons never share a hole; a pigeon in hole j
    /// makes the guard g(j) true; and the guards that are true take a hole
    /// y(j,k) of n - 1 in a second system, (-g(j) v y(j,1) v .. v
    /// y(j,n-1)), two of them never the same one, (-g(a) v -g(b) v -y(a,k) v
    /// -y(b,k)). Every hole is taken, so every guard is true, and n guards
    /// do not fit in n - 1 holes. Variables: x 1 .. n^2, y n^2 + 1 ..
    /// n^2 + n(n - 1), g after them.
    fn rphp(n: i32) -> Vec<Vec<i32>> {
        let x = |i: i32, j: i32| n * (i - 1) + j;
        let y = |j: i32, k: i32| n * n + (n - 1) * (j - 1) + k;
        let g = |j: i32| n * n + n * (n - 1) + j;
        let mut clauses: Vec<Vec<i32>> = (1..=n).map(|i| (1..=n).map(|j| x(i, j)).collect()).collect();
        for j in 1..=n {
            for a in 1..=n {
                for b in a + 1..=n {
                    clauses.push(vec![-x(a, j), -x(b, j)]);
                }
            }
        }
        for j in 1..=n {
            for i in 1..=n {
                clauses.push(vec![-x(i, j), g(j)]);
            }
        }
        for j in 1..=n {
            let mut c = vec![-g(j)];
            c.extend((1..n).map(|k| y(j, k)));
            clauses.push(c);
        }
        for k in 1..n {
            for a in 1..=n {
                for b in a + 1..=n {
                    clauses.push(vec![-g(a), -g(b), -y(a, k), -y(b, k)]);
                }
            }
        }
        clauses
    }

    /// n guests on n chairs with a guard for each chair (a guest on chair j
    /// makes g(j) true, variables n^2 + j): every model has every guard
    /// true, and the units shorten nothing that matters.
    fn guarded(n: usize) -> Vec<Vec<i32>> {
        let mut clauses = everyone_anywhere(n, n);
        let n = n as i32;
        for j in 1..=n {
            for i in 0..n {
                clauses.push(vec![-(n * i + j), n * n + j]);
            }
        }
        clauses
    }

    /// The toy of a column with one literal of T: rows (1 v 2 v 3), (4 v 5 v
    /// 6) and (7 v 8 v 9), columns {1, 2, 4, 5, 7} and {3, 6, 8} with their
    /// pair clauses, and 9 in a column of its own (its partner 10 is in no
    /// row). In every model 9 is true: with 9 false, 7 or 8 is true; with 7
    /// the first two rows need 3 and 6, which share a column, and with 8
    /// they need two of the first column.
    fn one_in_a_column() -> Vec<Vec<i32>> {
        let mut clauses = vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 9]];
        for group in [&[1, 2, 4, 5, 7][..], &[3, 6, 8][..]] {
            for a in 0..group.len() {
                for b in a + 1..group.len() {
                    clauses.push(vec![-group[a], -group[b]]);
                }
            }
        }
        clauses.push(vec![-9, -10]);
        clauses
    }

    /// The column clauses and their units with every limit off: the
    /// tight sets' fields as without the step, and the step's own.
    #[test]
    fn the_guards_of_the_relativized_pigeons_refute_them() {
        for n in 3..=7 {
            let clauses = rphp(n);
            if n == 3 {
                assert!(models(18, &clauses).is_empty());
            }
            let (off, off_derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), None);
            assert_eq!((off.status, off.tight), ("none", Some("handed")), "n = {}: {}", n, off.line());
            assert!(!off_derived.refuted);
            for mode in [1, 2] {
                for lift in [1, 2] {
                    let what = format!("n = {}, mode {}, lift {}", n, mode, lift);
                    let (res, derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
                    // round 1: the n rows of the pigeons in the n holes, all
                    // of them tight; their in-row pairs, and the n guards;
                    // round 2, on the formula they shorten: n rows of the
                    // second system in n - 1 columns
                    assert_eq!((res.status, res.tight, res.tight_sets, res.tight_rows), ("none", Some("refuted"), Some(1), Some(n as u64)), "{}: {}", what, res.line());
                    assert_eq!((res.tight_pairs, res.tight_units), (Some((n * n * (n - 1) / 2) as u64), Some(0)), "{}: {}", what, res.line());
                    let cols = if lift == 1 { n as u64 } else { 0 };
                    assert_eq!((res.lift_clauses, res.lift_units, res.lift_reads, res.lift_fixed), (Some(cols), Some(n as u64), Some(1), Some(n as usize)), "{}: {}", what, res.line());
                    assert_eq!(res.lift_witness, Some((n as usize, n as usize - 1)), "{}: {}", what, res.line());
                    assert!(derived.refuted && derived.clauses.last().is_some_and(|c| c.is_empty()), "{}", what);
                    // the guards, and with option 1 the holes' clauses
                    let g0 = n * n + n * (n - 1);
                    for j in 1..=n {
                        assert!(derived.clauses.contains(&vec![g0 + j]), "{}: g({}) not handed", what, j);
                        let hole: Vec<i32> = (1..=n).map(|i| n * (i - 1) + j).collect();
                        assert_eq!(derived.clauses.contains(&hole), lift == 1, "{}: the clause of hole {}", what, j);
                    }
                    assert!(res.line().contains(" lift_clauses=") && res.line().contains(&format!(" lift_witness_rows={} lift_witness_columns={} ", n, n - 1)), "{}", res.line());
                    assert!(derived.notes.iter().any(|t| t.contains("refuted")), "{:?}", derived.notes);
                    // the step's own work, on the line, and the tight sets' as
                    // without it in their first round
                    assert!(res.lift_work.unwrap() > 0 && res.lift_work < res.tight_work, "{}", res.line());
                }
            }
        }
    }

    #[test]
    fn a_column_of_one_literal_of_the_set_makes_it_true() {
        let clauses = one_in_a_column();
        let all = models(10, &clauses);
        assert!(!all.is_empty() && all.iter().all(|&m| m >> 8 & 1 == 1), "9 is true in every model");
        for lift in [1, 2] {
            let (res, derived) = tight_pass(&clauses, lifted(1, lift, u64::MAX / 16), None);
            assert_eq!((res.status, res.rows, res.columns, res.matched), ("none", Some(3), Some(3), Some(3)), "{}", res.line());
            // (a): two literals of a row in two columns, 2 + 2 + 3
            assert_eq!((res.tight, res.tight_sets, res.tight_rows, res.tight_pairs, res.tight_units), (Some("handed"), Some(1), Some(3), Some(7), Some(0)), "{}", res.line());
            // the unit 9, and with option 1 the clauses of the two other
            // columns
            assert_eq!(res.lift_units, Some(1), "{}", res.line());
            let got = handed(&derived);
            assert!(got.contains(&vec![9]), "{:?}", got);
            for c in &got {
                assert!(all.iter().all(|&m| holds(m, c)), "{:?} does not hold in every model", c);
            }
            assert!(!propagation_refutes(&clauses, &[-9]), "9 follows by propagation");
            // the unit shortens the formula, and the round after has no row
            assert_eq!(res.lift_reads, Some(1), "{}", res.line());
            if lift == 1 {
                assert_eq!(res.lift_clauses, Some(2), "{}", res.line());
                assert!(got.contains(&vec![1, 2, 4, 5, 7]) && got.contains(&vec![3, 6, 8]), "{:?}", got);
            }
        }
        // without the step: (a)'s pairs alone
        let (res, derived) = tight_pass(&clauses, tight(1, u64::MAX / 16), None);
        assert_eq!((res.tight, res.tight_pairs, res.lift_units), (Some("handed"), Some(7), None), "{}", res.line());
        assert_eq!(derived.clauses.len(), 7);
    }

    #[test]
    fn guards_that_shorten_nothing_that_matters_leave_the_models() {
        for n in [3, 4] {
            let clauses = guarded(n);
            let vars = n * n + n;
            let all = models(vars, &clauses);
            assert!(!all.is_empty());
            for mode in [1, 2] {
                for lift in [1, 2] {
                    let what = format!("{} guests, mode {}, lift {}", n, mode, lift);
                    let (res, derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
                    assert_eq!((res.status, res.tight, res.lift_units, res.lift_reads), ("none", Some("handed"), Some(n as u64), Some(1)), "{}: {}", what, res.line());
                    assert!(!derived.refuted, "{}", what);
                    for c in &derived.clauses {
                        assert!(all.iter().all(|&m| holds(m, c)), "{}: {:?} does not hold in every model", what, c);
                    }
                }
            }
        }
    }

    #[test]
    fn units_that_run_into_a_conflict_by_propagation_refute() {
        // the guarded toy with (-g1 v -g2 v z) and the unit (-z): the guards
        // are handed, and propagation from them over the input finds that
        // clause false (z has no partner, so the clause is no row)
        let (z, g1, g2) = (13, 10, 11);
        let mut clauses = guarded(3);
        clauses.push(vec![-g1, -g2, z]);
        clauses.push(vec![-z]);
        assert!(models(13, &clauses).is_empty());
        for mode in [1, 2] {
            for lift in [1, 2] {
                let (res, derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
                assert_eq!((res.status, res.tight, res.lift_units, res.lift_reads, res.lift_witness), ("none", Some("refuted"), Some(3), Some(1), None), "mode {}, lift {}: {}", mode, lift, res.line());
                assert!(derived.refuted && derived.clauses.last().is_some_and(|c| c.is_empty()));
            }
        }
        // three guests on three chairs and a fourth row (10 v 11 v 12)
        // whose 10 is on chair 1 (11 and 12 have partners 13 and 14 in no
        // row): with every chair to spare taken in mode 2, the first three
        // rows are tight, and 10 is false; but each of 1, 4 and 7, the
        // chair's literals of the set, implies 10 too. The unit 10 of the
        // column meets the unit -10 of the set
        let mut clauses = everyone_anywhere(3, 3);
        clauses.push(vec![10, 11, 12]);
        for x in [1, 4, 7] {
            clauses.push(vec![-10, -x]);
            clauses.push(vec![-x, 10]);
        }
        clauses.push(vec![-11, -13]);
        clauses.push(vec![-12, -14]);
        assert!(models(14, &clauses).is_empty());
        for lift in [1, 2] {
            let (res, derived) = tight_pass(&clauses, lifted(2, lift, u64::MAX / 16), None);
            assert_eq!((res.status, res.tight, res.tight_units, res.lift_units, res.lift_reads), ("none", Some("refuted"), Some(1), Some(1), Some(1)), "lift {}: {}", lift, res.line());
            let got = handed(&derived);
            assert!(got.contains(&vec![-10]) && got.contains(&vec![10]) && derived.refuted, "{:?}", got);
        }
    }

    #[test]
    fn where_the_step_finds_nothing_the_tight_sets_are_as_without_it() {
        // the tight sets' fields and clauses as with the step off, and the
        // work higher by the step's own exactly
        let sgen1 = dimacs_clauses(SGEN1);
        let sgen3 = dimacs_clauses(SGEN3);
        for (clauses, mode, lift, what) in [
            (everyone_anywhere(4, 4), 1, 2, "four by four"),
            (everyone_anywhere(9, 9), 2, 2, "nine by nine"),
            (two_splits(), 2, 2, "two splits"),
            (by_the_other_choice(), 1, 2, "the other choice"),
            (in_two_rounds(), 2, 1, "two rounds"),
            (with_a_unit(), 2, 2, "with a unit"),
            (sgen1.clone(), 1, 2, "sgen1"),
            (sgen1, 2, 2, "sgen1"),
            (sgen3.clone(), 1, 2, "sgen3"),
            (sgen3, 2, 2, "sgen3"),
        ] {
            let what = format!("{}, mode {}, lift {}", what, mode, lift);
            let (off, off_derived) = tight_pass(&clauses, tight(mode, u64::MAX / 16), None);
            let (on, on_derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
            assert_eq!((on.lift_clauses, on.lift_units, on.lift_reads, on.lift_lines), (Some(0), Some(0), Some(0), Some(0)), "{}: {}", what, on.line());
            let extra = on.lift_work.unwrap();
            assert_eq!(on.work - extra, off.work, "{}: {} / {}", what, on.line(), off.line());
            assert_eq!(on.tight_work.unwrap() - extra, off.tight_work.unwrap(), "{}", what);
            let mut same = on.clone();
            (same.lift_clauses, same.lift_units, same.lift_reads, same.lift_fixed, same.lift_shortened, same.lift_witness, same.lift_lines, same.lift_work) = (None, None, None, None, None, None, None, None);
            (same.work, same.tight_work, same.units) = (off.work, off.tight_work, off.units);
            assert_eq!(same, off, "{}", what);
            assert!(on.units - off.units <= 8 * extra + 7 && on.units - off.units + 8 > 8 * extra, "{}: {} units more for {} ticks", what, on.units - off.units, extra);
            assert_eq!(on_derived.clauses, off_derived.clauses, "{}", what);
            assert_eq!(on_derived.notes, off_derived.notes, "{}", what);
        }
    }

    #[test]
    fn what_the_column_clauses_and_units_hand_holds_in_every_model() {
        // random seatings with guards over some chairs (a literal that every
        // guest of the chair implies) and a second system on the guards: the
        // step hands clauses and refutes, and everything it hands holds in
        // every model, and a refutation has none
        let mut dice = Dice(11);
        let (mut handed_any, mut refuted_any, mut model_kept) = (0, 0, 0);
        for _ in 0..600 {
            let guests = 2 + dice.below(3);
            let chairs = guests + dice.below(2) - (dice.below(4) == 0) as usize;
            let mut lists: Vec<Vec<usize>> = Vec::new();
            for _ in 0..guests {
                let mut list: Vec<usize> = (0..chairs).filter(|_| dice.below(4) != 0).collect();
                if list.is_empty() {
                    list.push(dice.below(chairs));
                }
                lists.push(list);
            }
            let mut clauses = seating(&lists);
            let mut vars = lists.iter().map(|l| l.len()).sum::<usize>() as i32;
            if vars > 12 {
                continue;
            }
            // guards: for some chairs a new variable that every guest on it
            // implies (or all but one, so that it is no guard)
            let mut guards = Vec::new();
            for c in 0..chairs {
                if dice.below(2) == 0 {
                    continue;
                }
                vars += 1;
                let gv = vars;
                let mut on = 0;
                let mut var = 0i32;
                for (g, list) in lists.iter().enumerate() {
                    for &k in list {
                        var += 1;
                        if k == c {
                            on += 1;
                            if dice.below(6) != 0 || on == 1 {
                                clauses.push(vec![-var, gv]);
                            }
                        }
                    }
                    let _ = g;
                }
                guards.push(gv);
            }
            // a second system: two guards true share nothing; a free hole for
            // the others
            if guards.len() >= 2 && vars + 2 <= 16 {
                let (a, b) = (guards[0], guards[1]);
                vars += 1;
                let h = vars;
                clauses.push(vec![-a, h]);
                clauses.push(vec![-b, h]);
                if dice.below(2) == 0 {
                    clauses.push(vec![-a, -b, -h]);
                }
            }
            if dice.below(3) == 0 && !guards.is_empty() {
                clauses.push(vec![-guards[dice.below(guards.len())]]);
            }
            if vars > 16 {
                continue;
            }
            for k in (1..clauses.len()).rev() {
                let j = dice.below(k + 1);
                clauses.swap(j, k);
            }
            let all = models(vars as usize, &clauses);
            for mode in [1, 2] {
                for lift in [1, 2] {
                    let (res, derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
                    if res.status == "refuted" {
                        assert!(all.is_empty());
                        continue;
                    }
                    if res.tight == Some("refuted") {
                        assert!(all.is_empty(), "the step refuted a formula with {} models: {:?}", all.len(), clauses);
                        refuted_any += 1;
                        continue;
                    }
                    for c in &derived.clauses {
                        assert!(all.iter().all(|&m| holds(m, c)), "{:?} handed for {:?}", c, clauses);
                    }
                    handed_any += (res.lift_units.unwrap_or(0) + res.lift_clauses.unwrap_or(0) > 0) as usize;
                    model_kept += (!all.is_empty() && res.lift_units.unwrap_or(0) > 0) as usize;
                }
            }
        }
        eprintln!("the step handed something on {} runs, refuted {}, units with a model {}", handed_any, refuted_any, model_kept);
        assert!(handed_any > 50 && refuted_any > 0 && model_kept > 10, "the step handed something on {} runs, refuted {}, units with a model {}", handed_any, refuted_any, model_kept);
    }

    /// Every limit of the step's own gives its limit or the whole result,
    /// and once one gives the whole result every larger one does; a cut
    /// leaves handed a part of what the whole run handed first.
    fn lift_sweep(clauses: &[Vec<i32>], mode: i32, lift: i32, stride: u64, what: &str) {
        let both = |a: u64| Tight { mode, rounds: 4, ticks: u64::MAX / 16, cap: u64::MAX, lift, lift_ticks: a };
        let (full, full_derived) = tight_pass(clauses, both(u64::MAX / 16), None);
        assert!(full.lift_units.unwrap() > 0, "{}: {}", what, full.line());
        let whole = full.lift_work.unwrap();
        let mut whole_from = None;
        let mut a = 0u64;
        loop {
            let (res, derived) = tight_pass(clauses, both(a), None);
            if res.tight == Some("limit") {
                assert!(whole_from.is_none(), "{}: cut at {} ticks after {:?} sufficed", what, a, whole_from);
                // (the step's limit counts units from where its work began,
                // its work on the line whole ticks: a cut at exactly its work
                // can be right)
                assert!(a <= whole, "{}: cut with {} ticks of {}: {}", what, a, whole, res.line());
                assert!(res.lift_work.unwrap() <= a + 1, "{}: {}", what, res.line());
                assert!(full_derived.clauses.starts_with(&derived.clauses), "{}: a limit of {} handed what the whole run did not", what, a);
            } else {
                assert_eq!(res, full, "{}: a limit of {} ticks", what, a);
                assert_eq!(derived.clauses, full_derived.clauses);
                assert!(a + 1 >= whole, "{}: the whole result with {} ticks of {}", what, a, whole);
                whole_from.get_or_insert(a);
            }
            if a > whole + stride && whole_from.is_some() {
                break;
            }
            assert!(a <= 4 * whole + 100 * stride.max(1), "{}: no limit up to {} gives the whole result ({} ticks)", what, a, whole);
            a += stride;
        }
    }

    #[test]
    fn every_limit_of_the_step_gives_its_limit_or_the_whole_result() {
        lift_sweep(&rphp(3), 1, 2, 1, "rphp 3");
        lift_sweep(&rphp(4), 2, 1, 1, "rphp 4");
        lift_sweep(&one_in_a_column(), 1, 1, 1, "one in a column");
        lift_sweep(&guarded(4), 2, 2, 1, "guarded");
        lift_sweep(&rphp(12), 1, 2, 97, "rphp 12");
    }

    #[test]
    fn the_step_costs_the_same_with_a_proof_file_and_without() {
        let path = scratch_file("lift-same-work");
        for (clauses, mode, lift) in [(rphp(3), 1, 2), (rphp(5), 1, 1), (one_in_a_column(), 1, 1), (guarded(4), 2, 2), (guarded(3), 1, 1)] {
            let (plain, plain_derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), None);
            let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
            let (with, mut derived) = tight_pass(&clauses, lifted(mode, lift, u64::MAX / 16), Some(w));
            let w = derived.proof.take().unwrap();
            assert!(!w.failed);
            assert_eq!(with, plain);
            assert_eq!(derived.clauses, plain_derived.clauses);
            assert_eq!(derived.refuted, plain_derived.refuted);
            // a line for each clause handed, and its id kept
            assert_eq!(w.core.len(), derived.clauses.len(), "{}", with.line());
            // the lines the line counts are the lines in the file
            let text = std::fs::read_to_string(&path).unwrap();
            let written = text.lines().filter(|l| l.starts_with("pol ") || l.starts_with("rup ")).count() as u64;
            assert_eq!(written, with.tight_lines.unwrap(), "{}", with.line());
            drop(w);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_proof_of_the_guards_of_three_pigeons() {
        // the proof as the lines name it: the in-row pairs, then the step's
        // A, H and column lines, the guards by `rup` with their hints, the
        // deletions; then on the shortened formula each clause that lost a
        // literal, the witness, and the empty clause
        let path = scratch_file("lift-proof");
        let clauses = rphp(3);
        let w = Writer::create(path.to_str().unwrap(), clauses.len() as u64).unwrap();
        let (res, mut derived) = tight_pass(&clauses, lifted(1, 2, u64::MAX / 16), Some(w));
        assert_eq!(res.tight, Some("refuted"), "{}", res.line());
        drop(derived.proof.take());
        let text = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        // the rows are constraints 1 to 3, the holes' pairs 4 to 12, the
        // guard clauses (-x(i,j) v g(j)) 13 to 21 (hole by hole), the second
        // system's rows 22 to 24 and its clauses of four 25 to 30. The three
        // guards g(j) = 15 + j, each from its three guard clauses and its
        // column's line
        for j in 1..=3u64 {
            let l = lines.iter().find(|l| l.starts_with(&format!("rup 1 x{} >= 1 : ~ ", 15 + j))).unwrap_or_else(|| panic!("no line for g({}):\n{}", j, text));
            let hints: Vec<u64> = l.trim_end_matches(" ;").split(" : ~ ").nth(1).unwrap().split(' ').map(|t| t.parse().unwrap()).collect();
            assert_eq!(&hints[..3], &[13 + 3 * (j - 1), 14 + 3 * (j - 1), 15 + 3 * (j - 1)][..], "{}", l);
            assert_eq!(hints.len(), 4, "{}", l);
        }
        // the second system's rows, (y(j,1) v y(j,2)) derived from (-g(j) v
        // y(j,1) v y(j,2)) and the guard's line, and its clauses of four,
        // each from two guards' lines
        for i in 22..=30u64 {
            let terms = if i <= 24 { 1 } else { 2 };
            assert!(lines.iter().any(|l| l.starts_with(&format!("pol {} ", i)) && l.matches(" +").count() == terms), "constraint {}:\n{}", i, text);
        }
        assert!(text.ends_with("rup >= 1 ;\n"), "{}", &text[text.len().saturating_sub(200)..]);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn without_room_for_the_empty_clause_nothing_is_written_or_handed_over() {
        // bead 8e2: the room for the empty clause and its kept line is asked
        // before the first line of a refutation. A "no" ends the pass, and
        // the step of implied exclusions that shares its proof, as no-room
        // with nothing in the proof and nothing handed over
        use crate::structure::RefuseRoomFor;
        let paths = [scratch_file("no-room-pass"), scratch_file("no-room-step")];
        let guests = everyone_anywhere(3, 2);
        let (pigeons, _) = holes(4, &[0, 1, 2]);
        for proof in [false, true] {
            let writer = |k: usize, clauses: &[Vec<i32>]| proof.then(|| Writer::create(paths[k].to_str().unwrap(), clauses.len() as u64).unwrap());
            let refuse = RefuseRoomFor::from(1);
            let (res, mut derived) = pass_units(&guests, u64::MAX, writer(0, &guests));
            let (step, mut step_derived) = excl_units(&pigeons, u64::MAX, writer(1, &pigeons));
            assert_eq!(refuse.asked(), 2, "one question each");
            drop(refuse);
            assert_eq!((res.status, res.place), ("no-room", "proof"), "{}", res.line());
            assert_eq!((step.status, step.place), ("no-room", "proof"), "{}", step.line());
            for d in [&mut derived, &mut step_derived] {
                assert!(!d.refuted && d.clauses.is_empty());
                if let Some(w) = d.proof.take() {
                    assert!(!w.refuted && w.core.is_empty());
                }
            }
            if proof {
                for path in &paths {
                    assert_eq!(std::fs::read_to_string(path).unwrap(), "pseudo-Boolean proof version 3.0\n", "only the stage's heading");
                }
            }
            // with the room there, both refute as before
            let (res, _) = pass_units(&guests, u64::MAX, None);
            let (step, _) = excl_units(&pigeons, u64::MAX, None);
            assert_eq!((res.status, step.status), ("refuted", "refuted"));
        }
        for path in &paths {
            let _ = std::fs::remove_file(path);
        }
    }
}
