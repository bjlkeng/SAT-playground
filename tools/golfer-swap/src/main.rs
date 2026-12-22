//! Swap-move tabu search over the weekly tables of a social golfer formula
//! (bead SAT-playground-d96.87).  A standalone prototype, no solver code:
//! `tools/golfer_swap.py` reads the tables out of the CNF, runs this search,
//! maps the schedule back to an assignment of every variable and checks it
//! against every clause.
//!
//! The state is one table per week: every slot holds one player and every
//! player one slot.  A move swaps the players of two slots of one week that
//! lie in different groups, so every slot and every player stays exactly one.
//! The cost is what such a schedule can still get wrong: pairs that meet in
//! more than one week.  `--cost dvh` counts a pair that meets k times as k - 1
//! (Dotú and Van Hentenryck 2005); `--cost clause` as k(k - 1)/2, the number of
//! the formula's "not in both weeks" clauses it makes false.  A step takes the
//! best swap that is not tabu among the swaps that move a player of a pair
//! that meets twice or more in that week (a tabu swap is taken when it gives a
//! cost below the best so far); the swap of the same two players in the same
//! week is then tabu for a random tenure.  After `--stable` steps without a
//! new best, the search goes back to the best schedule and makes `--perturb`
//! random swaps.
//!
//! Input (text, the file named as the first argument or `-`):
//!   `n g p w`, then `fixed K`, then K lines `week slot player`.
//! A slot s of a week is group s / p, position s % p.  A fixed slot keeps its
//! player.  Output: `c` lines, then `s SOLVED` and w lines of n players (the
//! player of each slot) or `s UNKNOWN`.

use std::io::{self, Read, Write};
use std::time::Instant;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03);
        for _ in 0..4 {
            r.next();
        }
        r
    }

    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 11) % n as u64) as usize
    }

    fn chance(&mut self, per_mille: u32) -> bool {
        (self.next() % 1000) < per_mille as u64
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Cost {
    Dvh,
    Clause,
}

struct Params {
    seed: u64,
    seconds: f64,
    cost: Cost,
    tmin: usize,
    tmax: usize,
    stable: u64,
    perturb: usize,
    noise: u32,
    max_steps: u64,
    report: f64,
    from_best: bool,
    /// `all`: every swap of a player of a pair met twice; `clause`: one false
    /// "not in both weeks" clause at random and the swaps of its two players in
    /// its two weeks (what the solver's walk would try from that clause).
    select_clause: bool,
}

struct Inst {
    n: usize,
    g: usize,
    p: usize,
    w: usize,
    /// [week * n + slot] -> the fixed player, if any
    fixed: Vec<Option<usize>>,
}

struct State {
    n: usize,
    p: usize,
    w: usize,
    kind: Cost,
    /// [week * n + slot] -> player
    sched: Vec<usize>,
    /// [week * n + player] -> slot
    slot_of: Vec<usize>,
    /// [a * n + b] -> weeks a and b share a group
    meet: Vec<u32>,
    cost: i64,
}

fn pair_cost(kind: Cost, k: u32) -> i64 {
    let k = k as i64;
    match kind {
        Cost::Dvh => (k - 1).max(0),
        Cost::Clause => k * (k - 1) / 2,
    }
}

/// The change of a pair's cost when it meets once more (k to k + 1).
#[inline]
fn up(kind: Cost, k: u32) -> i64 {
    match kind {
        Cost::Dvh => (k >= 1) as i64,
        Cost::Clause => k as i64,
    }
}

/// The change of a pair's cost when it meets once less (k to k - 1).
#[inline]
fn down(kind: Cost, k: u32) -> i64 {
    match kind {
        Cost::Dvh => -((k >= 2) as i64),
        Cost::Clause => -(k as i64 - 1),
    }
}

impl State {
    fn new(inst: &Inst, kind: Cost, sched: Vec<usize>) -> State {
        let (n, w) = (inst.n, inst.w);
        let mut slot_of = vec![0; w * n];
        for wk in 0..w {
            for s in 0..n {
                slot_of[wk * n + sched[wk * n + s]] = s;
            }
        }
        let mut st = State { n, p: inst.p, w, kind, sched, slot_of, meet: vec![0; n * n], cost: 0 };
        st.recount();
        st
    }

    fn recount(&mut self) {
        let (n, p) = (self.n, self.p);
        self.meet.iter_mut().for_each(|m| *m = 0);
        for wk in 0..self.w {
            for g0 in (0..n).step_by(p) {
                for i in g0..g0 + p {
                    for j in i + 1..g0 + p {
                        let (a, b) = (self.sched[wk * n + i], self.sched[wk * n + j]);
                        self.meet[a * n + b] += 1;
                        self.meet[b * n + a] += 1;
                    }
                }
            }
        }
        let mut cost = 0;
        for a in 0..n {
            for b in a + 1..n {
                cost += pair_cost(self.kind, self.meet[a * n + b]);
            }
        }
        self.cost = cost;
    }

    /// The cost change of swapping players a and b (in different groups) in week wk.
    #[inline]
    fn delta(&self, wk: usize, a: usize, b: usize) -> i64 {
        let (n, p, kind) = (self.n, self.p, self.kind);
        let sa = self.slot_of[wk * n + a];
        let sb = self.slot_of[wk * n + b];
        let (ga, gb) = (sa / p * p, sb / p * p);
        let row = &self.sched[wk * n..wk * n + n];
        let mut d = 0;
        for s in ga..ga + p {
            if s == sa {
                continue;
            }
            let c = row[s];
            d += down(kind, self.meet[a * n + c]) + up(kind, self.meet[b * n + c]);
        }
        for s in gb..gb + p {
            if s == sb {
                continue;
            }
            let c = row[s];
            d += down(kind, self.meet[b * n + c]) + up(kind, self.meet[a * n + c]);
        }
        d
    }

    fn swap(&mut self, wk: usize, a: usize, b: usize) {
        let (n, p) = (self.n, self.p);
        let d = self.delta(wk, a, b);
        let sa = self.slot_of[wk * n + a];
        let sb = self.slot_of[wk * n + b];
        let (ga, gb) = (sa / p * p, sb / p * p);
        for s in ga..ga + p {
            if s == sa {
                continue;
            }
            let c = self.sched[wk * n + s];
            self.meet[a * n + c] -= 1;
            self.meet[c * n + a] -= 1;
            self.meet[b * n + c] += 1;
            self.meet[c * n + b] += 1;
        }
        for s in gb..gb + p {
            if s == sb {
                continue;
            }
            let c = self.sched[wk * n + s];
            self.meet[b * n + c] -= 1;
            self.meet[c * n + b] -= 1;
            self.meet[a * n + c] += 1;
            self.meet[c * n + a] += 1;
        }
        self.sched[wk * n + sa] = b;
        self.sched[wk * n + sb] = a;
        self.slot_of[wk * n + a] = sb;
        self.slot_of[wk * n + b] = sa;
        self.cost += d;
    }
}

fn read_inst(text: &str) -> Inst {
    let mut it = text.split_whitespace().map(|t| t.to_string());
    let mut num = |what: &str| -> usize {
        let t = it.next().unwrap_or_else(|| panic!("input ends before {what}"));
        if t == "fixed" {
            panic!("unexpected 'fixed' at {what}");
        }
        t.parse().unwrap_or_else(|_| panic!("bad number {t} at {what}"))
    };
    let (n, g, p, w) = (num("n"), num("g"), num("p"), num("w"));
    assert_eq!(n, g * p, "n must be g * p");
    let tag = it.next().expect("input ends before 'fixed'");
    assert_eq!(tag, "fixed");
    let k: usize = it.next().expect("count").parse().expect("count");
    let mut fixed = vec![None; w * n];
    for _ in 0..k {
        let wk: usize = it.next().unwrap().parse().unwrap();
        let s: usize = it.next().unwrap().parse().unwrap();
        let pl: usize = it.next().unwrap().parse().unwrap();
        assert!(wk < w && s < n && pl < n);
        assert!(fixed[wk * n + s].is_none() || fixed[wk * n + s] == Some(pl));
        fixed[wk * n + s] = Some(pl);
    }
    for wk in 0..w {
        let mut seen = vec![false; n];
        for s in 0..n {
            if let Some(pl) = fixed[wk * n + s] {
                assert!(!seen[pl], "player {pl} fixed twice in week {wk}");
                seen[pl] = true;
            }
        }
    }
    Inst { n, g, p, w, fixed }
}

fn random_schedule(inst: &Inst, rng: &mut Rng) -> Vec<usize> {
    let (n, w) = (inst.n, inst.w);
    let mut sched = vec![0; w * n];
    for wk in 0..w {
        let mut used = vec![false; n];
        let mut open = Vec::new();
        for s in 0..n {
            match inst.fixed[wk * n + s] {
                Some(pl) => {
                    sched[wk * n + s] = pl;
                    used[pl] = true;
                }
                None => open.push(s),
            }
        }
        let mut free: Vec<usize> = (0..n).filter(|&pl| !used[pl]).collect();
        for i in (1..free.len()).rev() {
            let j = rng.below(i + 1);
            free.swap(i, j);
        }
        for (s, pl) in open.into_iter().zip(free) {
            sched[wk * n + s] = pl;
        }
    }
    sched
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage: golfer-swap INPUT|- [--seed N] [--seconds S] [--cost dvh|clause] [--tmin T] [--tmax T] [--stable N] [--perturb K] [--noise PERMILLE] [--steps N] [--report S] [--from-best 0|1]"
        );
        std::process::exit(2);
    }
    let mut prm = Params {
        seed: 0,
        seconds: 60.0,
        cost: Cost::Dvh,
        tmin: 5,
        tmax: 15,
        stable: 2000,
        perturb: 3,
        noise: 0,
        max_steps: 0,
        report: 10.0,
        from_best: true,
        select_clause: false,
    };
    let mut i = 2;
    while i < args.len() {
        let v = args.get(i + 1).cloned().unwrap_or_default();
        match args[i].as_str() {
            "--seed" => prm.seed = v.parse().unwrap(),
            "--seconds" => prm.seconds = v.parse().unwrap(),
            "--cost" => {
                prm.cost = match v.as_str() {
                    "dvh" => Cost::Dvh,
                    "clause" => Cost::Clause,
                    _ => panic!("--cost dvh|clause"),
                }
            }
            "--tmin" => prm.tmin = v.parse().unwrap(),
            "--tmax" => prm.tmax = v.parse().unwrap(),
            "--stable" => prm.stable = v.parse().unwrap(),
            "--perturb" => prm.perturb = v.parse().unwrap(),
            "--noise" => prm.noise = v.parse().unwrap(),
            "--steps" => prm.max_steps = v.parse().unwrap(),
            "--report" => prm.report = v.parse().unwrap(),
            "--from-best" => prm.from_best = v != "0",
            "--select" => {
                prm.select_clause = match v.as_str() {
                    "all" => false,
                    "clause" => true,
                    _ => panic!("--select all|clause"),
                }
            }
            o => panic!("unknown option {o}"),
        }
        i += 2;
    }
    assert!(prm.tmin <= prm.tmax);
    let mut text = String::new();
    if args[1] == "-" {
        io::stdin().lock().read_to_string(&mut text).unwrap();
    } else {
        text = std::fs::read_to_string(&args[1]).expect("read input");
    }
    let inst = read_inst(&text);
    let (n, p, w) = (inst.n, inst.p, inst.w);
    let mut rng = Rng::new(prm.seed);
    let mut st = State::new(&inst, prm.cost, random_schedule(&inst, &mut rng));
    // movable slots and players per week
    let movable: Vec<bool> = inst.fixed.iter().map(|f| f.is_none()).collect();
    let open_weeks: Vec<usize> =
        (0..w).filter(|&wk| (0..n).filter(|&s| movable[wk * n + s]).count() >= 2).collect();
    let mut tabu = vec![0u64; w * n * n];
    let mut best_cost = st.cost;
    let mut best_sched = st.sched.clone();
    let mut last_best = 0u64;
    let start = Instant::now();
    let mut next_report = prm.report;
    let mut step: u64 = 0;
    let mut conflict = vec![false; w * n];
    let mut perturbs = 0u64;
    let out = io::stdout();
    let mut out = out.lock();
    writeln!(
        out,
        "c golfer-swap n={n} g={} p={p} w={w} fixed={} open_weeks={} seed={} cost={} start={}",
        inst.g,
        inst.fixed.iter().filter(|f| f.is_some()).count(),
        open_weeks.len(),
        prm.seed,
        if prm.cost == Cost::Dvh { "dvh" } else { "clause" },
        st.cost
    )
    .unwrap();
    let mut solved = st.cost == 0;
    if open_weeks.is_empty() && !solved {
        // no week has two free slots: no move is possible
        writeln!(out, "c no movable week").unwrap();
    }
    while !solved && !open_weeks.is_empty() {
        step += 1;
        if prm.max_steps > 0 && step > prm.max_steps {
            break;
        }
        if step & 255 == 0 {
            let t = start.elapsed().as_secs_f64();
            if t >= prm.seconds {
                break;
            }
            if t >= next_report {
                writeln!(out, "c t={t:.1} step={step} cost={} best={best_cost} perturbs={perturbs}", st.cost)
                    .unwrap();
                out.flush().unwrap();
                next_report += prm.report;
            }
        }
        // players of a pair that meets twice or more, in the week of that group
        conflict.iter_mut().for_each(|c| *c = false);
        let mut any = false;
        for &wk in &open_weeks {
            for g0 in (0..n).step_by(p) {
                for i in g0..g0 + p {
                    for j in i + 1..g0 + p {
                        let (a, b) = (st.sched[wk * n + i], st.sched[wk * n + j]);
                        if st.meet[a * n + b] >= 2 {
                            conflict[wk * n + a] = true;
                            conflict[wk * n + b] = true;
                            any = true;
                        }
                    }
                }
            }
        }
        let mut chosen: Option<(usize, usize, usize)> = None;
        if any && prm.select_clause {
            // a false clause "pair (a, b) not in both weeks w1 and w2" at random:
            // a pair met k times has k(k - 1)/2 of them
            let mut total = 0u64;
            for a in 0..n {
                for b in a + 1..n {
                    let k = st.meet[a * n + b] as u64;
                    total += k * k.saturating_sub(1) / 2;
                }
            }
            let mut r = (rng.next() % total.max(1)) as u64;
            let mut pick = (0, 0);
            'outer: for a in 0..n {
                for b in a + 1..n {
                    let k = st.meet[a * n + b] as u64;
                    let c = k * k.saturating_sub(1) / 2;
                    if r < c {
                        pick = (a, b);
                        break 'outer;
                    }
                    r -= c;
                }
            }
            let (a, b) = pick;
            let weeks: Vec<usize> =
                (0..w).filter(|&wk| st.slot_of[wk * n + a] / p == st.slot_of[wk * n + b] / p).collect();
            let i1 = rng.below(weeks.len());
            let mut i2 = rng.below(weeks.len() - 1);
            if i2 >= i1 {
                i2 += 1;
            }
            let mut cands: Vec<(usize, usize, usize)> = Vec::new();
            for &wk in &[weeks[i1], weeks[i2]] {
                for &x in &[a, b] {
                    let sx = st.slot_of[wk * n + x];
                    if !movable[wk * n + sx] {
                        continue;
                    }
                    for sy in 0..n {
                        if sy / p == sx / p || !movable[wk * n + sy] {
                            continue;
                        }
                        cands.push((wk, x, st.sched[wk * n + sy]));
                    }
                }
            }
            if !cands.is_empty() {
                if prm.noise > 0 && rng.chance(prm.noise) {
                    chosen = Some(cands[rng.below(cands.len())]);
                } else {
                    let mut best_d = i64::MAX;
                    let mut ties = 0usize;
                    for &(wk, x, y) in &cands {
                        let d = st.delta(wk, x, y);
                        if d > best_d {
                            continue;
                        }
                        let (lo, hi) = if x < y { (x, y) } else { (y, x) };
                        if tabu[(wk * n + lo) * n + hi] > step && st.cost + d >= best_cost {
                            continue;
                        }
                        if d < best_d {
                            best_d = d;
                            ties = 1;
                            chosen = Some((wk, x, y));
                        } else {
                            ties += 1;
                            if rng.below(ties) == 0 {
                                chosen = Some((wk, x, y));
                            }
                        }
                    }
                }
            }
        } else if any && !(prm.noise > 0 && rng.chance(prm.noise)) {
            let mut best_d = i64::MAX;
            let mut ties = 0u64;
            for &wk in &open_weeks {
                for a in 0..n {
                    if !conflict[wk * n + a] {
                        continue;
                    }
                    let sa = st.slot_of[wk * n + a];
                    if !movable[wk * n + sa] {
                        continue;
                    }
                    let ga = sa / p;
                    for sb in 0..n {
                        if sb / p == ga || !movable[wk * n + sb] {
                            continue;
                        }
                        let b = st.sched[wk * n + sb];
                        if conflict[wk * n + b] && b < a {
                            continue; // seen from b's side
                        }
                        let d = st.delta(wk, a, b);
                        if d > best_d {
                            continue;
                        }
                        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                        if tabu[(wk * n + lo) * n + hi] > step && st.cost + d >= best_cost {
                            continue;
                        }
                        if d < best_d {
                            best_d = d;
                            ties = 1;
                            chosen = Some((wk, a, b));
                        } else {
                            ties += 1;
                            if rng.below(ties as usize) == 0 {
                                chosen = Some((wk, a, b));
                            }
                        }
                    }
                }
            }
        }
        if chosen.is_none() {
            // a random swap of a conflicting player, or any random swap
            let mut tries = 0;
            while chosen.is_none() && tries < 1000 {
                tries += 1;
                let wk = open_weeks[rng.below(open_weeks.len())];
                let sa = rng.below(n);
                let sb = rng.below(n);
                if sa / p == sb / p || !movable[wk * n + sa] || !movable[wk * n + sb] {
                    continue;
                }
                let a = st.sched[wk * n + sa];
                if any && !conflict[wk * n + a] && tries < 500 {
                    continue;
                }
                chosen = Some((wk, a, st.sched[wk * n + sb]));
            }
        }
        let Some((wk, a, b)) = chosen else { break };
        st.swap(wk, a, b);
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        tabu[(wk * n + lo) * n + hi] = step + (prm.tmin + rng.below(prm.tmax - prm.tmin + 1)) as u64;
        if st.cost < best_cost {
            best_cost = st.cost;
            best_sched.copy_from_slice(&st.sched);
            last_best = step;
            if st.cost == 0 {
                solved = true;
                break;
            }
        } else if step - last_best > prm.stable {
            perturbs += 1;
            if prm.from_best {
                st = State::new(&inst, prm.cost, best_sched.clone());
            }
            for _ in 0..prm.perturb {
                // a random swap of two free slots in different groups of one
                // week (the week has two free slots; when they share a group
                // no such swap exists, and the week is skipped after a while)
                let mut tries = 0;
                while tries < 1000 {
                    tries += 1;
                    let wk = open_weeks[rng.below(open_weeks.len())];
                    let sa = rng.below(n);
                    let sb = rng.below(n);
                    if sa / p == sb / p || !movable[wk * n + sa] || !movable[wk * n + sb] {
                        continue;
                    }
                    let (x, y) = (st.sched[wk * n + sa], st.sched[wk * n + sb]);
                    st.swap(wk, x, y);
                    break;
                }
                // a random swap can reach a model, or a new best: keep it
                if st.cost < best_cost {
                    best_cost = st.cost;
                    best_sched.copy_from_slice(&st.sched);
                }
                if st.cost == 0 {
                    solved = true;
                    break;
                }
            }
            last_best = step;
        }
    }
    let t = start.elapsed().as_secs_f64();
    // an independent recount of the final schedule before anything is claimed
    let mut check = State::new(&inst, Cost::Dvh, if solved { st.sched.clone() } else { best_sched.clone() });
    check.recount();
    writeln!(
        out,
        "c done t={t:.3} steps={step} best={best_cost} perturbs={perturbs} recount_dvh={} steps_per_s={:.0}",
        check.cost,
        step as f64 / t.max(1e-9)
    )
    .unwrap();
    if solved && check.cost == 0 {
        writeln!(out, "s SOLVED").unwrap();
        for wk in 0..w {
            let row: Vec<String> = (0..n).map(|s| st.sched[wk * n + s].to_string()).collect();
            writeln!(out, "{}", row.join(" ")).unwrap();
        }
    } else {
        writeln!(out, "s UNKNOWN").unwrap();
    }
}
