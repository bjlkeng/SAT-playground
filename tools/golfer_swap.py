#!/usr/bin/env python3
"""Swap moves over two-way exactly-one tables, prototype on the social golfer
table formulas (bead SAT-playground-d96.87).  Measurement only, no solver code.

The free-choice walk of the solver (src/freewalk.rs) changes one choice at a
time.  In the social golfer table formulas the choices form tables: per week,
a slot row "this slot holds exactly one player" (an exactly-one constraint,
written as one clause and its pairwise exclusions) and a player column "this
player holds a slot" (an at-least-one clause with one literal of every slot
row of the week).  With as many slots as players the columns are exactly-one
too.  Changing one slot's player breaks a column; swapping the players of two
slots keeps every row and column exact.  This tool asks whether a search that
swaps finds models where the walk does not.

  read CNF [--json OUT]   read the tables, the golfer layer on top, and say
                          which clauses the reading accounts for
  walk CNF [--seed N] [--seconds S] [--model FILE] [--search-args '...']
                          read, search (tools/golfer-swap), map the schedule
                          back to every variable, check it against every
                          clause here and with tools/verify_sat.py
  run --out DIR --cnf PATH ... [--seeds 0,1,2] [--seconds 300]
      [--cores 0-11] [--search-args '...']
                          one walk per formula and seed, each on its own core;
                          DIR/results.tsv
  selftest                a hand-made 2-week, 4-player formula: the reading,
                          the map back, and a broken model refused

How the tables are read (nothing in this step knows the puzzle):
1. A row is a positive clause whose literals exclude each other pairwise by
   two-literal clauses (an exactly-one constraint).
2. A column is any other positive clause whose literals all lie in rows, one
   in each of a set of rows R.  A table is a set R of m rows with m columns
   over them that hold every literal of the rows: then every column is an
   exactly-one constraint too (m literals true in m rows, each column at
   least one).

The golfer layer (what the search scores): a variable y defined as the OR of
the cells of one column in p rows (clauses (-y x1 ... xp) and (-xi y)) says
"this player is in this group"; the p rows are a group.  A clause
(-y_a -y_b q) says that players a and b in one group make q true, "a and b
meet this week"; the two-literal clauses (-q -q') over the weeks say "a pair
meets at most once".  Players are matched across weeks through those
two-literal clauses.  Every clause of the formula must be one of these kinds
(or a unit fixing a cell), or the reading refuses the formula.

The 2026 suite is not read (plan section 8: it is the holdout).
"""
from __future__ import annotations

import argparse
import itertools
import json
import lzma
import gzip
import os
import queue
import shlex
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
SEARCH = TOOLS / "golfer-swap" / "target" / "release" / "golfer-swap"
VERIFY = TOOLS / "verify_sat.py"


class Refused(Exception):
    pass


def read_cnf(path):
    p = str(path)
    if "sat-comp-2026" in p:
        raise SystemExit("the 2026 suite is the holdout and is not read")
    opener = lzma.open if p.endswith(".xz") else gzip.open if p.endswith(".gz") else open
    nv = None
    clauses = []
    cur = []
    with opener(p, "rt") as f:
        for line in f:
            if line.startswith("p"):
                nv = int(line.split()[2])
                continue
            if line.startswith("c"):
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(v)
    if cur:
        clauses.append(tuple(cur))
    return nv, clauses


def read_tables(nv, clauses):
    """The generic step: rows (exactly-one) and tables (rows with columns)."""
    neg2 = set()
    for c in clauses:
        if len(c) == 2 and c[0] < 0 and c[1] < 0:
            a, b = -c[0], -c[1]
            neg2.add((min(a, b), max(a, b)))
    rows = []
    row_of = {}
    positive = [c for c in clauses if len(c) >= 2 and all(l > 0 for l in c)]
    for c in positive:
        lits = sorted(set(c))
        if len(lits) < 2:
            continue
        if all((a, b) in neg2 for a, b in itertools.combinations(lits, 2)):
            if any(v in row_of for v in lits):
                continue  # rows taken first come first, sharing no variable
            rid = len(rows)
            rows.append(lits)
            for v in lits:
                row_of[v] = rid
    blocks = defaultdict(list)
    for c in positive:
        lits = sorted(set(c))
        if all(v in row_of for v in lits):
            rs = [row_of[v] for v in lits]
            if len(set(rs)) == len(rs) and not (len(rs) and rows[rs[0]] == lits):
                blocks[frozenset(rs)].append(lits)
    tables = []
    for rset, cols in blocks.items():
        m = len(rset)
        cols = sorted(set(map(tuple, cols)))
        if len(cols) != m or any(len(rows[r]) != m for r in rset):
            continue
        cells = set(v for r in rset for v in rows[r])
        if set(v for col in cols for v in col) != cells or sum(len(c) for c in cols) != len(cells):
            continue
        tables.append({"rows": sorted(rset), "cols": [list(c) for c in cols]})
    return rows, row_of, tables


def read_golfer(nv, clauses):
    rows, row_of, tables = read_tables(nv, clauses)
    if not tables:
        raise Refused("no table")
    cell = {}  # var -> (table, row index in table, column index in table)
    for t, tb in enumerate(tables):
        rix = {r: i for i, r in enumerate(tb["rows"])}
        for ci, col in enumerate(tb["cols"]):
            for v in col:
                cell[v] = (t, rix[row_of[v]], ci)
    m = len(tables[0]["rows"])
    if any(len(tb["rows"]) != m for tb in tables):
        raise Refused("tables of different sizes")
    # y: (-y x1 .. xp) with (-xi y): cells of one column in p rows of one table
    pos2 = set()
    for c in clauses:
        if len(c) == 2:
            pos2.add(c)
            pos2.add((c[1], c[0]))
    ydef = {}  # y -> (table, column, rows tuple)
    used = set()
    for idx, c in enumerate(clauses):
        if len(c) >= 2 and c[0] < 0 and all(l > 0 for l in c[1:]):
            y = -c[0]
            xs = c[1:]
            if not all(x in cell for x in xs):
                continue
            ts = {cell[x][0] for x in xs}
            cs = {cell[x][2] for x in xs}
            if len(ts) != 1 or len(cs) != 1:
                continue
            if not all((-x, y) in pos2 for x in xs):
                continue
            rs = tuple(sorted(cell[x][1] for x in xs))
            if len(set(rs)) != len(rs) or y in ydef:
                continue
            ydef[y] = (ts.pop(), cs.pop(), rs)
            used.add(idx)
    if not ydef:
        raise Refused("no membership definitions")
    groups = defaultdict(set)  # table -> set of row tuples
    for y, (t, c, rs) in ydef.items():
        groups[t].add(rs)
    p = None
    for t in range(len(tables)):
        gs = groups.get(t, set())
        if not gs:
            raise Refused(f"table {t} has no groups")
        flat = sorted(r for g in gs for r in g)
        if flat != list(range(m)):
            raise Refused(f"the groups of table {t} do not partition its rows")
        sizes = {len(g) for g in gs}
        if len(sizes) != 1:
            raise Refused("groups of different sizes")
        sz = sizes.pop()
        if p is None:
            p = sz
        elif p != sz:
            raise Refused("groups of different sizes")
    group_index = {}  # (table, rows tuple) -> group number
    for t in range(len(tables)):
        for gi, g in enumerate(sorted(groups[t])):
            group_index[(t, g)] = gi
    yof = {}  # (table, group, column) -> y
    for y, (t, c, rs) in ydef.items():
        key = (t, group_index[(t, rs)], c)
        if key in yof:
            raise Refused("two definitions of one membership")
        yof[key] = y
    ninfo = {y: (t, group_index[(t, rs)], c) for y, (t, c, rs) in ydef.items()}
    # meetings: (-y_a -y_b q), y_a and y_b of one group, two columns
    meet = defaultdict(set)  # q -> set of (table, group, col pair)
    for idx, c in enumerate(clauses):
        if len(c) == 3:
            neg = [-l for l in c if l < 0 and -l in ninfo]
            posl = [l for l in c if l > 0 and l not in ninfo and l not in cell]
            if len(neg) == 2 and len(posl) == 1:
                (ta, ga, ca), (tb, gb, cb) = ninfo[neg[0]], ninfo[neg[1]]
                if ta == tb and ga == gb and ca != cb:
                    meet[posl[0]].add((ta, ga, (min(ca, cb), max(ca, cb))))
                    used.add(idx)
    qinfo = {}  # q -> (table, col pair)
    for q, entries in meet.items():
        ts = {e[0] for e in entries}
        prs = {e[2] for e in entries}
        gs = {e[1] for e in entries}
        if len(ts) != 1 or len(prs) != 1 or len(gs) != m // p:
            raise Refused("a meeting variable that is not one pair in one week")
        qinfo[q] = (ts.pop(), prs.pop())
    # week-pair exclusions (-q -q'): match the players of every week to week 0's
    excl = defaultdict(set)
    for idx, c in enumerate(clauses):
        if len(c) == 2 and c[0] < 0 and c[1] < 0 and -c[0] in qinfo and -c[1] in qinfo:
            excl[-c[0]].add(-c[1])
            excl[-c[1]].add(-c[0])
            used.add(idx)
    pair_q = {}
    for q, (t, pr) in qinfo.items():
        pair_q[(t, pr)] = q
    w = len(tables)
    player = [dict() for _ in range(w)]  # table -> column -> player (week 0's column)
    player[0] = {c: c for c in range(m)}
    for t in range(1, w):
        image = defaultdict(list)
        for (tt, pr), q in pair_q.items():
            if tt != t:
                continue
            partners = [qinfo[q2] for q2 in excl[q] if qinfo[q2][0] == 0]
            if len(partners) != 1:
                raise Refused(f"pair {pr} of week {t} has {len(partners)} images in week 0")
            for col in pr:
                image[col].append(set(partners[0][1]))
        for col in range(m):
            common = set.intersection(*image[col]) if image[col] else set()
            if len(common) != 1:
                raise Refused(f"column {col} of week {t} matches {len(common)} players")
            player[t][col] = common.pop()
        if sorted(player[t].values()) != list(range(m)):
            raise Refused(f"week {t}'s columns do not match the players one to one")
    # every two-literal clause (-q -q') has to be between two weeks of one pair
    for q, others in excl.items():
        t, pr = qinfo[q]
        pl = tuple(sorted(player[t][c] for c in pr))
        for q2 in others:
            t2, pr2 = qinfo[q2]
            if t2 == t or tuple(sorted(player[t2][c] for c in pr2)) != pl:
                raise Refused("a 'not both' clause between meetings of different pairs or one week")
    # account for every clause
    kinds = defaultdict(int)
    units = []
    row_set = {tuple(r) for r in rows}
    col_set = {tuple(c) for tb in tables for c in tb["cols"]}
    for idx, c in enumerate(clauses):
        if idx in used:
            kinds["meeting or membership or once-only"] += 1
            continue
        s = tuple(sorted(set(c)))
        if len(c) == 1:
            if c[0] > 0 and c[0] in cell:
                units.append(c[0])
                kinds["unit fixing a cell"] += 1
                continue
            raise Refused(f"unit {c[0]} not on a cell")
        if s in row_set:
            kinds["row"] += 1
            continue
        if s in col_set:
            kinds["column"] += 1
            continue
        if len(c) == 2 and c[0] < 0 and c[1] < 0:
            a, b = -c[0], -c[1]
            if a in cell and b in cell and cell[a][:2] == cell[b][:2]:
                kinds["row exclusion"] += 1
                continue
            if a in ninfo and b in ninfo:
                (ta, ga, ca), (tb, gb, cb) = ninfo[a], ninfo[b]
                if ta == tb and ca == cb and ga != gb:
                    kinds["one group a week"] += 1
                    continue
        if len(c) == 2:
            lo, hi = sorted(c)
            if lo < 0 and -lo in cell and hi in ninfo:
                t, r, ci = cell[-lo]
                yt, yg, yc = ninfo[hi]
                if yt == t and yc == ci and any(r in g and group_index[(t, g)] == yg for g in groups[t]):
                    kinds["membership"] += 1
                    continue
        raise Refused(f"clause {c} is of no kind the reading knows")
    g = m // p
    # slot numbering for the search: group gi, position k -> slot gi * p + k
    slot = [dict() for _ in range(w)]  # table -> row index -> slot
    for t in range(w):
        for (tt, gtuple), gi in group_index.items():
            if tt != t:
                continue
            for k, r in enumerate(gtuple):
                slot[t][r] = gi * p + k
    fixed = []
    for v in units:
        t, r, ci = cell[v]
        fixed.append((t, slot[t][r], player[t][ci]))
    return {
        "nv": nv, "m": m, "g": g, "p": p, "w": w, "tables": tables, "cell": cell,
        "slot": slot, "player": player, "yof": yof, "pair_q": pair_q, "fixed": fixed,
        "kinds": dict(kinds), "group_index": group_index, "rows_total": len(rows),
    }


def assignment(rd, sched):
    """Every variable from a schedule: sched[week][slot] = player."""
    m, p, w = rd["m"], rd["p"], rd["w"]
    true = set()
    inv_slot = [{s: r for r, s in rd["slot"][t].items()} for t in range(w)]
    inv_player = [{pl: c for c, pl in rd["player"][t].items()} for t in range(w)]
    for t in range(w):
        tb = rd["tables"][t]
        for s in range(m):
            pl = sched[t][s]
            r = inv_slot[t][s]
            c = inv_player[t][pl]
            row = tb["rows"][r]
            # the cell of row r and column c
            colset = set(tb["cols"][c])
            hits = [v for v in rd["rows_lits"][row] if v in colset]
            assert len(hits) == 1
            true.add(hits[0])
        for gi in range(m // p):
            members = [sched[t][gi * p + k] for k in range(p)]
            for pl in members:
                true.add(rd["yof"][(t, gi, inv_player[t][pl])])
            for a, b in itertools.combinations(members, 2):
                ca, cb = inv_player[t][a], inv_player[t][b]
                true.add(rd["pair_q"][(t, (min(ca, cb), max(ca, cb)))])
    return true


def check(clauses, true):
    bad = 0
    for c in clauses:
        if not any((l > 0) == (abs(l) in true) for l in c):
            bad += 1
    return bad


def write_model(path, nv, true):
    with open(path, "w") as f:
        f.write("s SATISFIABLE\n")
        for start in range(1, nv + 1, 20):
            lits = [str(v if v in true else -v) for v in range(start, min(start + 20, nv + 1))]
            f.write("v " + " ".join(lits) + "\n")
        f.write("v 0\n")


def prepare(path):
    nv, clauses = read_cnf(path)
    rd = read_golfer(nv, clauses)
    rows, row_of, _ = read_tables(nv, clauses)
    rd["rows_lits"] = rows
    return nv, clauses, rd


def search_input(rd):
    lines = [f"{rd['m']} {rd['g']} {rd['p']} {rd['w']}", f"fixed {len(rd['fixed'])}"]
    lines += [f"{t} {s} {pl}" for t, s, pl in rd["fixed"]]
    return "\n".join(lines) + "\n"


def walk_one(path, seed, seconds, search_args, model_path, core=None, scratch=None):
    if core is not None:
        # the whole job on its core: the reading, the checks and every child
        # process (a child inherits the thread's affinity)
        os.sched_setaffinity(0, {core})
    t0 = time.time()
    nv, clauses, rd = prepare(path)
    t_read = time.time() - t0
    cmd = [str(SEARCH), "-", "--seed", str(seed), "--seconds", str(seconds)] + shlex.split(search_args)
    t1 = time.time()
    res = subprocess.run(cmd, input=search_input(rd), capture_output=True, text=True,
                         timeout=seconds + 120)
    t_search = time.time() - t1
    out = res.stdout.splitlines()
    done = [l for l in out if l.startswith("c done")]
    info = dict(kv.split("=", 1) for kv in done[-1].split()[2:]) if done else {}
    row = {"cnf": Path(path).name, "seed": seed, "read_s": f"{t_read:.2f}",
           "search_s": info.get("t", ""), "steps": info.get("steps", ""), "best": info.get("best", ""),
           "perturbs": info.get("perturbs", ""), "status": "UNKNOWN", "own_check": "", "verify_sat": ""}
    # a search that failed (a panic, a kill, an option it refused) is a
    # failure, not an unsuccessful search
    if res.returncode != 0 or not ({"s SOLVED", "s UNKNOWN"} & set(out)) or not done:
        row["status"] = "FAIL"
        row["own_check"] = f"exit {res.returncode}: " + res.stderr.strip().replace("\n", " ")[-200:]
        return row, res.stdout + res.stderr
    if "s SOLVED" in out:
        k = out.index("s SOLVED")
        sched = [list(map(int, l.split())) for l in out[k + 1:k + 1 + rd["w"]]]
        for t, s, pl in rd["fixed"]:
            assert sched[t][s] == pl, "a fixed slot moved"
        true = assignment(rd, sched)
        bad = check(clauses, true)
        row["own_check"] = "ok" if bad == 0 else f"{bad} false"
        write_model(model_path, nv, true)
        # tools/verify_sat.py reads plain or .gz files
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, dir=scratch) as tf:
            tf.write(f"p cnf {nv} {len(clauses)}\n")
            for c in clauses:
                tf.write(" ".join(map(str, c)) + " 0\n")
            plain = tf.name
        try:
            v = subprocess.run([sys.executable, str(VERIFY), plain, str(model_path)],
                               capture_output=True, text=True)
            row["verify_sat"] = "ok" if v.returncode == 0 else ("FAIL " + v.stderr.strip()[:200])
        finally:
            os.unlink(plain)
        row["status"] = "SAT" if bad == 0 and v.returncode == 0 else "BAD"
    return row, res.stdout


def cmd_read(a):
    nv, clauses, rd = prepare(a.cnf)
    print(f"variables {nv} clauses {len(clauses)} rows {rd['rows_total']} tables {rd['w']} of "
          f"{rd['m']}x{rd['m']} groups {rd['g']} of {rd['p']} fixed cells {len(rd['fixed'])}")
    for k, v in sorted(rd["kinds"].items()):
        print(f"  {k}: {v}")
    fixed_weeks = defaultdict(int)
    for t, s, pl in rd["fixed"]:
        fixed_weeks[t] += 1
    if fixed_weeks:
        print("  fixed cells by week:", dict(sorted(fixed_weeks.items())))


def cmd_walk(a):
    model = a.model or os.path.join(tempfile.gettempdir(), Path(a.cnf).name + ".model")
    row, out = walk_one(a.cnf, a.seed, a.seconds, a.search_args, model)
    sys.stdout.write("".join(l + "\n" for l in out.splitlines() if l.startswith("c ")))
    print("\t".join(f"{k}={v}" for k, v in row.items()))


def parse_cores(spec):
    cores = []
    for part in spec.split(","):
        if "-" in part:
            lo, hi = map(int, part.split("-"))
            cores += list(range(lo, hi + 1))
        else:
            cores.append(int(part))
    return cores


def cmd_run(a):
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "logs").mkdir(exist_ok=True)
    (out / "models").mkdir(exist_ok=True)
    seeds = [int(s) for s in a.seeds.split(",")]
    jobs = [(c, s) for c in a.cnf for s in seeds]
    cores = queue.Queue()
    for c in parse_cores(a.cores):
        cores.put(c)
    rows = []

    def one(job):
        cnf, seed = job
        core = cores.get()
        try:
            name = Path(cnf).name.split("-", 1)[-1].replace(".cnf.xz", "")
            model = out / "models" / f"{name}.s{seed}.model"
            row, log = walk_one(cnf, seed, a.seconds, a.search_args, model, core=core, scratch=a.scratch)
            (out / "logs" / f"{name}.s{seed}.log").write_text(log)
            if row["status"] != "SAT" and model.exists():
                model.unlink()
            print("\t".join(str(row[k]) for k in row), flush=True)
            return row
        finally:
            cores.put(core)

    with ThreadPoolExecutor(max_workers=len(parse_cores(a.cores))) as ex:
        rows = list(ex.map(one, jobs))
    keys = list(rows[0].keys())
    with open(out / "results.tsv", "w") as f:
        f.write("\t".join(keys) + "\n")
        for r in rows:
            f.write("\t".join(str(r[k]) for k in keys) + "\n")


def toy(w=2):
    """A 4-player, 2-groups-of-2, w-week formula written like the table models."""
    n, g, p = 4, 2, 2
    pairs = list(itertools.combinations(range(n), 2))
    nq = w * len(pairs)
    first_y = nq + 1
    first_x = first_y + w * g * n

    def q(week, a, b):
        return 1 + week * len(pairs) + pairs.index((min(a, b), max(a, b)))

    def y(week, grp, pl):
        return first_y + (grp * w + week) * n + pl

    def x(week, grp, pos, pl):
        return first_x + ((pos * g + grp) * w + week) * n + pl

    cl = []
    for week in range(w):
        for grp in range(g):
            for pos in range(p):
                lits = [x(week, grp, pos, pl) for pl in range(n)]
                cl.append(tuple(lits))
                cl += [(-a, -b) for a, b in itertools.combinations(lits, 2)]
            for pl in range(n):
                xs = [x(week, grp, pos, pl) for pos in range(p)]
                cl.append((-y(week, grp, pl),) + tuple(xs))
                cl += [(-xx, y(week, grp, pl)) for xx in xs]
            for a, b in pairs:
                cl.append((-y(week, grp, a), -y(week, grp, b), q(week, a, b)))
        for pl in range(n):
            cl.append(tuple(sorted(x(week, grp, pos, pl) for grp in range(g) for pos in range(p))))
            cl += [(-y(week, g1, pl), -y(week, g2, pl)) for g1, g2 in itertools.combinations(range(g), 2)]
    for a, b in pairs:
        for w1, w2 in itertools.combinations(range(w), 2):
            cl.append((-q(w1, a, b), -q(w2, a, b)))
    return first_x + w * g * p * n - 1, cl


def cmd_selftest(a):
    nv, cl = toy(2)
    rd = read_golfer(nv, cl)
    rows, _, _ = read_tables(nv, cl)
    rd["rows_lits"] = rows
    assert (rd["m"], rd["g"], rd["p"], rd["w"]) == (4, 2, 2, 2), rd
    good = [[0, 1, 2, 3], [0, 2, 1, 3]]  # week 0: {0,1},{2,3}; week 1: {0,2},{1,3}
    # map the search's players and slots onto week 0's columns: build through the reading
    true = assignment(rd, good)
    assert check(cl, true) == 0, "a good schedule must satisfy every clause"
    bad = [[0, 1, 2, 3], [1, 0, 3, 2]]  # the same pairs twice
    assert check(cl, assignment(rd, bad)) > 0, "a schedule that repeats a pair must fail"
    nv3, cl3 = toy(3)  # four players, pairs, three weeks: a 1-factorisation of K4, satisfiable
    rd3 = read_golfer(nv3, cl3)
    rows3, _, _ = read_tables(nv3, cl3)
    rd3["rows_lits"] = rows3
    assert rd3["w"] == 3
    # a broken formula is refused: drop one row exclusion so a row is not exactly-one
    broken = [c for c in cl if c != next(c for c in cl if len(c) == 2 and c[0] < 0 and c[1] < 0)]
    try:
        read_golfer(nv, broken)
    except Refused:
        pass
    else:
        raise AssertionError("a row without its exclusion must be refused")
    searched = SEARCH.exists()
    if searched:
        inp = search_input(rd3)
        res = subprocess.run([str(SEARCH), "-", "--seed", "1", "--seconds", "5"], input=inp,
                             capture_output=True, text=True)
        o = res.stdout.splitlines()
        assert "s SOLVED" in o, res.stdout
        k = o.index("s SOLVED")
        sched = [list(map(int, l.split())) for l in o[k + 1:k + 4]]
        assert check(cl3, assignment(rd3, sched)) == 0
    print("selftest ok" if searched else f"selftest ok, but the search was not checked: {SEARCH} is not built")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("read")
    r.add_argument("cnf")
    r.set_defaults(fn=cmd_read)
    wk = sub.add_parser("walk")
    wk.add_argument("cnf")
    wk.add_argument("--seed", type=int, default=0)
    wk.add_argument("--seconds", type=float, default=60)
    wk.add_argument("--model")
    wk.add_argument("--search-args", default="")
    wk.set_defaults(fn=cmd_walk)
    rn = sub.add_parser("run")
    rn.add_argument("--out", required=True)
    rn.add_argument("--cnf", nargs="+", required=True)
    rn.add_argument("--seeds", default="0,1,2")
    rn.add_argument("--seconds", type=float, default=300)
    rn.add_argument("--cores", default="0-11")
    rn.add_argument("--search-args", default="")
    rn.add_argument("--scratch", default=None)
    rn.set_defaults(fn=cmd_run)
    st = sub.add_parser("selftest")
    st.set_defaults(fn=cmd_selftest)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
