#!/usr/bin/env python3
"""Weighted sums written as decision diagrams, read back out of a CNF
(bead SAT-playground-d96.16).  A reader and a yardstick; no part of the solver.

The formulas it was written for are the `pcmax-scheduling` formulas of the
2024 main track (Akram and Schreiber): n jobs with known durations go on m
identical machines so that no machine works longer than U.  The file has

  - a variable a(j, x) for "job j is on machine x", and for every job the
    rule "exactly one machine" (one long clause and a clause for every pair;
    a job with one machine left is a unit clause);
  - for every machine a decision diagram for "the durations of my jobs add up
    to at most U".  A node is a variable v with a decision variable a and two
    children: (-v, a, lo) says "at v, a false: go to lo", (-v, -a, hi) says
    "at v, a true: go to hi".  The root and the true end are unit clauses, the
    false end is a negative unit;
  - pruning rules on top, clauses of negative literals only: over two job
    variables, over a node and a job variable, and over two nodes and a job
    variable.

The durations are not in the file.  What the file fixes is, for every machine,
which sets of its jobs are allowed, so the reader looks for durations and a
room for every machine that allow exactly those sets (any such numbers state
the same problem).  It finds them with a linear program and then *checks them
exactly*, with whole numbers and no solver: in every diagram the heaviest set
of jobs on a path to the true end weighs at most the room, and the lightest
set on a path to the false end weighs more.  That check is the whole proof
that a diagram is the weighted sum.

Commands (run with ~/.cache/sat13-cpsat/venv/bin/python; `order` and `units`
need no package, and `detect` needs none to tell counters):

  read FILE [--json OUT]    the reading: jobs, machines, the durations and rooms
                            found, every clause's role, the exact check
  detect FILE...            one line a file: diagrams, and whether they are
                            counters (all weights one) or weighted sums: with
                            one weight a job, with one weight a variable, or
                            every diagram with weights of its own
                            (weighted-sums-own-weights).  "not-sums" is written
                            only when a diagram is proved to be no weighted
                            sum, and says how many are; "not-decided" when
                            weights were neither found nor ruled out
  propagate FILE...         what one machine's sum forces and the clauses do
                            not.  Draws partial placements (1 to --depth jobs
                            on machines where they fit; --samples of them, from
                            --seed), and counts the job variables the sums
                            then force false (the job no longer fits the room
                            left) and how many of those plain unit propagation
                            over the file's clauses sets false too.  Three
                            rows a file: no job placed, any jobs, the first
                            jobs of the order the diagrams read them in (when
                            the diagrams share no order, that row is named
                            no-shared-diagram-order and holds no number).
                            With --true V,V: one placement by hand, listed
  implied FILE [--out OUT]  the clauses one machine's sum implies and the file
                            lacks: a job that does not fit alone, two jobs
                            that do not fit together, three that do not while
                            every two do (counted; written with --triples-max).
                            Each is tested before it is written
  solve FILE [--method M]   the bare problem (jobs, durations, rooms, which
                            machines a job may use) given to CP-SAT or to the
                            plain search written here; or the whole formula
                            given to CP-SAT with the sums stated beside it
  units FILE SCHEDULE       the schedule as unit clauses for the formula
  rules FILE                the pruning clauses counted by what they say, in
                            the terms of the reading ("equal duration" is by
                            the durations in hand; a line on stderr says
                            whether those are the smallest)
  order FILE                the job variables in the order the diagrams read
                            them (longest job first), comma separated: the
                            list for the solver's decide-first hook
                            (SAT_CTL_VARS with --ctlfirst=1 --ctlsplit=0).
                            No list when the diagrams share no order
  selftest                  toys made here, read back and solved

Found, ruled out, not decided.  Where a search with a bound or a time limit
stands behind an answer, the answer has three values, and "no" is said only
when it is proved.  Weights: found (they pass the exact check); none exist
(the linear programme without a bound on the weights has no solution, by the
solver GLOP in floating point); not decided (`fit_weights`).  The smallest
weights: proved smallest, or "not the smallest" when the time ran out
(`smaller_weights`).  A schedule: SAT, UNSAT, or UNKNOWN at the time limit.
A list or a count that could only be given as a stand-in (an order of the
jobs when the machines share none) is not given.

What is refused.  The numbers of this tool are quoted as evidence, so a file
that is not exactly of the form above is not read "as well as it goes".  The
reading lists what is wrong (`Reading.faults`), and `read`, `solve`, `units`,
`rules` and `order` then end with that list and exit code 1; `detect` gives
its verdict for the readable diagrams alone and counts them in its own
column.  `read`, `solve` and `rules` also refuse a file whose diagrams get no
weights or fail the exact check; `order` and `units` state no duration and do
not look for weights (`units` walks every diagram under the schedule
instead).  Faults are: an empty clause or a variable fixed both ways; a diagram
with no root or several, with a root that is no unit clause, with an end that
no unit clause fixes, or that reads its variables in no one order; a variable
read by two diagrams, or a node of one diagram read as a variable by another;
two job groups that share a variable; a job with two variables on one
machine; and any clause that is neither part of the jobs and diagrams nor a
pruning rule (a unit clause on a job variable, say).  What says nothing new
changes no answer: a clause or a literal written twice, a clause that is
always true, a `p` line with wrong counts, clauses that end elsewhere than
the lines do.

What a reading that is not refused gives: every model of the file is a
schedule of the bare problem, so a bare problem without a schedule means a
file without a model.  The other way round does not follow (a pruning rule
may refuse a schedule): a SATISFIABLE answer built from a schedule is to be
checked against the formula with tools/verify_sat.py.

Not the solver's code and never used by it.
"""
from __future__ import annotations

import argparse
import collections
import contextlib
import io
import json
import lzma
import os
import random
import sys
import time

INF = float("inf")


# ---------------------------------------------------------------------------
# reading the file
# ---------------------------------------------------------------------------

def read_cnf(path, max_clauses=None, notes=None):
    """The clauses of a DIMACS file, as the file has them (nothing is tidied
    here).  A clause ends at its 0, wherever the lines break: it may run over
    several lines, and a line may hold several clauses.  A 0 with no literal
    before it is the empty clause (the formula has no model), and it is kept.
    Lines that start with `c` are comments; a line that starts with `%` ends
    the file (the old SATLIB files).  A last clause without its 0, a word that
    is no number and a second `p` line are errors: the command stops with a
    message.

    Returns (variables, clauses), or (variables, None) past `max_clauses`.
    The number of variables is the `p` line's or the largest variable used,
    whichever is larger.  The `p` line's clause count is not used; when the
    `p` line and the clauses disagree, a sentence goes into `notes`."""
    op = lzma.open if path.endswith(".xz") else open
    clauses = []
    n_vars = 0
    said = None        # the clause count of the p line
    cur = []           # the literals of a clause whose 0 has not come yet
    try:
        with op(path, "rt") as f:
            for n, line in enumerate(f, 1):
                toks = line.split()
                if not toks or toks[0][0] == "c":
                    continue
                if toks[0][0] == "%":
                    break
                if not line.isascii() or "_" in line or "+" in line:
                    # Python would take "1_0" for 10 and "+5" for 5; DIMACS has neither
                    raise SystemExit(f"{path}: line {n}: not a line of literals: {line.strip()[:60]!r}")
                if toks[0] == "p":
                    if said is not None or clauses or cur:
                        raise SystemExit(f"{path}: line {n}: a p line after the first clause or a second p line")
                    if len(toks) != 4 or toks[1] != "cnf" or not (toks[2].isdigit() and toks[3].isdigit()):
                        raise SystemExit(f"{path}: line {n}: not a 'p cnf VARIABLES CLAUSES' line: {line.strip()[:60]!r}")
                    n_vars, said = int(toks[2]), int(toks[3])
                    continue
                try:
                    xs = [int(t) for t in toks]
                except ValueError:
                    raise SystemExit(f"{path}: line {n}: not a line of literals: {line.strip()[:60]!r}") from None
                if not cur and xs[-1] == 0 and xs.count(0) == 1:
                    clauses.append(tuple(xs[:-1]))      # the usual line: one whole clause
                else:
                    for x in xs:
                        if x:
                            cur.append(x)
                        else:
                            clauses.append(tuple(cur))
                            cur = []
                if max_clauses and len(clauses) > max_clauses:
                    return n_vars, None
    except (OSError, EOFError, lzma.LZMAError, UnicodeDecodeError) as e:
        raise SystemExit(f"{path}: cannot be read: {e}") from None
    if cur:
        raise SystemExit(f"{path}: the last clause has no 0 at its end (the file is cut off?)")
    top = max((max(map(abs, c)) for c in clauses if c), default=0)
    if notes is not None:
        if said is None:
            notes.append("the file has no p line")
        else:
            if said != len(clauses):
                notes.append(f"the p line says {said} clauses, the file has {len(clauses)}")
            if top > n_vars:
                notes.append(f"the p line says {n_vars} variables, the largest variable used is {top}")
    return max(n_vars, top), clauses


def write_cnf(f, n_vars, clauses):
    f.write(f"p cnf {n_vars} {len(clauses)}\n")
    for c in clauses:
        f.write(" ".join(map(str, c)) + " 0\n")


def tidy(clauses):
    """The clauses without what says nothing new.  A literal written twice in
    a clause counts once; a clause that holds a literal and its negation is
    always true; a clause with the same literals as an earlier one is that
    clause again.  Returns three things: a list with, for every clause, its
    distinct literals (in the order written) or None when the clause is left
    out; a dict from a repeated clause's index to the index of its first copy;
    the set of indices of the always-true clauses."""
    norm = [None] * len(clauses)
    first = {}
    same_as = {}
    always = set()
    for i, c in enumerate(clauses):
        if len(c) > 1:
            s = set(c)
            if len(s) != len(c):
                c = tuple(dict.fromkeys(c))
            if not s.isdisjoint([-x for x in c]):
                always.add(i)
                continue
        k = tuple(sorted(c))
        if k == c:
            k = c       # no second copy in memory
        j = first.setdefault(k, i)
        if j != i:
            same_as[i] = j
        else:
            norm[i] = c
    return norm, same_as, always
    f.write(f"p cnf {n_vars} {len(clauses)}\n")
    for c in clauses:
        f.write(" ".join(map(str, c)) + " 0\n")


class Reading:
    """Everything the shape of the clauses says, before any number is found."""

    def __init__(self, n_vars, clauses):
        self.n_vars = n_vars
        self.clauses = clauses                # as the file has them
        # What is read is `norm`: every clause's distinct literals, None for a
        # clause that is always true or that an earlier clause said already.
        # So a clause or a literal written twice cannot make a second job or
        # hide a node.
        self.norm, self.same_as, self.always = tidy(clauses)
        self.role = [None] * len(clauses)     # one word a clause (a repeated clause has its first copy's)
        self.units = set()
        self.nodes = {}        # v -> (decision var, lo child, hi child); a child 0 is the false end
        self.node_cids = {}
        self.true_ends = set()
        self.false_ends = set()
        self.open_ends = set()
        self.diagrams = []     # dicts: root, nodes, order (decision vars, first to last), asserted
        self.jobs = []         # lists of job variables (one a machine)
        self.job_of = {}       # job variable -> index in jobs
        self.diagram_of = {}   # decision variable -> index in diagrams (the first that reads it)
        self.read_twice = set()   # decision variables that more than one diagram reads
        self.overlaps = 0      # at-least-one clauses that share a variable with another job group
        self.faults = []       # why this is not a file of the known form, a sentence each (see _find_faults)
        self.notes = []
        self._find_nodes()
        self._find_diagrams()
        self._find_jobs()
        self._find_rules()
        for i in self.always:
            self.role[i] = "always-true"
        for i, j in self.same_as.items():
            self.role[i] = self.role[j]
        if self.always or self.same_as:
            self.notes.append(f"{len(self.same_as)} clauses say what an earlier clause said and {len(self.always)} are always true: "
                              "they are left out and change nothing")
        self._find_faults()

    # -- nodes ---------------------------------------------------------------
    def _find_nodes(self):
        cl = self.norm
        p2n1 = collections.defaultdict(list)   # v -> [(cid, p, q)]
        p1n2 = collections.defaultdict(list)   # var -> [(cid, other negative var, positive)]
        binneg = {}                            # (u, v) both negative -> cid
        binmix = {}                            # (negative var, positive var) -> cid
        for i, c in enumerate(cl):
            if not c:
                continue        # left out by tidy, or the empty clause
            n = len(c)
            if n == 1:
                self.units.add(c[0])
            elif n == 2:
                a, b = c
                if a < 0 and b < 0:
                    binneg[(-a, -b)] = i
                    binneg[(-b, -a)] = i
                elif a < 0 < b:
                    binmix[(-a, b)] = i
                elif b < 0 < a:
                    binmix[(-b, a)] = i
            elif n == 3:
                pos = [x for x in c if x > 0]
                if len(pos) == 2:
                    v = -[x for x in c if x < 0][0]
                    p2n1[v].append((i, pos[0], pos[1]))
                elif len(pos) == 1:
                    neg = [-x for x in c if x < 0]
                    p1n2[neg[0]].append((i, neg[1], pos[0]))
                    p1n2[neg[1]].append((i, neg[0], pos[0]))
        ambiguous = 0
        for v, lst in p2n1.items():
            if len(lst) != 1:
                ambiguous += 1
                continue
            i, p, q = lst[0]
            cands = [(j, a, t) for (j, a, t) in p1n2.get(v, ()) if a in (p, q) and t not in (p, q, v)]
            if len(cands) == 1:
                j, a, hi = cands[0]
                lo = q if a == p else p
                self.nodes[v] = (a, lo, hi)
                self.node_cids[v] = (i, j)
            elif not cands:
                # the true side is the false end, written as a binary clause
                side = [a for a in (p, q) if (v, a) in binneg]
                if len(side) == 1:
                    a = side[0]
                    self.nodes[v] = (a, q if a == p else p, 0)
                    self.node_cids[v] = (i, binneg[(v, a)])
            else:
                ambiguous += 1
        # the false side is the false end: (-v, -a, hi) and the binary (-v, a)
        for v, lst in p1n2.items():
            if v in self.nodes or v in p2n1:
                continue
            cands = [(j, a, t) for (j, a, t) in lst if (v, a) in binmix]
            if len(cands) == 1:
                j, a, hi = cands[0]
                self.nodes[v] = (a, 0, hi)
                self.node_cids[v] = (j, binmix[(v, a)])
        if ambiguous:
            self.notes.append(f"{ambiguous} node candidates with more than one reading were left out")
        for v, cids in self.node_cids.items():
            for i in cids:
                self.role[i] = "diagram-edge"

    # -- diagrams --------------------------------------------------------------
    def _find_diagrams(self):
        nodes = self.nodes
        if not nodes:
            return
        parent = {v: v for v in nodes}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        child_of = set()
        for v, (a, lo, hi) in nodes.items():
            for ch in (lo, hi):
                if ch == 0:
                    continue
                if ch in nodes:
                    child_of.add(ch)
                    ra, rb = find(v), find(ch)
                    if ra != rb:
                        parent[ra] = rb
                elif ch in self.units:
                    self.true_ends.add(ch)
                elif -ch in self.units:
                    self.false_ends.add(ch)
                else:
                    self.open_ends.add(ch)
        comps = collections.defaultdict(list)
        for v in nodes:
            comps[find(v)].append(v)
        for members in comps.values():
            roots = [v for v in members if v not in child_of]
            d = {"nodes": members, "roots": roots, "root": roots[0] if len(roots) == 1 else None,
                 "asserted": len(roots) == 1 and roots[0] in self.units, "order": None, "open": False}
            for v in members:
                for ch in nodes[v][1:]:
                    if ch in self.open_ends:
                        d["open"] = True
            d["order"] = self._order(members)
            self.diagrams.append(d)
        self.diagrams.sort(key=lambda d: min(d["nodes"]))
        for k, d in enumerate(self.diagrams):
            for v in d["nodes"]:
                if self.diagram_of.setdefault(nodes[v][0], k) != k:
                    self.read_twice.add(nodes[v][0])
        for i, c in enumerate(self.norm):
            if c is not None and len(c) == 1 and self.role[i] is None:
                x = c[0]
                if x in self.true_ends:
                    self.role[i] = "diagram-true-end"
                elif -x in self.false_ends:
                    self.role[i] = "diagram-false-end"
                elif x in nodes and any(d["root"] == x for d in self.diagrams):
                    self.role[i] = "diagram-root"

    def _order(self, members):
        """The decision variables in an order every edge respects, or None."""
        nodes = self.nodes
        succ = collections.defaultdict(set)
        indeg = collections.Counter()
        vars_ = set()
        for v in members:
            a = nodes[v][0]
            vars_.add(a)
            for ch in nodes[v][1:]:
                if ch in nodes:
                    b = nodes[ch][0]
                    if b == a:
                        return None
                    if b not in succ[a]:
                        succ[a].add(b)
                        indeg[b] += 1
        import heapq
        heap = [a for a in vars_ if indeg[a] == 0]
        heapq.heapify(heap)
        order = []
        while heap:
            a = heapq.heappop(heap)
            order.append(a)
            for b in succ[a]:
                indeg[b] -= 1
                if indeg[b] == 0:
                    heapq.heappush(heap, b)
        return order if len(order) == len(vars_) else None

    # -- jobs: exactly-one groups over decision variables ----------------------
    def _find_jobs(self):
        dec = set(self.diagram_of)
        binneg = set()
        for c in self.norm:
            if c is not None and len(c) == 2 and c[0] < 0 and c[1] < 0:
                binneg.add((-c[0], -c[1]) if -c[0] < -c[1] else (-c[1], -c[0]))
        self._binneg = binneg
        for i, c in enumerate(self.norm):
            if c is None or len(c) < 2 or self.role[i] is not None or any(x < 0 for x in c):
                continue
            if not all(x in dec for x in c):
                continue
            vs = sorted(c)
            if all((vs[a], vs[b]) in binneg for a in range(len(vs)) for b in range(a + 1, len(vs))):
                if any(x in self.job_of for x in vs):
                    # A second group over a variable that has its job already
                    # (the same clause again never comes here: tidy left it
                    # out).  Two groups that share a variable are not two
                    # jobs: counted as such, the variable's duration would be
                    # added twice on its machine.  The reading is refused.
                    self.overlaps += 1
                    self.role[i] = "other:job-group-overlap"
                    continue
                k = len(self.jobs)
                self.jobs.append(vs)
                for x in vs:
                    self.job_of[x] = k
                self.role[i] = "job-at-least-one"
        for i, c in enumerate(self.norm):
            if c is not None and len(c) == 2 and self.role[i] is None and c[0] < 0 and c[1] < 0:
                a, b = -c[0], -c[1]
                if a in self.job_of and self.job_of.get(b) == self.job_of[a]:
                    self.role[i] = "job-at-most-one"
        # a decision variable in no group: a job of its own that may stay off
        # (not in the pcmax files; kept so the detector still reads the sums)
        self.loose = sorted(x for x in dec if x not in self.job_of)

    # -- the rest: units and pruning rules -------------------------------------
    def _find_rules(self):
        nodes = self.nodes
        ends = self.true_ends | self.false_ends | self.open_ends
        dec = set(self.diagram_of)

        def kind(v):
            if v in nodes or v in ends:
                return "n"
            if v in dec:
                return "a"
            return "o"

        # The clauses left here are the ones the bare problem does not use.
        # Which of them are harmless, and why:
        #  - the three pruning forms (rule-...): negative literals only, over
        #    job variables and nodes.  A clause can only take models away, so
        #    "the bare problem has no schedule" still means "the file has no
        #    model".  The other way round they are not harmless (a schedule
        #    may break one), which is why a schedule found is to be checked
        #    against the file (tools/verify_sat.py);
        #  - job-fixed: a positive unit clause on a variable that is no node,
        #    no end and no job variable.  Any other clause with that variable
        #    gets the role "other", so in a reading that is not refused the
        #    variable is in no other clause and constrains nothing;
        #  - a clause that is always true, or written a second time (tidy):
        #    it says nothing new;
        #  - everything else is "other": the reader cannot say what it means
        #    (a unit clause on a job variable takes a machine from a job or
        #    forces one, a positive clause can force a job on), so a reading
        #    with such a clause is refused (_find_faults).
        self.fixed_jobs = []
        for i, c in enumerate(self.norm):
            if c is None or self.role[i] is not None:
                continue
            if not c:
                self.role[i] = "empty"              # the empty clause: the file has no model
                continue
            ks = sorted(("-" if x < 0 else "+") + kind(abs(x)) for x in c)
            if len(c) == 1 and ks == ["+o"]:
                self.role[i] = "job-fixed"          # a job with one machine left
                self.fixed_jobs.append(c[0])
            elif ks == ["-a", "-a"]:
                self.role[i] = "rule-two-jobs"
            elif ks == ["-a", "-n"]:
                self.role[i] = "rule-node-job"
            elif ks == ["-a", "-n", "-n"]:
                self.role[i] = "rule-two-nodes-job"
            else:
                self.role[i] = "other:" + ",".join(ks)

    # -- what is not of the known form -----------------------------------------
    def _find_faults(self):
        """Fills `faults`: everything that makes this reading unfit to be
        stated as jobs, machines and sums, a sentence each.  Empty for a file
        of the known form.  Every command that states jobs or sums refuses a
        reading with a fault (`refusal`)."""
        f = self.faults
        if any(c is not None and not c for c in self.norm):
            f.append("the file holds an empty clause: it has no model, whatever the sums say")
        both = sorted(x for x in self.units if x > 0 and -x in self.units)
        if both:
            f.append(f"{len(both)} variables are fixed both ways by unit clauses (the first is {both[0]}): the file has no model")
        if not self.diagrams:
            f.append("no diagram was found")
        for test, text in ((lambda d: d["root"] is None, "do not have exactly one root"),
                           (lambda d: d["order"] is None, "read a variable twice on a path or their variables in no common order"),
                           (lambda d: d["open"], "have an end that no unit clause fixes"),
                           (lambda d: d["root"] is not None and not d["asserted"],
                            "have a root that is not a unit clause of the file, so their rule need not hold")):
            ks = [k for k, d in enumerate(self.diagrams) if test(d)]
            if ks:
                f.append(f"{len(ks)} of {len(self.diagrams)} diagrams {text} (the first is diagram {ks[0]})")
        if self.read_twice:
            # the bare problem puts a job variable on one machine; a second
            # diagram that reads it would lose that term of its sum
            f.append(f"{len(self.read_twice)} variables are read by more than one diagram (the first is {min(self.read_twice)})")
        ends = self.true_ends | self.false_ends | self.open_ends
        mixed = [v for v in self.diagram_of if v in self.nodes or v in ends]
        if mixed:
            f.append(f"{len(mixed)} variables are a node or an end of one diagram and are read as a job variable by a diagram "
                     f"(the first is {min(mixed)})")
        if self.overlaps:
            f.append(f"{self.overlaps} at-least-one clauses share a variable with another job group: these are not separate jobs")
        twice = [k for k, vs in enumerate(self.jobs) if len({self.diagram_of[a] for a in vs}) != len(vs)]
        if twice:
            f.append(f"{len(twice)} jobs have two variables that one diagram reads (the first is job {twice[0]})")
        other = collections.Counter(r for r in self.role if r is not None and r.startswith("other:") and r != "other:job-group-overlap")
        if other:
            kinds = ", ".join(f"{r[6:]} ({n})" for r, n in other.most_common(3))
            f.append(f"{sum(other.values())} clauses are not read, so what they rule out is not known (kinds, + and - a literal's sign, "
                     f"a a job variable, n a node or an end, o another variable: {kinds})")

    def roles(self):
        return collections.Counter(self.role)


# ---------------------------------------------------------------------------
# a diagram against a weighted sum: the exact check
# ---------------------------------------------------------------------------

def diagram_bounds(rd, d, weight):
    """(heaviest allowed set, lightest refused set) of one diagram under the
    weights `weight` (decision variable -> whole number), with the two sets.
    The diagram is the sum "weights of the true variables <= c" exactly when
    heaviest <= c < lightest.  None when the diagram cannot be read."""
    order = d["order"]
    if order is None or d["root"] is None or d["open"]:
        return None
    if any(a not in weight for a in order):
        return None            # a diagram that was given no weights (find_weights left it out)
    nodes = rd.nodes
    level = {a: k for k, a in enumerate(order)}
    w = [weight[a] for a in order]
    L = len(order)
    suffix = [0] * (L + 1)
    for k in range(L - 1, -1, -1):
        suffix[k] = suffix[k + 1] + w[k]
    # heaviest[v]: the largest weight of a set allowed from v on (variables
    # skipped on the way count as taken, and all that follow the true end);
    # lightest[v]: the smallest weight of a set refused from v on.
    heaviest, lightest = {}, {}
    pick_h, pick_l = {}, {}
    todo = sorted(d["nodes"], key=lambda v: -level[nodes[v][0]])
    for v in todo:
        a, lo, hi = nodes[v]
        k = level[a]
        best_h, best_l = -INF, INF
        ch_h = ch_l = None
        for side, ch in ((0, lo), (1, hi)):
            add = w[k] if side else 0
            if ch == 0 or ch in rd.false_ends:
                h, l = -INF, 0
            elif ch in rd.true_ends:
                h, l = suffix[k + 1], INF
            elif ch in nodes:
                k2 = level[nodes[ch][0]]
                h = heaviest[ch] + (suffix[k + 1] - suffix[k2]) if heaviest[ch] > -INF else -INF
                l = lightest[ch]
            else:
                return None        # an end no unit clause fixes
            if h + add > best_h:
                best_h, ch_h = h + add, side
            if l + add < best_l:
                best_l, ch_l = l + add, side
        heaviest[v], lightest[v] = best_h, best_l
        pick_h[v], pick_l[v] = ch_h, ch_l
    root = d["root"]

    def path(pick, take_skipped):
        """The set along the picked path, as decision variables."""
        out = []
        v = root
        while True:
            a, lo, hi = nodes[v]
            k = level[a]
            side = pick[v]
            if side:
                out.append(a)
            ch = hi if side else lo
            if ch in nodes:
                k2 = level[nodes[ch][0]]
                if take_skipped:
                    out.extend(order[k + 1:k2])
                v = ch
                continue
            if take_skipped and ch in rd.true_ends:
                out.extend(order[k + 1:])
            return out

    return heaviest[root], lightest[root], path(pick_h, True), path(pick_l, False)


def check_weights(rd, weight, room):
    """Exact check of a whole reading.  Returns a list of failures (empty = every
    diagram is its weighted sum)."""
    bad = []
    for k, d in enumerate(rd.diagrams):
        b = diagram_bounds(rd, d, weight)
        if b is None or room.get(k) is None:
            bad.append((k, "unreadable"))
            continue
        h, l = b[0], b[1]
        if not (h <= room[k] < l):
            bad.append((k, f"heaviest allowed {h}, room {room[k]}, lightest refused {l}"))
    return bad


def evaluate(rd, d, true_vars):
    """Walk one diagram under an assignment of its decision variables: True at
    the true end, False at the false end.  A diagram without one root, or a
    walk that ends at an end no unit clause fixes, has no answer: an error,
    never a guess."""
    v = d["root"]
    nodes = rd.nodes
    if v is None:
        raise ValueError("a diagram without one root cannot be walked")
    while True:
        a, lo, hi = nodes[v]
        ch = hi if a in true_vars else lo
        if ch in nodes:
            v = ch
        elif ch == 0 or ch in rd.false_ends:
            return False
        elif ch in rd.true_ends:
            return True
        else:
            raise ValueError(f"the walk ends at {ch}, which no unit clause fixes")


# ---------------------------------------------------------------------------
# finding weights: a linear program, then whole numbers, then the exact check
# ---------------------------------------------------------------------------

def fit_weights(rd, shared=True, top=1_000_000, quiet=True, only=None, no_bound=True):
    """Looks for weights (per job when `shared`, else per decision variable)
    and a room per diagram, as whole numbers that pass check_weights.
    Returns (found, verdict, why).  The verdict is one of three, and each says
    what stands behind it:

      "weighted-sums"     `found` holds weights that pass the exact check
                          (whole numbers, no solver).  Nothing else is trusted.
      "no-weighted-sums"  proved that no weights exist: the linear programme
                          with no upper bound on the weights and a gap of 1 at
                          every node has no solution.  Any whole weights that
                          pass the exact check are a solution of that
                          programme, so none exist.  (The programme is solved
                          by GLOP in floating point: the verdict is that
                          solver's "infeasible", not a certificate checked in
                          whole numbers.)
      "not-decided"       everything else; `why` says what happened.  A search
                          that has a bound, or that rounds, and finds nothing
                          has ruled nothing out.

    Two steps.  First the programme with weights of at most `top`, asking for
    the widest gap; its answer is rounded, checked exactly, and halved while
    the check still passes.  When that gives nothing, the programme without a
    bound (skipped with no_bound=False): no solution is the proof above; a
    solution is scaled up, by doubling, until its rounding passes the exact
    check.

    Only the diagrams that can be walked get weights: one root, one order of
    the variables, every end fixed by a unit clause (and, with `only`, in that
    list of diagram numbers).  The numbers of these diagrams are in the
    result's "diagrams".  A diagram that is left out has the room None, and a
    variable that only such diagrams read has no weight; a reading with a
    diagram left out is never stated as a bare problem (`refusal`).

    The programme has, for every node, the two numbers of diagram_bounds as
    variables.  The verdict of the last call is kept in `rd.fit`."""
    from ortools.linear_solver import pywraplp
    fit = [di for di, d in enumerate(rd.diagrams)
           if d["order"] is not None and d["root"] is not None and not d["open"] and (only is None or di in only)]

    def done(found, verdict, why):
        rd.fit = {"verdict": verdict, "why": why, "shared": shared, "only": only}
        return found, verdict, why

    if not fit:
        return done(None, "not-decided", "no diagram can be walked")
    fitset = set(fit)
    diags = [rd.diagrams[di] for di in fit]
    fitted_vars = {a for d in diags for a in d["order"]}
    key = (lambda a: ("j", rd.job_of[a]) if shared and a in rd.job_of else ("v", a))

    def programme(bounded):
        """Builds and solves the linear programme.  Bounded: weights from 1 to
        `top`, the gap a variable, the widest gap asked for.  Not bounded:
        weights from 1 up, the gap fixed at 1, the smallest total weight asked
        for (so that the programme has a best solution).  Returns (status, the
        weights by key or None, the gap, the solver)."""
        s = pywraplp.Solver.CreateSolver("GLOP")
        wv = {}
        most = top if bounded else s.infinity()

        def W(a):
            k = key(a)
            if k not in wv:
                wv[k] = s.NumVar(1.0, most, f"w{k[0]}{k[1]}")
            return wv[k]

        gap = s.NumVar(0.0, top, "gap") if bounded else 1.0
        for di, d in enumerate(rd.diagrams):
            if di not in fitset:
                continue
            order = d["order"]
            level = {a: k for k, a in enumerate(order)}
            L = len(order)
            suf = [s.NumVar(0.0, s.infinity(), f"s{di}_{k}") for k in range(L + 1)]
            s.Add(suf[L] == 0)
            for k in range(L):
                s.Add(suf[k] == suf[k + 1] + W(order[k]))
            H, Lo = {}, {}
            for v in d["nodes"]:
                H[v] = s.NumVar(-s.infinity(), s.infinity(), f"h{v}")
                Lo[v] = s.NumVar(-s.infinity(), s.infinity(), f"l{v}")
                s.Add(H[v] + gap <= Lo[v])
            for v in d["nodes"]:
                a, lo, hi = rd.nodes[v]
                k = level[a]
                for side, ch in ((0, lo), (1, hi)):
                    add = W(a) if side else 0
                    if ch == 0 or ch in rd.false_ends:
                        s.Add(Lo[v] <= add)
                    elif ch in rd.true_ends:
                        s.Add(H[v] >= suf[k + 1] + add)
                    else:
                        k2 = level[rd.nodes[ch][0]]
                        s.Add(H[v] >= H[ch] + suf[k + 1] - suf[k2] + add)
                        s.Add(Lo[v] <= Lo[ch] + add)
            c = s.NumVar(-s.infinity(), s.infinity(), f"c{di}")
            s.Add(H[d["root"]] <= c)
            s.Add(c + gap <= Lo[d["root"]])
        if bounded:
            s.Maximize(gap)
        else:
            s.Minimize(s.Sum(list(wv.values())))
        st = s.Solve()
        if st not in (pywraplp.Solver.OPTIMAL, pywraplp.Solver.FEASIBLE):
            return st, None, None, s
        return st, {k: v.solution_value() for k, v in wv.items()}, (gap.solution_value() if bounded else 1.0), s

    def whole(real, scale):
        wk = {k: max(1, round(x * scale)) for k, x in real.items()}
        # weights for the variables of the diagrams that were fitted, and for no others
        # (a variable that only a left-out diagram reads has no entry in wk)
        weight = {a: wk[key(a)] for a in rd.diagram_of if a in fitted_vars}
        room = {}
        for di, d in enumerate(rd.diagrams):
            b = diagram_bounds(rd, d, weight) if di in fitset else None
            if b is None:
                room[di] = None
                continue
            h, l = b[0], b[1]
            if not h < l:
                return None
            # the largest room that still refuses the lightest refused set; a
            # diagram that refuses no set at all gets the weight of all it reads
            room[di] = l - 1 if l < INF else h
        return weight, room, wk

    # step 1: weights of at most `top`
    st, real, g, s = programme(True)
    if real is not None:
        if not quiet:
            print(f"c linear program: gap {g:.3f}, {s.NumVariables()} variables, {s.NumConstraints()} rows", file=sys.stderr)
        best = whole(real, 1.0) if g > 0 else None
        if best is not None:
            # the smallest scale that passes the exact check, by halving from 1
            scale = 1.0
            for _ in range(60):
                nxt = whole(real, scale / 2)
                if nxt is None:
                    break
                best, scale = nxt, scale / 2
            weight, room, wk = best
            return done({"weight": weight, "room": room, "by_key": wk, "scale": scale, "gap": g, "diagrams": fit}, "weighted-sums", "")
    if not no_bound:
        return done(None, "not-decided", f"the search with weights of at most {top} found none, which rules nothing out")
    # step 2: no bound on the weights
    st, real, g, s = programme(False)
    if st == pywraplp.Solver.INFEASIBLE:
        return done(None, "no-weighted-sums", "the linear programme without a bound on the weights has no solution")
    if real is None:
        return done(None, "not-decided", f"the linear programme without a bound on the weights was not solved (status {st})")
    if not quiet:
        print(f"c linear program without a bound: largest weight {max(real.values()):.1f}, {s.NumVariables()} variables, "
              f"{s.NumConstraints()} rows", file=sys.stderr)
    scale = 1.0
    for _ in range(41):
        best = whole(real, scale)
        if best is not None:
            weight, room, wk = best
            return done({"weight": weight, "room": room, "by_key": wk, "scale": scale, "gap": 1.0, "diagrams": fit,
                         "no_bound": True}, "weighted-sums", "")
        scale *= 2
    return done(None, "not-decided", "the linear programme without a bound has a solution, but no whole numbers made from it "
                                     "pass the exact check")


def find_weights(rd, shared=True, top=1_000_000, quiet=True, only=None):
    """The weights of fit_weights, or None when none were found.  None alone
    does not say that none exist: the verdict is fit_weights' (kept in
    `rd.fit`)."""
    return fit_weights(rd, shared=shared, top=top, quiet=quiet, only=only)[0]


def no_weights_text(rd):
    """One sentence for "no weights", by the verdict of the last search."""
    fit = getattr(rd, "fit", None)
    if fit is None:
        return "no weights were given, and none are ruled out: not decided (no search was run on this reading)"
    form = "shared job weights" if fit["shared"] else "one weight a variable"
    if fit["verdict"] == "no-weighted-sums":
        return f"no weights exist: the diagrams are not weighted sums over {form} (proved: {fit['why']})"
    return f"no weights were found, and none are ruled out: not decided ({fit['why']})"


def smaller_weights(rd, found, seconds=60.0, quiet=True):
    """The smallest whole weights (in total) that pass the exact check, by a
    small integer program over the job weights alone that is given, round by
    round, the pairs (an allowed set, a refused set) the current weights get
    wrong.  Returns a new `found` with "smallest": True, or the old `found`
    (which has no such entry) when it runs out of time: the caller has to say
    which it got.

    "Smallest" is proved, not searched within a bound: the integer program
    only holds conditions every valid weighting meets, so its best solution,
    once it passes the exact check, is the smallest total there is; and no
    weight is cut off, because a weight of the smallest weighting is at most
    that weighting's total, which is at most the total of `found` (the upper
    bound given to every weight)."""
    from ortools.sat.python import cp_model
    key = (lambda a: ("j", rd.job_of[a]) if a in rd.job_of else ("v", a))
    # the same variables and diagrams as `found` has (see find_weights)
    fitset = set(found.get("diagrams", range(len(rd.diagrams))))
    keys = sorted(set(key(a) for a in found["weight"]))
    top = sum(found["by_key"].values())
    cuts = []       # (allowed set as Counter of keys, refused set as Counter, diagram)
    t0 = time.time()
    wk = {k: 1 for k in keys}
    rounds = 0
    while time.time() - t0 < seconds:
        rounds += 1
        weight = {a: wk[key(a)] for a in found["weight"]}
        new = 0
        room = {}
        for di, d in enumerate(rd.diagrams):
            b = diagram_bounds(rd, d, weight) if di in fitset else None
            if b is None:
                room[di] = None
                continue
            h, l, hs, ls = b
            room[di] = l - 1 if l < INF else h
            if not h < l:
                cuts.append((collections.Counter(key(a) for a in hs), collections.Counter(key(a) for a in ls)))
                new += 1
        if not new:
            if not quiet:
                print(f"c smaller weights: {rounds} rounds, {len(cuts)} pairs, total {sum(wk.values())}", file=sys.stderr)
            return {"weight": weight, "room": room, "by_key": dict(wk), "scale": None, "gap": None,
                    "smallest": True, "rounds": rounds, "pairs": len(cuts), "diagrams": sorted(fitset)}
        m = cp_model.CpModel()
        x = {k: m.NewIntVar(1, top, f"w{k[0]}{k[1]}") for k in keys}
        for hs, ls in cuts:
            diff = collections.Counter(hs)
            diff.subtract(ls)
            m.Add(sum(c * x[k] for k, c in diff.items() if c) <= -1)
        m.Minimize(sum(x.values()))
        sv = cp_model.CpSolver()
        sv.parameters.num_workers = 1
        sv.parameters.max_time_in_seconds = max(1.0, seconds - (time.time() - t0))
        st = sv.Solve(m)
        if st != cp_model.OPTIMAL:
            break
        wk = {k: sv.Value(x[k]) for k in keys}
    if not quiet:
        print(f"c smaller weights: gave up after {rounds} rounds, {len(cuts)} pairs", file=sys.stderr)
    return found


# ---------------------------------------------------------------------------
# the bare problem
# ---------------------------------------------------------------------------

def refusal(rd, found):
    """Why this reading is not stated as jobs, machines and sums, in a
    sentence; None when it may be.  It may be when the file is of the known
    form (no fault: every diagram has one root that is a unit clause, one
    order and fixed ends; no variable is read by two diagrams or is in two job
    groups; no clause is left unread but the pruning rules) and every diagram
    passes the exact check under the weights found.

    What that gives: every model of the file is a schedule of the bare
    problem, so a bare problem without a schedule means a file without a
    model.  A schedule of the bare problem need not be a model of the file
    (the pruning rules may refuse it): it is to be checked against the file."""
    if rd.faults:
        return "; ".join(rd.faults)
    if not found:
        return no_weights_text(rd)       # "none exist" only when that is proved; else "not decided"
    bad = check_weights(rd, found["weight"], found["room"])
    if bad:
        return f"the exact check fails on {len(bad)} of {len(rd.diagrams)} diagrams: {bad[:3]}"
    for k, vs in enumerate(rd.jobs):
        ws = {found["weight"][a] for a in vs}
        if len(ws) != 1:
            return f"job {k}: its variables have different weights {sorted(ws)}"
    return None


def bare_problem(rd, found):
    """Jobs with a duration and the machines they may use; machines with a
    room.  A job variable is (job, machine).  Stops with a message when the
    reading may not be stated that way (`refusal`)."""
    why = refusal(rd, found)
    if why:
        raise SystemExit("no bare problem: " + why)
    jobs = []
    for k, vs in enumerate(rd.jobs):
        ws = {found["weight"][a] for a in vs}
        if len(ws) != 1:
            raise SystemExit(f"job {k}: its variables have different weights {sorted(ws)}")
        jobs.append({"duration": ws.pop(), "machines": [rd.diagram_of[a] for a in vs], "vars": list(vs)})
    for a in getattr(rd, "loose", ()):
        jobs.append({"duration": found["weight"][a], "machines": [rd.diagram_of[a]], "vars": [a], "optional": True})
    return {"machines": len(rd.diagrams), "rooms": [found["room"][k] for k in range(len(rd.diagrams))],
            "jobs": jobs, "fixed_jobs": len(rd.fixed_jobs)}


def refuses_all(bp):
    """True when a machine's room is below zero.  Its diagram then refuses
    every set of jobs, the empty one too, so there is no schedule.  The
    searches below look at a machine only when a job is put on it; without
    this test they would leave such a machine empty and call that a fit."""
    return any(r < 0 for r in bp["rooms"])


def solve_cpsat(bp, seconds, workers=1, log=False, seed=0):
    from ortools.sat.python import cp_model
    if refuses_all(bp):
        return "UNSAT", 0.0, None, {"conflicts": 0, "branches": 0, "note": "a machine refuses every set"}
    m = cp_model.CpModel()
    x = {}
    per = collections.defaultdict(list)
    for j, job in enumerate(bp["jobs"]):
        lits = []
        for p in job["machines"]:
            x[j, p] = m.NewBoolVar(f"x{j}_{p}")
            lits.append(x[j, p])
            per[p].append((job["duration"], x[j, p]))
        if job.get("optional"):
            m.AddAtMostOne(lits)
        else:
            m.AddExactlyOne(lits)
    for p, room in enumerate(bp["rooms"]):
        if per[p]:
            m.Add(sum(w * v for w, v in per[p]) <= room)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = workers
    sv.parameters.max_time_in_seconds = seconds
    sv.parameters.random_seed = seed
    sv.parameters.log_search_progress = log
    t0 = time.time()
    st = sv.Solve(m)
    dt = time.time() - t0
    name = {cp_model.OPTIMAL: "SAT", cp_model.FEASIBLE: "SAT", cp_model.INFEASIBLE: "UNSAT"}.get(st, "UNKNOWN")
    sched = None
    if name == "SAT":
        sched = [next((p for p in job["machines"] if sv.Value(x[j, p])), None) for j, job in enumerate(bp["jobs"])]
    return name, dt, sched, {"conflicts": sv.NumConflicts(), "branches": sv.NumBranches()}


def walked_nodes(rd, true_vars):
    """The nodes every diagram passes under an assignment of the job variables."""
    out = set()
    for d in rd.diagrams:
        v = d["root"]
        while v in rd.nodes:
            out.add(v)
            a, lo, hi = rd.nodes[v]
            v = hi if a in true_vars else lo
    return out


def fixed_order(rd):
    """The job variables in the diagrams' common order, for a search that decides them in that
    order.  The variable numbers say nothing about it (a renumbered file has another numbering and
    the same order), so the order is taken from the diagrams, and without a common order there is
    no such search."""
    order, shared = job_order(rd)
    if not shared:
        raise SystemExit("the diagrams read their jobs in no common order: no search in diagram order")
    return order


def solve_cpsat_full(rd, bp, seconds, workers=1, log=False, seed=0, sums=True, hint=None, fixed=False):
    """The formula as it is (every clause, pruning rules and diagrams
    included), and beside it, when `sums`, the weighted sums and the
    exactly-one rules stated as such.  A solution is a model of the file."""
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar(f"v{v}") for v in range(1, rd.n_vars + 1)]
    for c in rd.clauses:
        if not c:
            never = m.NewBoolVar("empty-clause")      # an empty clause: no model
            m.Add(never == 0)
            m.AddBoolOr([never])
            continue
        m.AddBoolOr([x[l] if l > 0 else x[-l].Not() for l in c])
    if sums:
        per = collections.defaultdict(list)
        for job in bp["jobs"]:
            if not job.get("optional"):
                m.AddExactlyOne([x[a] for a in job["vars"]])
            for p, a in zip(job["machines"], job["vars"]):
                per[p].append((job["duration"], x[a]))
        for p, room in enumerate(bp["rooms"]):
            # (a machine without a job gets no sum here: the clauses of its diagram are all in the model anyway)
            if per[p]:
                m.Add(sum(w * v for w, v in per[p]) <= room)
    if hint is not None:
        # a schedule of the bare problem as a starting point: its job variables and the nodes it walks
        true = set(l for l in schedule_units(bp, hint) if l > 0)
        on = walked_nodes(rd, true) | rd.true_ends
        for job in bp["jobs"]:
            for a in job["vars"]:
                m.AddHint(x[a], 1 if a in true else 0)
        for v in list(rd.nodes) + list(rd.false_ends) + list(rd.true_ends):
            m.AddHint(x[v], 1 if v in on else 0)
    if fixed:
        # jobs in the order the diagrams read them (longest first), each tried on its machines in order
        m.AddDecisionStrategy([x[a] for a in fixed_order(rd)], cp_model.CHOOSE_FIRST, cp_model.SELECT_MAX_VALUE)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = workers
    sv.parameters.max_time_in_seconds = seconds
    sv.parameters.random_seed = seed
    sv.parameters.log_search_progress = log
    if fixed:
        sv.parameters.search_branching = cp_model.FIXED_SEARCH
    t0 = time.time()
    st = sv.Solve(m)
    dt = time.time() - t0
    name = {cp_model.OPTIMAL: "SAT", cp_model.FEASIBLE: "SAT", cp_model.INFEASIBLE: "UNSAT"}.get(st, "UNKNOWN")
    model = None
    sched = None
    if name == "SAT":
        model = [v if sv.Value(x[v]) else -v for v in range(1, rd.n_vars + 1)]
        true = set(l for l in model if l > 0)
        sched = [next((p for p, a in zip(job["machines"], job["vars"]) if a in true), None) for job in bp["jobs"]]
    return name, dt, sched, {"conflicts": sv.NumConflicts(), "branches": sv.NumBranches()}, model


def write_model(path, model):
    with open(path, "w") as f:
        f.write("s SATISFIABLE\n")
        for k in range(0, len(model), 500):
            f.write("v " + " ".join(map(str, model[k:k + 500])) + "\n")
        f.write("v 0\n")


def solve_plain(bp, seconds, seed=0):
    """A plain search: jobs longest first, each tried on the machines it may
    use, fullest machine that still has the room first (machines with the same
    room left and the same allowed jobs are tried once).  Stops at the time
    limit.  It can refute: the search is complete."""
    if refuses_all(bp):
        return "UNSAT", 0.0, None, {"nodes": 0, "note": "a machine refuses every set"}
    jobs = sorted(range(len(bp["jobs"])), key=lambda j: (-bp["jobs"][j]["duration"], len(bp["jobs"][j]["machines"])))
    left = list(bp["rooms"])
    dur = [bp["jobs"][j]["duration"] for j in range(len(bp["jobs"]))]
    mach = [bp["jobs"][j]["machines"] for j in range(len(bp["jobs"]))]
    optional = [bool(bp["jobs"][j].get("optional")) for j in range(len(bp["jobs"]))]
    n = len(jobs)
    # which jobs may still come to a machine after position k (for the slack bound)
    rest = [0] * (n + 1)
    for k in range(n - 1, -1, -1):
        rest[k] = rest[k + 1] + (0 if optional[jobs[k]] else dur[jobs[k]])
    sched = [None] * n
    t_end = time.time() + seconds
    nodes = [0]
    sig = {}
    for j in range(n):
        for p in mach[j]:
            sig.setdefault(p, []).append(j)
    ids = {}
    sig = {p: ids.setdefault(tuple(v), len(ids)) for p, v in sig.items()}   # machines with the same allowed jobs share a number

    class Timeout(Exception):
        pass

    def rec(k):
        nodes[0] += 1
        if nodes[0] & 0xFFF == 0 and time.time() > t_end:
            raise Timeout
        if k == n:
            return True
        if rest[k] > sum(x for x in left if x > 0):
            return False
        j = jobs[k]
        d = dur[j]
        seen = set()
        cands = sorted((p for p in mach[j] if left[p] >= d), key=lambda p: left[p])
        for p in cands:
            s = (left[p], sig.get(p))
            if s in seen:
                continue
            seen.add(s)
            left[p] -= d
            sched[j] = p
            if rec(k + 1):
                return True
            left[p] += d
            sched[j] = None
        if optional[j]:
            return rec(k + 1)
        return False

    sys.setrecursionlimit(10000)
    t0 = time.time()
    try:
        ok = rec(0)
    except Timeout:
        return "UNKNOWN", time.time() - t0, None, {"nodes": nodes[0]}
    return ("SAT" if ok else "UNSAT"), time.time() - t0, (list(sched) if ok else None), {"nodes": nodes[0]}


def solve_fill(bp, seconds):
    """A second plain search, machine by machine: the machines' rooms add up
    to the jobs' durations plus a slack, so a machine may leave empty at most
    the slack that is left.  For the machine with the least room, every set of
    its remaining jobs that fills it that well is tried; a set of remaining
    jobs seen to fail is not tried again.  Complete, so it can refute.  Needs
    every job placed (no optional jobs)."""
    jobs = bp["jobs"]
    if refuses_all(bp):
        return "UNSAT", 0.0, None, {"states": 0, "note": "a machine refuses every set"}
    if any(j.get("optional") for j in jobs):
        return "UNKNOWN", 0.0, None, {"note": "optional jobs"}
    n = len(jobs)
    order = sorted(range(n), key=lambda j: -jobs[j]["duration"])     # bit k of a mask = order[k]
    dur = [jobs[j]["duration"] for j in order]
    machines = sorted(range(bp["machines"]), key=lambda p: bp["rooms"][p])
    rooms = [bp["rooms"][p] for p in machines]
    allowed = []
    for p in machines:
        mask = 0
        for k, j in enumerate(order):
            if p in jobs[j]["machines"]:
                mask |= 1 << k
        allowed.append(mask)
    slack0 = sum(rooms) - sum(dur)
    failed = set()
    choice = [0] * len(machines)
    t_end = time.time() + seconds
    count = [0]
    steps = [0]

    class Timeout(Exception):
        pass

    def fillings(cands, room, slack):
        """Subsets of the candidate bits with room - slack <= sum <= room, heaviest jobs first."""
        ks = [k for k in range(n) if cands >> k & 1]
        suffix = [0] * (len(ks) + 1)
        for i in range(len(ks) - 1, -1, -1):
            suffix[i] = suffix[i + 1] + dur[ks[i]]
        need = room - slack

        def rec(i, total, mask):
            steps[0] += 1
            if steps[0] & 0x3FF == 0 and time.time() > t_end:
                raise Timeout       # one machine's sets can be exponentially many: the limit holds here too
            if total + suffix[i] < need:
                return
            if i == len(ks):
                yield mask, total
                return
            d = dur[ks[i]]
            if total + d <= room:
                yield from rec(i + 1, total + d, mask | 1 << ks[i])
            yield from rec(i + 1, total, mask)

        yield from rec(0, 0, 0)

    def rec(m, remaining, slack):
        count[0] += 1
        if count[0] & 0x3FF == 0 and time.time() > t_end:
            raise Timeout
        if m == len(machines):
            return remaining == 0
        if (m, remaining) in failed:
            return False
        for mask, total in fillings(remaining & allowed[m], rooms[m], slack):
            choice[m] = mask
            if rec(m + 1, remaining & ~mask, slack - (rooms[m] - total)):
                return True
        failed.add((m, remaining))
        return False

    sys.setrecursionlimit(100000)
    t0 = time.time()
    if slack0 < 0:
        return "UNSAT", 0.0, None, {"states": 0, "note": "the durations exceed the rooms"}
    try:
        ok = rec(0, (1 << n) - 1, slack0)
    except Timeout:
        return "UNKNOWN", time.time() - t0, None, {"states": count[0]}
    sched = None
    if ok:
        sched = [None] * n
        for m, mask in enumerate(choice):
            for k in range(n):
                if mask >> k & 1:
                    sched[order[k]] = machines[m]
    return ("SAT" if ok else "UNSAT"), time.time() - t0, sched, {"states": count[0], "failed": len(failed)}


def check_schedule(bp, sched):
    load = collections.Counter()
    for j, p in enumerate(sched):
        job = bp["jobs"][j]
        if p is None:
            if not job.get("optional"):
                return f"job {j} has no machine"
            continue
        if p not in job["machines"]:
            return f"job {j} on machine {p} it may not use"
        load[p] += job["duration"]
    for p, room in enumerate(bp["rooms"]):
        if load[p] > room:
            return f"machine {p}: load {load[p]} above its room {room}"
    return None


def schedule_units(bp, sched):
    """The schedule as literals over the job variables (one true, the others
    false, for every job)."""
    lits = []
    for j, p in enumerate(sched):
        job = bp["jobs"][j]
        for q, a in zip(job["machines"], job["vars"]):
            lits.append(a if q == p else -a)
    return lits


# ---------------------------------------------------------------------------
# what the clauses force, against what the sums force
# ---------------------------------------------------------------------------

class UnitProp:
    """Plain unit propagation over a clause list and nothing more: no search,
    no learning, no solver.  A clause whose literals are all false but one
    makes that one true, again and again until nothing follows.

    After the constructor the file's own unit clauses are set and propagated
    (`ok` is False when that alone ends in a contradiction).  `assume(lits)`
    sets literals and propagates; it returns False at a contradiction.
    `back(mark)` unsets everything set since `mark = len(self.trail)`.
    `value(lit)` is 1 (true), -1 (false) or 0 (not set)."""

    def __init__(self, n_vars, clauses):
        self.n = n_vars
        self.val = [0] * (n_vars + 1)
        self.trail = []
        # every clause of two or more literals is on the lists of its first two literals,
        # and is looked at only when one of those two becomes false
        self.watch = [[] for _ in range(2 * n_vars + 1)]
        self.cls = []
        self.ok = True
        units = []
        for c in tidy(clauses)[0]:
            if c is None:
                continue
            if not c:
                self.ok = False
            elif len(c) == 1:
                units.append(c[0])
            else:
                self.watch[c[0] + n_vars].append(len(self.cls))
                self.watch[c[1] + n_vars].append(len(self.cls))
                self.cls.append(list(c))
        if self.ok:
            self.ok = self.assume(units)

    def value(self, lit):
        return self.val[lit] if lit > 0 else -self.val[-lit]

    def back(self, mark):
        for l in self.trail[mark:]:
            self.val[abs(l)] = 0
        del self.trail[mark:]

    def assume(self, lits):
        val, n, watch, cls, trail = self.val, self.n, self.watch, self.cls, self.trail
        head = len(trail)
        for l in lits:
            v = val[l] if l > 0 else -val[-l]
            if v < 0:
                return False
            if v == 0:
                val[abs(l)] = 1 if l > 0 else -1
                trail.append(l)
        while head < len(trail):
            fl = -trail[head]          # this literal has just become false
            head += 1
            ws = watch[fl + n]
            i = j = 0
            end = len(ws)
            while i < end:
                ci = ws[i]
                i += 1
                c = cls[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], fl
                first = c[0]
                fv = val[first] if first > 0 else -val[-first]
                if fv > 0:
                    ws[j] = ci         # the clause holds already
                    j += 1
                    continue
                for k in range(2, len(c)):
                    x = c[k]
                    if (val[x] if x > 0 else -val[-x]) >= 0:
                        c[1], c[k] = x, fl          # another literal that is not false: look at that one from now on
                        watch[x + n].append(ci)
                        break
                else:
                    ws[j] = ci
                    j += 1
                    if fv < 0:                      # every literal is false
                        while i < end:
                            ws[j] = ws[i]
                            j += 1
                            i += 1
                        del ws[j:]
                        return False
                    val[abs(first)] = 1 if first > 0 else -1     # all false but `first`: it has to be true
                    trail.append(first)
            del ws[j:]
        return True


def propagate_slowly(n_vars, clauses, lits):
    """The same fixed point by the definition, for the selftest: pass over all
    clauses until nothing changes.  Returns the values by variable (a list), or
    None at a contradiction."""
    val = [0] * (n_vars + 1)
    for l in lits:
        if val[abs(l)] == (-1 if l > 0 else 1):
            return None
        val[abs(l)] = 1 if l > 0 else -1
    changed = True
    while changed:
        changed = False
        for c in clauses:
            open_ = [l for l in c if (val[l] if l > 0 else -val[-l]) == 0]
            if any((val[l] if l > 0 else -val[-l]) > 0 for l in c):
                continue
            if not open_:
                return None
            if len(set(open_)) == 1:
                val[abs(open_[0])] = 1 if open_[0] > 0 else -1
                changed = True
    return val


def job_places(bp):
    """Job variable -> (job, machine) of a bare problem."""
    return {a: (j, p) for j, job in enumerate(bp["jobs"]) for p, a in zip(job["machines"], job["vars"])}


def forced_by_sums(bp, where, placed):
    """The job variables that can no longer be true once the job variables
    `placed` are true, by one machine's sum alone: every variable of a job
    that is not placed, on a machine where the room left is smaller than the
    job's duration.  (What a propagator for one weighted sum would set false.)"""
    load = collections.Counter()
    done = set()
    for a in placed:
        j, p = where[a]
        load[p] += bp["jobs"][j]["duration"]
        done.add(j)
    out = []
    for j, job in enumerate(bp["jobs"]):
        if j in done:
            continue
        for p, a in zip(job["machines"], job["vars"]):
            if job["duration"] > bp["rooms"][p] - load[p]:
                out.append(a)
    return out


def sample_gap(rd, bp, prop, samples, seed, depth, in_order):
    """Partial placements drawn at random, and for each: how many job
    variables the sums force false, and how many of those unit propagation
    over the clauses forces false too.

    One placement: a number of jobs from 1 to `depth` (drawn evenly), each put
    on a machine drawn among those where it still fits (by the durations of
    the jobs placed so far) and whose variable unit propagation has not set
    false.  The jobs are drawn at random, or with `in_order` they are the
    first jobs of the order in which the diagrams read them.  A placement that
    unit propagation refuses (a pruning rule forbids it, say) is dropped and
    counted in "refused"; another is drawn in its place.

    Returns the counts, or None with `in_order` when the diagrams share no
    order of the jobs (`job_order` says so): then there is nothing to measure
    under that name.  "samples" is the number of placements kept; it is below
    `samples` when too many were refused."""
    rng = random.Random(seed)
    where = job_places(bp)
    n_jobs = len(rd.jobs)                       # the jobs with a choice of machines; bp lists them first
    seq = []
    by_job, shared_order = job_order(rd)
    if in_order and not shared_order:
        # the machines ask about the jobs in orders that do not agree: there are no
        # "first jobs of the diagrams' order", and nothing is measured under that name
        return None
    for a in by_job:
        if rd.job_of[a] not in seq:
            seq.append(rd.job_of[a])
    root = len(prop.trail)
    t = {"samples": 0, "refused": 0, "placed": 0, "sum_forced": 0, "clauses_forced": 0, "samples_with_miss": 0}
    tries = 0
    while t["samples"] < samples and tries < 20 * samples and n_jobs:
        tries += 1
        k = rng.randint(1, min(depth, n_jobs))
        jobs = seq[:k] if in_order else rng.sample(range(n_jobs), k)
        placed = []
        load = collections.Counter()
        refused = False
        for j in jobs:
            job = bp["jobs"][j]
            cands = [a for p, a in zip(job["machines"], job["vars"])
                     if job["duration"] <= bp["rooms"][p] - load[p] and prop.value(a) >= 0]
            if not cands:
                break                            # no machine left for this job: the placement ends here
            a = rng.choice(cands)
            if not prop.assume([a]):
                refused = True
                break
            placed.append(a)
            load[where[a][1]] += job["duration"]
        if refused or not placed:
            t["refused"] += 1
        else:
            forced = forced_by_sums(bp, where, placed)
            also = sum(1 for a in forced if prop.value(a) < 0)
            t["samples"] += 1
            t["placed"] += len(placed)
            t["sum_forced"] += len(forced)
            t["clauses_forced"] += also
            t["samples_with_miss"] += also < len(forced)
        prop.back(root)
    return t


PROPAGATE_COLUMNS = ("file", "mode", "samples", "refused", "placed", "sum_forced", "clauses_forced", "missed", "share_missed",
                     "samples_with_miss")


def propagate_rows(path, samples=500, seed=0, depth=6, small=0.0):
    """The rows of `propagate` for one file (dicts with PROPAGATE_COLUMNS), or
    (None, why) when the file is not read."""
    rd, found = load(path, small=small)
    why = refusal(rd, found)
    if why:
        return None, why
    bp = bare_problem(rd, found)
    prop = UnitProp(rd.n_vars, rd.clauses)
    if not prop.ok:
        return None, "unit propagation alone ends in a contradiction: the file has no model"
    where = job_places(bp)
    forced = forced_by_sums(bp, where, [])
    rows = [dict(mode="no-job-placed", samples=1, refused=0, placed=0, sum_forced=len(forced),
                 clauses_forced=sum(1 for a in forced if prop.value(a) < 0), samples_with_miss=0)]
    rows[0]["samples_with_miss"] = int(rows[0]["clauses_forced"] < rows[0]["sum_forced"])
    for mode, in_order in (("any-jobs", False), ("first-jobs-of-the-diagram-order", True)):
        t = sample_gap(rd, bp, prop, samples, seed, depth, in_order)
        if t is None:
            # not measured: the row says so in its name and holds no number
            rows.append(dict({k: "NA" for k in PROPAGATE_COLUMNS}, mode="no-shared-diagram-order"))
        else:
            rows.append(dict(t, mode=mode))
            if t["samples"] < samples:
                print(f"c {os.path.basename(path)} {mode}: {t['samples']} placements kept where {samples} were asked for "
                      "(too many were refused by the clauses, or the file has no job with a choice)", file=sys.stderr)
    for r in rows:
        r["file"] = os.path.basename(path)
        if r["sum_forced"] != "NA":
            r["missed"] = r["sum_forced"] - r["clauses_forced"]
            r["share_missed"] = f"{r['missed'] / r['sum_forced']:.3f}" if r["sum_forced"] else "NA"
    return rows, None


def cmd_propagate(a):
    if a.true:
        return show_propagation(a)
    print("\t".join(PROPAGATE_COLUMNS))
    code = 0
    for path in a.files:
        rows, why = propagate_rows(path, a.samples, a.seed, a.depth, a.small)
        if rows is None:
            print(f"{os.path.basename(path)}\tnot-read:{' '.join(why.split())}", flush=True)
            code = 1
            continue
        for r in rows:
            print("\t".join(str(r[k]) for k in PROPAGATE_COLUMNS), flush=True)
    return code


def show_propagation(a):
    """`propagate FILE --true V,V,...`: one placement by hand.  Sets the job
    variables true, and lists every job variable the sums then force false
    with what unit propagation over the clauses made of it."""
    if len(a.files) != 1:
        raise SystemExit("--true goes with one file")
    try:
        placed = [int(x) for x in a.true.split(",")]
    except ValueError:
        raise SystemExit("--true takes job variables, comma separated") from None
    rd, found = load(a.files[0], small=a.small)
    why = refusal(rd, found)
    if why:
        print("not read:", why)
        return 1
    bp = bare_problem(rd, found)
    where = job_places(bp)
    if any(v not in where for v in placed) or len({where[v][0] for v in placed}) != len(placed):
        raise SystemExit("--true takes job variables of this file, at most one a job")
    load_ = collections.Counter()
    for v in placed:
        j, p = where[v]
        load_[p] += bp["jobs"][j]["duration"]
        print(f"set true: variable {v} = job {j} (duration {bp['jobs'][j]['duration']}) on machine {p} (room {bp['rooms'][p]})")
    over = [p for p in load_ if load_[p] > bp["rooms"][p]]
    if over:
        print(f"these jobs do not fit machine {over[0]}: nothing to compare")
        return 1
    prop = UnitProp(rd.n_vars, rd.clauses)
    if not prop.ok or not prop.assume(placed):
        print("unit propagation over the clauses ends in a contradiction: the clauses refuse this placement")
        return 1
    forced = forced_by_sums(bp, where, placed)
    word = {1: "TRUE", 0: "not set", -1: "false"}
    for v in forced:
        j, p = where[v]
        print(f"  variable {v} = job {j} (duration {bp['jobs'][j]['duration']}) on machine {p}: room left "
              f"{bp['rooms'][p] - load_[p]}, so the sum says false; the clauses: {word[prop.value(v)]}")
    also = sum(1 for v in forced if prop.value(v) < 0)
    print(f"the sums force {len(forced)} job variables false; unit propagation over the clauses forces {also} of them "
          f"and leaves {len(forced) - also} not set")
    print("(the durations are " + ("the smallest whole numbers" if found.get("smallest") else "numbers scaled from the linear "
          "program, not the smallest") + "; any numbers that pass the exact check rule out the same variables)")
    return 0


# ---------------------------------------------------------------------------
# clauses that one machine's sum implies and the file does not have
# ---------------------------------------------------------------------------

def implied_clauses(rd, found, bp, with_triples=True):
    """Clauses of negative literals over the job variables of one machine that
    follow from that machine's diagram alone: (singles) a job that does not
    fit the machine even alone, (pairs) two jobs that do not fit together,
    (triples) three jobs that do not fit together while every two of them do.
    Clauses the file has already are left out.  Returns three lists.

    Why each one follows from the file.  The exact check has shown, with
    whole numbers, that the machine's diagram allows a set of its jobs exactly
    when the set's weight is at most the room.  Weights are at least 1, so a
    set that contains these jobs weighs more than the room whatever else it
    contains, and the diagram ends at "refused" for every assignment in which
    they are all true.  The diagram's clauses and its root's unit clause are
    in the file, so no model of the file has them all true.  Each clause is
    tested twice before it is returned: the weights add up to more than the
    room, and the diagram, walked with just these variables true, ends at
    "refused" (`evaluate`)."""
    if check_weights(rd, found["weight"], found["room"]):
        raise SystemExit("no implied clauses: the exact check fails")
    have = {tuple(sorted(c)) for c in rd.norm if c is not None and 0 < len(c) <= 3 and all(x < 0 for x in c)}
    per = collections.defaultdict(list)       # machine -> [(duration, variable, job)]
    for j, job in enumerate(bp["jobs"]):
        for p, v in zip(job["machines"], job["vars"]):
            per[p].append((job["duration"], v, j))
    singles, pairs, triples = [], [], []

    def take(out, p, items):
        vs = [v for _, v, _ in items]
        c = tuple(sorted(-v for v in vs))
        if c in have:
            return
        if sum(found["weight"][v] for v in vs) <= found["room"][p] or evaluate(rd, rd.diagrams[p], set(vs)):
            raise SystemExit(f"a clause that is not implied was about to be written: {c} (machine {p})")
        out.append(c)

    for p in sorted(per):
        room = bp["rooms"][p]
        items = sorted(per[p], reverse=True)          # longest first
        fit = [x for x in items if x[0] <= room]
        for x in items:
            if x[0] > room:
                take(singles, p, [x])
        n = len(fit)
        for i in range(n):
            for k in range(i + 1, n):
                x, y = fit[i], fit[k]
                if x[2] == y[2]:
                    continue                           # two variables of one job on one machine do not occur
                if x[0] + y[0] > room:
                    take(pairs, p, [x, y])
                elif with_triples:
                    for m in range(k + 1, n):
                        z = fit[m]
                        if x[0] + y[0] + z[0] <= room:
                            break                      # sorted: no later job is longer
                        if z[2] in (x[2], y[2]) or x[0] + z[0] > room or y[0] + z[0] > room:
                            continue
                        take(triples, p, [x, y, z])
    return singles, pairs, triples


def cmd_implied(a):
    rd, found = load(a.file)
    why = refusal(rd, found)
    if why:
        print("not read:", why)
        return 1
    bp = bare_problem(rd, found)
    singles, pairs, triples = implied_clauses(rd, found, bp)
    add_triples = len(triples) <= a.triples_max
    extra = singles + pairs + (triples if add_triples else [])
    if a.out:
        with open(a.out, "w") as f:
            write_cnf(f, rd.n_vars, rd.clauses + extra)
    print("file\tclauses\tjob_variables\tsingles\tpairs\ttriples\ttriples_written\tclauses_written")
    print(f"{os.path.basename(a.file)}\t{len(rd.clauses)}\t{len(rd.job_of) + len(rd.loose)}\t{len(singles)}\t{len(pairs)}\t"
          f"{len(triples)}\t{'yes' if add_triples and triples else 'no'}\t{len(rd.clauses) + len(extra) if a.out else 'NA'}")
    return 0


def job_order(rd):
    """The job variables in the order the diagrams read them (every diagram
    reads its jobs in one common order, longest job first in the pcmax files):
    job by job, each job's variables in machine order.  Returns (list of
    variables, True when one order fits every diagram)."""
    succ = collections.defaultdict(set)
    indeg = collections.Counter()
    jobs = set()
    for d in rd.diagrams:
        seq = [rd.job_of[a] for a in (d["order"] or ()) if a in rd.job_of]
        jobs.update(seq)
        for p, q in zip(seq, seq[1:]):
            if q not in succ[p]:
                succ[p].add(q)
                indeg[q] += 1
    import heapq
    heap = [j for j in jobs if indeg[j] == 0]
    heapq.heapify(heap)
    out = []
    while heap:
        j = heapq.heappop(heap)
        out.append(j)
        for q in succ[j]:
            indeg[q] -= 1
            if indeg[q] == 0:
                heapq.heappush(heap, q)
    ok = len(out) == len(jobs)
    if not ok:
        out = sorted(jobs)
    # a job no diagram has in its order (a diagram without an order) goes last, and the list is then no common order
    rest = [j for j in range(len(rd.jobs)) if j not in jobs]
    return [a for j in out + rest for a in rd.jobs[j]], ok and not rest


def node_rooms(rd, d, weight):
    """For every node of a diagram, the room left for which the rest of the
    sum behaves as the node does: (smallest, largest)."""
    order = d["order"]
    nodes = rd.nodes
    level = {a: k for k, a in enumerate(order)}
    w = [weight[a] for a in order]
    L = len(order)
    suffix = [0] * (L + 1)
    for k in range(L - 1, -1, -1):
        suffix[k] = suffix[k + 1] + w[k]
    H, Lt = {}, {}
    for v in sorted(d["nodes"], key=lambda v: -level[nodes[v][0]]):
        a, lo, hi = nodes[v]
        k = level[a]
        bh, bl = -INF, INF
        for side, ch in ((0, lo), (1, hi)):
            add = w[k] if side else 0
            if ch == 0 or ch in rd.false_ends:
                h, l = -INF, 0
            elif ch in rd.true_ends:
                h, l = suffix[k + 1], INF
            else:
                k2 = level[nodes[ch][0]]
                h = H[ch] + suffix[k + 1] - suffix[k2]
                l = Lt[ch]
            bh = max(bh, h + add)
            bl = min(bl, l + add)
        H[v], Lt[v] = bh, bl
    return {v: (H[v], Lt[v] - 1) for v in d["nodes"]}


def rule_kinds(rd, found):
    """The pruning clauses by what they say, in the terms of the reading."""
    weight = found["weight"]
    room, mach = {}, {}
    for k, d in enumerate(rd.diagrams):
        room.update(node_rooms(rd, d, weight))
        for v in d["nodes"]:
            mach[v] = k
    job = rd.job_of.get        # None for a variable in no job group (a job of its own that may stay off)
    out = collections.Counter()
    for i, c in enumerate(rd.norm):
        r = rd.role[i]
        if c is None or not r.startswith("rule-"):
            continue             # no pruning rule, or one counted at its first copy
        # the clause's nodes (an end is no node) and its job variables
        vs = sorted((-x for x in c if -x in rd.nodes), key=lambda v: mach[v])
        js = sorted(-x for x in c if -x in rd.diagram_of)
        if r == "rule-two-jobs":
            a, b = js
            same = weight[a] == weight[b]
            later = None not in (job(a), job(b)) and (rd.diagram_of[a] > rd.diagram_of[b]) == (job(a) < job(b))
            out["two jobs of equal duration: the earlier job not on a later machine" if same and later else "two jobs: other"] += 1
        elif r == "rule-two-nodes-job":
            ok = False
            if len(vs) == 2 and len(js) == 1:
                a = js[0]
                j1, j2 = job(rd.nodes[vs[0]][0]), job(rd.nodes[vs[1]][0])
                ok = j1 is not None and j1 == j2 == job(a) and room[vs[0]] == room[vs[1]] and rd.diagram_of[a] == mach[vs[1]]
            out["two machines in the same state before a job: the job not on the later one" if ok else "two nodes and a job: other"] += 1
        elif r == "rule-node-job":
            which = "a node and a job: other"
            if len(vs) == 1 and len(js) == 1:
                v, a = vs[0], js[0]
                jv, ja = job(rd.nodes[v][0]), job(a)
                later = rd.diagram_of[a] > mach[v]
                lo, hi = room[v]
                if jv is None or ja is None:
                    pass
                elif jv == ja and later and lo <= weight[a] <= hi:
                    which = "a machine the job fills (state of a room of exactly the job): the job not on a later machine"
                elif jv > ja and later and lo <= weight[a] <= hi:
                    which = "the same, the state reached after the job's turn"
            out[which] += 1
    return out


def cmd_rules(a):
    rd, found = load(a.file, small=a.small)
    why = refusal(rd, found)
    if why:
        print("not read:", why)
        return 1
    # "Equal duration" below is by the durations in hand, and those are not unique:
    # say which were used (the smallest total, or what the first search gave).
    if found.get("smallest"):
        print("c durations: the smallest whole numbers", file=sys.stderr)
    else:
        print("c durations: scaled from the linear program, NOT the smallest" +
              (f" (the search for the smallest gave up after {a.small:g} s)" if a.small > 0 else " (no search for the smallest: --small 0)") +
              "; two jobs counted as of other durations here may be of equal duration by the smallest numbers", file=sys.stderr)
    for k, n in sorted(rule_kinds(rd, found).items(), key=lambda t: -t[1]):
        print(f"{n}\t{k}")
    return 0


def cmd_order(a):
    n_vars, clauses = read_cnf(a.file)
    rd = Reading(n_vars, clauses)
    if rd.faults or not rd.jobs:
        # a list of "the job variables" of a file that is not of the known form would be a guess
        print("not read:", "; ".join(rd.faults) or "no job with a choice of machines was found", file=sys.stderr)
        return 1
    order, ok = job_order(rd)
    if not ok:
        # job_order's list is then only the jobs by number: not what this command promises
        print("not read: the diagrams do not ask about the jobs in one common order, so there is no such list", file=sys.stderr)
        return 1
    print(",".join(map(str, order)))
    return 0


# ---------------------------------------------------------------------------
# commands
# ---------------------------------------------------------------------------

def reading_summary(rd):
    out = {"vars": rd.n_vars, "clauses": len(rd.clauses), "nodes": len(rd.nodes), "diagrams": len(rd.diagrams),
           "jobs": len(rd.jobs), "fixed_jobs": len(rd.fixed_jobs), "job_vars": len(rd.job_of),
           "roles": dict(rd.roles()), "notes": rd.notes}
    out["unreadable_diagrams"] = sum(1 for d in rd.diagrams if d["order"] is None or d["root"] is None or d["open"] or not d["asserted"])
    return out


def load(path, small=0.0, quiet=True):
    notes = []
    n_vars, clauses = read_cnf(path, notes=notes)
    rd = Reading(n_vars, clauses)
    rd.notes[:0] = notes
    if rd.diagrams:
        found = fit_weights(rd, quiet=quiet)[0]          # the verdict stays in rd.fit
    else:
        found = None
        rd.fit = {"verdict": "not-decided", "why": "no diagram was found", "shared": True, "only": None}
    if found and small > 0 and not rd.faults:
        found = smaller_weights(rd, found, seconds=small, quiet=quiet)
    return rd, found


def cmd_read(a):
    t0 = time.time()
    rd, found = load(a.file, small=a.small, quiet=False)
    s = reading_summary(rd)
    print(f"file {os.path.basename(a.file)}: {s['vars']} variables, {s['clauses']} clauses")
    print(f"  diagrams {s['diagrams']} ({s['unreadable_diagrams']} not readable), nodes {s['nodes']}, "
          f"jobs {s['jobs']} with a choice + {s['fixed_jobs']} fixed, job variables {s['job_vars']}")
    for r, n in sorted(s["roles"].items(), key=lambda t: -t[1]):
        print(f"  clauses {r}: {n}")
    for note in s["notes"]:
        print("  note:", note)
    for fault in rd.faults:
        print("  not of the known form:", fault)
    if not found:
        print("  " + no_weights_text(rd))
        return 1
    bad = check_weights(rd, found["weight"], found["room"])
    why = refusal(rd, found)
    if why:
        # no jobs, durations and rooms are stated for a reading that is refused
        print(f"  exact check: {len(rd.diagrams) - len(bad)} of {len(rd.diagrams)} diagrams are their weighted sum" +
              ("" if not bad else f"; FAILED {bad[:5]}"))
        print("  no bare problem" + ("" if rd.faults else ": " + why))
        return 1
    bp = bare_problem(rd, found)
    ds = [j["duration"] for j in bp["jobs"]]
    how = "smallest total" if found.get("smallest") else "scaled from the linear program"
    if a.small > 0 and not found.get("smallest"):
        how += f"; the smallest were not found in {a.small:g} s"
    print(f"  weights found ({how}): "
          f"durations {min(ds)} to {max(ds)}, {len(set(ds))} different; rooms {min(bp['rooms'])} to {max(bp['rooms'])}")
    print(f"  exact check: {len(rd.diagrams) - len(bad)} of {len(rd.diagrams)} diagrams are their weighted sum" +
          ("" if not bad else f"; FAILED {bad[:5]}"))
    total = sum(ds)
    print(f"  bare problem: {len(bp['jobs'])} jobs, {bp['machines']} machines, total duration {total}, total room {sum(bp['rooms'])}, "
          f"slack {sum(bp['rooms']) - total}")
    print(f"  seconds {time.time() - t0:.1f}")
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"file": os.path.basename(a.file), "summary": s, "bare": bp,
                       "weights": {"smallest": bool(found.get("smallest")), "scale": found.get("scale")}}, f)
    return 1 if bad else 0


def cmd_detect(a):
    print("file\tclauses\tnodes\tdiagrams\treadable\tasserted\tlevels_max\tjobs\tkind\tseconds")
    for path in a.files:
        t0 = time.time()
        name = os.path.basename(path)
        try:
            if os.path.getsize(path) > a.max_bytes:
                print(f"{name}\tNA\tNA\tNA\tNA\tNA\tNA\tNA\tskipped-size\t0")
                continue
            n_vars, clauses = read_cnf(path, max_clauses=a.max_clauses)
            if clauses is None:
                print(f"{name}\tNA\tNA\tNA\tNA\tNA\tNA\tNA\tskipped-clauses\t{time.time() - t0:.1f}")
                continue
            rd = Reading(n_vars, clauses)
            if not rd.diagrams:
                print(f"{name}\t{len(clauses)}\t0\t0\t0\t0\t0\t0\tnone\t{time.time() - t0:.1f}")
                continue
            # the verdict is about the readable diagrams alone: the weights are looked for in these and no others
            ridx = [k for k, d in enumerate(rd.diagrams)
                    if d["order"] is not None and d["root"] is not None and not d["open"] and d["asserted"]]
            readable = [rd.diagrams[k] for k in ridx]
            kind = "diagrams-not-asserted"
            if readable:
                # counters first: all weights one
                ones = {x: 1 for x in rd.diagram_of}
                unit = sum(1 for d in readable if (lambda b: b is not None and b[0] < b[1])(diagram_bounds(rd, d, ones)))
                if unit == len(readable):
                    kind = "counters"
                else:
                    kind = "not-decided"
                    try:
                        if len(rd.nodes) > a.max_nodes:
                            raise OverflowError
                        # Three tries, the strictest first: one weight a job for all diagrams;
                        # one weight a variable for all diagrams; every diagram by itself.
                        # The last one matters when two diagrams read the same variables with
                        # other weights (3a + 2b + c <= 3 and a + 2b + 3c <= 3): each is a
                        # weighted sum, and no one weight a variable fits both.
                        #
                        # Every try has one of three verdicts (fit_weights).  "not-sums" is
                        # written only when a diagram is PROVED to be no weighted sum; a try
                        # that found nothing and proved nothing is "not decided", and the
                        # line says so.
                        by_job = fit_weights(rd, shared=True, only=ridx)[1] if rd.jobs else None
                        by_var = None
                        if by_job == "weighted-sums":
                            kind = "weighted-sums-shared-by-job"
                        else:
                            by_var = fit_weights(rd, shared=False, only=ridx)[1]
                            if by_var == "weighted-sums":
                                kind = "weighted-sums"
                            else:
                                each = collections.Counter(fit_weights(rd, shared=False, only=[k])[1] for k in ridx)
                                yes, no, open_ = each["weighted-sums"], each["no-weighted-sums"], each["not-decided"]
                                if no:
                                    kind = (f"not-sums ({yes} of {len(ridx)} are weighted sums, {no} proved not" +
                                            (f", {open_} not decided" if open_ else "") + ")")
                                elif open_:
                                    kind = f"not-decided ({yes} of {len(ridx)} are weighted sums, {open_} not decided)"
                                else:
                                    kind = "weighted-sums-own-weights"
                        # a stricter form that was tried, not found and not ruled out
                        if kind.startswith("weighted-sums") and "not-decided" in (by_job, by_var):
                            kind += " (a stricter fit was not decided)"
                    except ImportError:
                        kind = "not-counters (no ortools for the weights)"
                    except OverflowError:
                        kind = "not-counters (too many nodes for the weights)"
                    if unit:
                        kind += f" ({unit} counters)"
            print(f"{name}\t{len(clauses)}\t{len(rd.nodes)}\t{len(rd.diagrams)}\t{len(readable)}\t"
                  # levels: the variables a diagram reads (counted so, the number exists for a diagram without an order too)
                  f"{sum(1 for d in rd.diagrams if d['asserted'])}\t"
                  f"{max(len({rd.nodes[v][0] for v in d['nodes']}) for d in rd.diagrams)}\t"
                  f"{len(rd.jobs)}\t{kind}\t{time.time() - t0:.1f}", flush=True)
        except (SystemExit, OSError) as e:     # no file, or no DIMACS file (read_cnf said why)
            print(f"{name}\tNA\tNA\tNA\tNA\tNA\tNA\tNA\tnot-read:{' '.join(str(e).split())}\t{time.time() - t0:.1f}", flush=True)
        except Exception as e:      # a census line, never a crash
            print(f"{name}\tNA\tNA\tNA\tNA\tNA\tNA\tNA\terror:{type(e).__name__}:{e}\t{time.time() - t0:.1f}", flush=True)
    return 0


def cmd_solve(a):
    rd, found = load(a.file, small=a.small)
    why = refusal(rd, found)
    if why:
        # every method needs the bare problem, the whole-formula ones for the schedule they report
        print("not read:", why)
        return 1
    bp = bare_problem(rd, found)
    model = None
    if a.method == "cpsat":
        res, dt, sched, info = solve_cpsat(bp, a.seconds, workers=a.workers, log=a.log, seed=a.seed)
    elif a.method in ("cpsat-full", "cpsat-cnf"):
        hint = None
        if a.hint:
            try:
                with open(a.hint) as f:
                    hint = json.load(f)["schedule"]
            except (OSError, ValueError, KeyError, TypeError) as e:
                raise SystemExit(f"{a.hint}: not a schedule file of this tool ({type(e).__name__}: {e})") from None
            if (not isinstance(hint, list) or len(hint) != len(bp["jobs"])
                    or any(p is not None and p not in job["machines"] for p, job in zip(hint, bp["jobs"]))):
                raise SystemExit(f"{a.hint}: not a schedule of this file's jobs")
        res, dt, sched, info, model = solve_cpsat_full(rd, bp, a.seconds, workers=a.workers, log=a.log, seed=a.seed,
                                                       sums=a.method == "cpsat-full", hint=hint, fixed=a.fixed)
        if model and a.model:
            write_model(a.model, model)
    elif a.method == "fill":
        res, dt, sched, info = solve_fill(bp, a.seconds)
    else:
        res, dt, sched, info = solve_plain(bp, a.seconds)
    err = check_schedule(bp, sched) if sched else None
    print(f"result {res}\tseconds {dt:.2f}\tmethod {a.method}\t{info}\tschedule-check {'ok' if sched and not err else err}")
    if sched and not err and a.out:
        with open(a.out, "w") as f:
            json.dump({"schedule": sched, "units": schedule_units(bp, sched)}, f)
    return 1 if err else 0


def check_units(rd, units):
    """None when the unit literals are a schedule of this reading: every job
    variable once, one true in every job, and every diagram walked to its true
    end (the file's own test of "the jobs fit the machine").  Else what is
    wrong, in a sentence."""
    if not isinstance(units, list) or any(type(u) is not int or u == 0 for u in units):
        return "the units are not a list of literals"
    want = set(rd.job_of) | set(rd.loose)
    have = [abs(u) for u in units]
    if len(set(have)) != len(have) or set(have) != want:
        return (f"the units are not over this file's job variables, each once ({len(units)} units, {len(want)} job variables, "
                f"{len(want - set(have))} of them without a unit)")
    true = {u for u in units if u > 0}
    for k, vs in enumerate(rd.jobs):
        n = sum(1 for a in vs if a in true)
        if n != 1:
            return f"job {k} is on {n} machines"
    for k, d in enumerate(rd.diagrams):
        if not evaluate(rd, d, true):
            return f"the jobs on machine {k} do not fit: its diagram ends at false"
    return None


def cmd_units(a):
    try:
        with open(a.schedule) as f:
            units = json.load(f)["units"]
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise SystemExit(f"{a.schedule}: not a schedule file of this tool ({type(e).__name__}: {e})") from None
    n_vars, clauses = read_cnf(a.file)
    # the units are written only for the file the schedule is of: read it and test them
    rd = Reading(n_vars, clauses)
    why = "; ".join(rd.faults) or check_units(rd, units)
    if why:
        raise SystemExit("no units written: " + why)
    write_cnf(sys.stdout, n_vars, clauses + [(u,) for u in units])
    return 0


# -- toys -------------------------------------------------------------------

def toy_diagram(weights, room, first_var, next_var):
    """A reduced diagram for sum(weights) <= room over variables first_var...,
    written as clauses the way the pcmax files write it.  Returns (clauses,
    next free variable).  Nodes are merged by the interval of room left for
    which the rest of the sum behaves the same."""
    n = len(weights)
    suffix = [0] * (n + 1)
    for k in range(n - 1, -1, -1):
        suffix[k] = suffix[k + 1] + weights[k]
    memo = {}      # (level, interval) -> node id
    table = {}     # node id -> (level, lo, hi)
    TRUE, FALSE = "T", "F"

    def build(k, r):
        """(node, interval lo, interval hi) for room r left before variable k."""
        if r < 0:
            return FALSE, -INF, -1
        if r >= suffix[k]:
            return TRUE, suffix[k], INF
        lo_n, lo_a, lo_b = build(k + 1, r)
        hi_n, hi_a, hi_b = build(k + 1, r - weights[k])
        a, b = max(lo_a, hi_a + weights[k]), min(lo_b, hi_b + weights[k])
        if lo_n == hi_n:
            return lo_n, a, b
        key = (k, a, b)
        if key not in memo:
            memo[key] = len(table)
            table[memo[key]] = (k, lo_n, hi_n)
        return memo[key], a, b

    root, _, _ = build(0, room)
    clauses = []
    ids = {}
    nv = next_var
    for node in list(table) + [TRUE, FALSE]:
        ids[node] = nv
        nv += 1
    for node, (k, lo, hi) in table.items():
        clauses.append((first_var + k, -ids[node], ids[lo]))
        clauses.append((-(first_var + k), -ids[node], ids[hi]))
    clauses.append((-ids[FALSE],))
    clauses.append((ids[TRUE],))
    if root in (TRUE, FALSE):
        if root == FALSE:
            clauses.append((ids[FALSE],))
    else:
        clauses.append((ids[root],))
    return clauses, nv


def toy_pcmax(durations, machines, bound):
    """n jobs on m machines, every job on every machine: exactly-one rules and
    one diagram a machine.  Variables job*m + machine + 1."""
    n, m = len(durations), machines
    clauses = []
    for j in range(n):
        vs = [j * m + x + 1 for x in range(m)]
        clauses.append(tuple(vs))
        for p in range(m):
            for q in range(p + 1, m):
                clauses.append((-vs[p], -vs[q]))
    nv = n * m + 1
    for x in range(m):
        # the diagram of machine x reads its variables in job order; they are
        # not consecutive, so build over stand-in variables and rename
        stand = nv
        cl, nv2 = toy_diagram(durations, bound, stand, stand + n)
        ren = {stand + j: j * m + x + 1 for j in range(n)}
        for c in cl:
            clauses.append(tuple((1 if l > 0 else -1) * ren.get(abs(l), abs(l)) for l in c))
        nv = nv2
    # close the gap the stand-in variables left: rename all variables densely
    used = sorted({abs(l) for c in clauses for l in c})
    dense = {v: i + 1 for i, v in enumerate(used)}
    clauses = [tuple((1 if l > 0 else -1) * dense[abs(l)] for l in c) for c in clauses]
    return len(used), clauses


def brute_schedules(durations, machines, bound):
    n = len(durations)
    count = 0
    load = [0] * machines

    def rec(j):
        nonlocal count
        if j == n:
            count += 1
            return
        for x in range(machines):
            if load[x] + durations[j] <= bound:
                load[x] += durations[j]
                rec(j + 1)
                load[x] -= durations[j]

    rec(0)
    return count


def cmd_selftest(a):
    rng = random.Random(7)
    fails = 0
    # 1. single diagrams: the reading equals the sum on every assignment
    for t in range(40):
        n = rng.randint(2, 9)
        ws = sorted((rng.randint(1, 12) for _ in range(n)), reverse=True)
        room = rng.randint(0, sum(ws) - 1)
        cl, nv = toy_diagram(ws, room, 1, n + 1)
        rd = Reading(nv - 1, cl)
        if not rd.diagrams:
            # the room is below the sum of the weights, so the toy has a root node: no diagram is a reading error
            print("FAIL: toy diagram not found", ws, room)
            fails += 1
            continue
        found = find_weights(rd, shared=False)
        if not found or check_weights(rd, found["weight"], found["room"]):
            print("FAIL: toy diagram not read", ws, room)
            fails += 1
            continue
        d = rd.diagrams[0]
        for bits in range(1 << n):
            tv = {k + 1 for k in range(n) if bits >> k & 1}
            want = sum(ws[k] for k in range(n) if bits >> k & 1) <= room
            got_d = evaluate(rd, d, tv)
            got_w = sum(found["weight"].get(v, 0) for v in tv) <= found["room"][0]
            if not (want == got_d == got_w):
                print("FAIL: toy diagram differs", ws, room, bits, want, got_d, got_w)
                fails += 1
                break
        small = smaller_weights(rd, found, seconds=5)
        if check_weights(rd, small["weight"], small["room"]) or sum(small["by_key"].values()) > sum(found["by_key"].values()):
            print("FAIL: smaller weights", ws, room)
            fails += 1
    # 2. a wrong weight is caught by the exact check
    cl, nv = toy_diagram([5, 4, 3, 2], 7, 1, 5)
    rd = Reading(nv - 1, cl)
    if not check_weights(rd, {1: 5, 2: 4, 3: 3, 4: 3}, {0: 7}) or check_weights(rd, {1: 5, 2: 4, 3: 3, 4: 2}, {0: 7}):
        print("FAIL: the exact check does not tell 2 from 3")
        fails += 1
    # 3. a diagram that is no weighted sum (x1 = x2) gets no weights
    cl = [(1, -3, 4), (-1, -3, 5), (2, -4, 6), (-2, -4, 7), (2, -5, 7), (-2, -5, 6), (3,), (6,), (-7,)]
    rd = Reading(7, cl)
    if len(rd.diagrams) != 1 or find_weights(rd, shared=False) is not None:
        print("FAIL: x1 = x2 was read as a weighted sum")
        fails += 1
    # 4. whole toy problems: read back, the bare problem's answer is the formula's
    for t in range(12):
        n, m = rng.randint(3, 6), rng.randint(2, 3)
        ws = sorted((rng.randint(2, 9) for _ in range(n)), reverse=True)
        bound = max(ws[0], (sum(ws) + m - 1) // m + rng.randint(-1, 1))
        nv, cl = toy_pcmax(ws, m, bound)
        rd = Reading(nv, cl)
        found = find_weights(rd)
        want = brute_schedules(ws, m, bound)
        if not found:
            # a machine that fits everything has a diagram without nodes: then, and only then, there is nothing to weigh
            if bound < sum(ws) or rd.diagrams:
                print("FAIL: toy problem not read", ws, m, bound)
                fails += 1
            continue
        if check_weights(rd, found["weight"], found["room"]) or len(rd.jobs) != n or any(r.startswith("other") for r in rd.role):
            print("FAIL: toy problem reading", ws, m, bound, rd.roles())
            fails += 1
            continue
        bp = bare_problem(rd, found)
        r1 = solve_plain(bp, 20)
        r2 = solve_cpsat(bp, 20)
        r3 = solve_fill(bp, 20)
        if (r1[0] == "SAT") != (want > 0) or (r2[0] == "SAT") != (want > 0) or (r3[0] == "SAT") != (want > 0):
            print("FAIL: toy problem answer", ws, m, bound, want, r1[0], r2[0], r3[0])
            fails += 1
        for r in (r1, r2, r3):
            if r[2] and check_schedule(bp, r[2]):
                print("FAIL: toy schedule", ws, m, bound)
                fails += 1
            if r[2]:
                # the schedule as units satisfies the formula once the nodes on the walked paths are set
                tv = {l for l in schedule_units(bp, r[2]) if l > 0}
                if not all(evaluate(rd, d, tv) for d in rd.diagrams):
                    print("FAIL: toy schedule refused by a diagram", ws, m, bound)
                    fails += 1
    # 5. the cases of the review
    #    (a) an empty clause is kept when a file is read, gives no bare problem, and the whole file has no model
    import os
    import tempfile
    nv, cl = toy_pcmax([5, 4, 3], 2, 7)
    rd0 = Reading(nv, cl)
    bp0 = bare_problem(rd0, find_weights(rd0))
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {nv} {len(cl) + 1}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")
        f.write("0\n")
        tmp = f.name
    nv2, cl2 = read_cnf(tmp)
    os.unlink(tmp)
    if len(cl2) != len(cl) + 1 or () not in cl2:
        print("FAIL: an empty clause was dropped by read_cnf")
        fails += 1
    else:
        rd = Reading(nv2, cl2)
        try:
            bare_problem(rd, find_weights(rd))
            print("FAIL: a file with an empty clause gave a bare problem")
            fails += 1
        except SystemExit:
            pass
        if solve_cpsat_full(rd, bp0, 20, sums=False)[0] != "UNSAT":
            print("FAIL: a file with an empty clause was not refuted")
            fails += 1
    #    (b) a diagram whose root is not asserted states no rule: no bare problem
    nv, cl = toy_pcmax([2, 2, 2], 2, 2)
    roots = {d["root"] for d in Reading(nv, cl).diagrams}
    rd = Reading(nv, [c for c in cl if not (len(c) == 1 and c[0] in roots)])
    found = find_weights(rd)
    if found:
        try:
            bare_problem(rd, found)
            print("FAIL: diagrams without an asserted root gave a bare problem")
            fails += 1
        except SystemExit:
            pass
    #    (c) the fill search keeps its time limit inside one machine's enumeration
    bp = {"machines": 2, "rooms": [31, 33], "fixed_jobs": 0,
          "jobs": [{"duration": 2, "machines": [0, 1], "vars": [0, 0]} for _ in range(32)]}
    t0 = time.time()
    r = solve_fill(bp, 0.001)
    if time.time() - t0 > 2.0 or r[0] == "SAT":
        print("FAIL: the fill search ran past its limit", round(time.time() - t0, 1), r[0])
        fails += 1
    # 6. the cases of the second review
    #    (d) the search in diagram order takes its order from the diagrams, not from the variable numbers:
    #        the 5/4/3 toy with the variables of the longest job and of the shortest job swapped
    nv, cl = toy_pcmax([5, 4, 3], 2, 7)
    swap = {1: 5, 2: 6, 5: 1, 6: 2}
    cl = [tuple((1 if l > 0 else -1) * swap.get(abs(l), abs(l)) for l in c) for c in cl]
    rd = Reading(nv, cl)
    want, shared = job_order(rd)
    if not shared or want[:2] != [5, 6] or fixed_order(rd) != want:
        print("FAIL: the search in diagram order does not follow the diagrams", want, shared)
        fails += 1
    else:
        bp = bare_problem(rd, find_weights(rd))
        if solve_cpsat_full(rd, bp, 20, sums=False, fixed=True)[0] != "SAT":
            print("FAIL: the search in diagram order on the renumbered toy")
            fails += 1
    fails += selftest_strict()
    print("selftest:", "ok" if not fails else f"{fails} FAILED")
    return 1 if fails else 0


def run_quiet(argv):
    """A command of this tool run in this process.  Returns (exit code, what it
    printed, its messages); the code is the word "traceback" when the command
    died on an error instead of ending with a message."""
    out, err = io.StringIO(), io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = run(argv)
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
        if isinstance(e.code, str):
            err.write(e.code)
    except Exception as e:
        code = "traceback"
        err.write(f"{type(e).__name__}: {e}")
    return code, out.getvalue(), err.getvalue()


def selftest_strict():
    """The cases of the second review.  A file that is not exactly the known
    form has to be refused or reported as not read, never read wrongly; and
    what says nothing new (a clause written twice, a literal written twice, a
    clause that is always true, a `p` line with wrong counts, other line
    breaks) must change no answer.  Returns the number of failures."""
    import tempfile
    fails = 0

    def expect(name, fn):
        nonlocal fails
        try:
            why = fn()
        except SystemExit as e:
            why = f"stopped with: {e}"
        except Exception as e:
            why = f"raised {type(e).__name__}: {e}"
        if why:
            print(f"FAIL: {name}: {why}")
            fails += 1

    def answers(n_vars, clauses):
        """What every method answers on a clause list (one value when they
        agree), with the reading and the bare problem."""
        rd = Reading(n_vars, clauses)
        bp = bare_problem(rd, find_weights(rd))
        got = {solve_plain(bp, 20)[0], solve_cpsat(bp, 20)[0], solve_fill(bp, 20)[0],
               solve_cpsat_full(rd, bp, 20, sums=True)[0], solve_cpsat_full(rd, bp, 20, sums=False)[0]}
        return got, rd, bp

    def refused(n_vars, clauses):
        """True when these clauses give no bare problem, for a reason: a fault
        of the reading, weights proved not to exist, or bare_problem's own
        refusal.  A search for weights that only found nothing is no reason."""
        rd = Reading(n_vars, clauses)
        found = find_weights(rd) if rd.diagrams else None
        if not found:
            return bool(rd.faults) or rd.fit["verdict"] == "no-weighted-sums"
        try:
            bare_problem(rd, found)
        except SystemExit:
            return True
        return False

    nv, cl = toy_pcmax([5, 4, 3], 2, 7)          # has a schedule (5 | 4 + 3); job variables 1,2 | 3,4 | 5,6
    nvu, clu = toy_pcmax([5, 4, 3], 2, 6)        # has none
    nv3, cl3 = toy_pcmax([5, 4, 3], 3, 7)        # three machines; job variables 1,2,3 | 4,5,6 | 7,8,9
    one, n1 = toy_diagram([5, 4, 3], 7, 1, 4)    # one sum over the variables 1, 2, 3; its nodes and ends from 4 on
    rd1 = Reading(n1 - 1, one)
    shift = n1 - 1
    copy = [tuple(l + shift if l > 0 else l - shift for l in c) for c in one]     # the same sum over other variables
    copy_true = Reading(2 * shift, copy).true_ends
    open_copy = [c for c in copy if not (len(c) == 1 and c[0] in copy_true)]      # ... without its true end's unit clause

    with tempfile.TemporaryDirectory() as tmp:
        def put(name, n_vars=0, clauses=(), text=None):
            path = os.path.join(tmp, name)
            with open(path, "w") as f:
                if text is None:
                    write_cnf(f, n_vars, clauses)
                else:
                    f.write(text)
            return path

        # (a) finding 1: a job's at-least-one clause written twice is one job, not two
        def clause_twice():
            got, rd, bp = answers(nv, [cl[0]] + cl)
            if len(rd.jobs) != 3:
                return f"{len(rd.jobs)} jobs read where 3 are written"
            if got != {"SAT"}:
                return f"the methods answer {sorted(got)}"
        expect("a job's clause written twice", clause_twice)

        # (b) finding 2: a clause ends at its 0, wherever the lines break
        def by_zeros():
            rows = [" ".join(map(str, c)) + " 0" for c in cl]
            rows[0] = "\n".join(map(str, cl[0])) + "\n0"        # one clause over three lines
            rows[1:3] = [rows[1] + " " + rows[2]]                # two clauses on one line
            rows.insert(2, "c a comment between clauses")
            # the p line is wrong both ways; the file ends the old SATLIB way
            text = f"c toy\np cnf {nv - 1} {len(cl) + 7}\n" + "\n".join(rows) + "\n%\n0\n"
            n2, got = read_cnf(put("lines.cnf", text=text))
            if got != cl:
                return f"{len(got)} clauses read where {len(cl)} are written, the first {got[:2]}"
            if n2 < nv:
                return f"{n2} variables where the clauses use {nv}"
            if read_cnf(put("lone.cnf", text="p cnf 2 2\n1 2 0\n0\n"))[1] != [(1, 2), ()]:
                return "a lone 0 is not kept as the empty clause"
            try:
                read_cnf(put("cut.cnf", text="p cnf 2 2\n1 2 0\n-1 -2\n"))
                return "a last clause without its 0 was accepted"
            except SystemExit:
                pass
            for method in ("plain", "cpsat-full"):
                code, out, err = run_quiet(["solve", put("lines.cnf", text=text), "--method", method])
                if code != 0 or "result SAT" not in out:
                    return f"solve --method {method} on it: exit {code}: {(out + err).strip()[-200:]}"
        expect("clauses that do not end where the lines end", by_zeros)

        # (c) finding 3: a diagram with an open end beside a good one: the good one keeps its weights, nothing crashes
        def open_beside_good():
            rd = Reading(2 * shift, one + open_copy)
            if len(rd.diagrams) != 2 or [d["open"] for d in rd.diagrams] != [False, True]:
                return "the toy is not one good and one open diagram"
            found = find_weights(rd, shared=False)
            if not found:
                return "the good diagram got no weights"
            b = diagram_bounds(rd, rd.diagrams[0], found["weight"])
            if b is None or found["room"][0] is None or not b[0] <= found["room"][0] < b[1]:
                return "the good diagram does not pass the exact check"
            if found["room"][1] is not None or not check_weights(rd, found["weight"], found["room"]):
                return "the open diagram was given a room"
            code, out, err = run_quiet(["detect", put("open.cnf", 2 * shift, one + open_copy)])
            row = out.splitlines()[-1].split("\t")
            if code != 0 or row[3:5] != ["2", "1"] or not row[8].startswith("weighted-sums"):
                return f"detect says {row[3:5]} {row[8]}"
        expect("a diagram with an open end beside a good one", open_beside_good)

        # (d) readings that are only partly of the known form: no bare problem, and every command says so
        two, n2 = toy_diagram([5, 4, 3], 6, 1, n1)             # a second sum over the same variables 1, 2, 3
        sym, n4 = toy_diagram([4, 4, 3], 7, 1, 4)              # variables 1 and 2 weigh the same
        inner, n6 = toy_diagram([2, 1], 2, 4, n1)              # a sum that reads the nodes 4 and 5 of `one` as variables
        root1 = rd1.diagrams[0]["root"]
        node1 = next(v for v in sorted(rd1.nodes) if v != root1)
        nvr, clr = toy_pcmax([2, 2, 2], 2, 2)
        roots = {d["root"] for d in Reading(nvr, clr).diagrams}
        bad = {
            "open-diagram": (2 * shift, one + open_copy),
            "variable-read-by-two-diagrams": (n2 - 1, one + two),
            "two-variables-of-a-job-on-one-machine": (n4 - 1, sym + [(1, 2), (-1, -2)]),
            # jobs 0 and 1 both on machine 0 is 9 > 7: the file has no model, the jobs and sums alone have one
            "unit-clauses-on-job-variables": (nv, cl + [(1,), (3,)]),
            "an-end-fixed-both-ways": (nv, cl + [(-next(iter(Reading(nv, cl).true_ends)),)]),
            "a-node-read-as-a-job-variable": (n6 - 1, one + inner),
            "two-roots": (n1, one + [(1, -n1, node1), (-1, -n1, next(iter(rd1.false_ends))), (n1,)]),
            "job-groups-that-overlap": (nv3, cl3 + [(1, 2)]),
            "job-groups-that-overlap-small-first": (nv3, [(1, 2)] + cl3),
            "no-asserted-root": (nvr, [c for c in clr if not (len(c) == 1 and c[0] in roots)]),
            "empty-clause": (nv, cl + [()]),
            "no-diagram": (3, [(1, 2, 3), (-1, -2), (-2, -3)]),
            "nothing": (0, []),
        }
        good = put("good.cnf", nv, cl)
        sched = os.path.join(tmp, "sched.json")

        def good_file():
            wants = ((["read", good], ""), (["solve", good, "--out", sched], "result SAT"),
                     (["solve", good, "--method", "plain"], "result SAT"), (["solve", good, "--method", "fill"], "result SAT"),
                     (["solve", good, "--method", "cpsat-full", "--hint", sched], "result SAT"),
                     (["solve", good, "--method", "cpsat-cnf", "--fixed"], "result SAT"),
                     (["rules", good, "--small", "0"], ""), (["order", good], "1,2,3,4,5,6"),
                     (["detect", good], "weighted-sums-shared-by-job"), (["units", good, sched], f"p cnf {nv} {len(cl) + 6}"))
            for argv, want in wants:
                code, out, err = run_quiet(argv)
                if code != 0 or want not in out:
                    return f"{' '.join(argv[:1] + argv[2:])}: exit {code}: {(out + err).strip()[-200:]}"
            # the formula with the schedule's unit clauses has a model
            n, with_units = read_cnf(put("good.units.cnf", text=out))
            rd0 = Reading(nv, cl)
            if len(with_units) != len(cl) + 6 or solve_cpsat_full(Reading(n, with_units), bare_problem(rd0, find_weights(rd0)), 20, sums=False)[0] != "SAT":
                return "the formula with the schedule's unit clauses has no model"
            # a schedule of another file is not written as units
            code, out, err = run_quiet(["units", put("good3.cnf", nv3, cl3), sched])
            if code in (0, "traceback"):
                return f"units with another file's schedule: exit {code}"
        expect("every command on a file of the known form", good_file)

        for name, (n, c) in bad.items():
            def partly(name=name, n=n, c=c):
                if not refused(n, c):
                    return "a bare problem was made"
                path = put(name + ".cnf", n, c)
                wrong = []
                for argv in (["read", path], ["solve", path], ["solve", path, "--method", "cpsat-full"],
                             ["rules", path, "--small", "0"], ["order", path], ["units", path, sched],
                             ["propagate", path, "--samples", "5"], ["propagate", path, "--true", "1"],
                             ["implied", path, "--out", os.path.join(tmp, "never.cnf")]):
                    code, out, err = run_quiet(argv)
                    if code in (0, "traceback") or "result SAT" in out or "result UNSAT" in out:
                        wrong.append(f"{' '.join(argv[:1] + argv[2:])} (exit {code})")
                code, out, err = run_quiet(["detect", path])
                if code != 0 or "\terror:" in out:
                    wrong.append(f"detect (exit {code}: {out.splitlines()[-1].split(chr(9))[8] if out else err})")
                if os.path.exists(os.path.join(tmp, "never.cnf")):
                    wrong.append("implied wrote a file")
                if wrong:
                    return "not refused by " + ", ".join(wrong)
            expect("partly of the known form: " + name, partly)

        # (e) what says nothing new changes no answer: every clause twice (once with a literal twice, once the
        #     other way round), clauses that are always true, a p line with wrong counts
        for n, c, want in ((nv, cl, "SAT"), (nvu, clu, "UNSAT")):
            def same(n=n, c=c, want=want):
                messy = []
                for x in c:
                    messy.append(x + x[:1])
                    messy.append(tuple(reversed(x)))
                messy.insert(3, (1, -1, 2))
                messy.append((-n, 3, n))
                base, rd0, bp0 = answers(n, c)
                got, rd, bp = answers(n, messy)
                if base != {want} or got != {want}:
                    return f"the methods answer {sorted(got)}, on the plain file {sorted(base)}"
                if any(r.startswith("other") for r in rd.role) or len(rd.jobs) != len(rd0.jobs) or bp != bp0:
                    return "the reading changed"
                text = f"p cnf {n - 2} 3\n" + "".join(" ".join(map(str, x)) + " 0\n" for x in messy)
                path = put(f"messy-{want}.cnf", text=text)
                for argv, word in ((["read", path], "exact check"), (["solve", path], "result " + want),
                                   (["solve", path, "--method", "cpsat-full"], "result " + want)):
                    code, out, err = run_quiet(argv)
                    if code != 0 or word not in out:
                        return f"{' '.join(argv[:1] + argv[2:])}: exit {code}: {(out + err).strip()[-200:]}"
            expect(f"clauses that say nothing new ({want})", same)

        # (f) a machine whose diagram refuses every set, the empty one too (its true end is a second false end):
        #     the room is below zero, and no method may call that a schedule with the machine left empty
        def no_set_fits():
            end = min(Reading(nv3, cl3).true_ends)
            c = [(-end,) if x == (end,) else x for x in cl3]
            got, rd, bp = answers(nv3, c)
            if min(bp["rooms"]) >= 0 or got != {"UNSAT"}:
                return f"rooms {bp['rooms']}, the methods answer {sorted(got)}"
            for method in ("cpsat", "plain", "fill", "cpsat-full", "cpsat-cnf"):
                code, out, err = run_quiet(["solve", put("refuses-all.cnf", nv3, c), "--method", method])
                if code != 0 or "result UNSAT" not in out:
                    return f"solve --method {method}: exit {code}: {(out + err).strip()[-200:]}"
            # the same with no job at all on that machine
            got = {solve_plain(dict(bp, jobs=[]), 5)[0], solve_cpsat(dict(bp, jobs=[]), 5)[0], solve_fill(dict(bp, jobs=[]), 5)[0]}
            if got != {"UNSAT"}:
                return f"without jobs the methods answer {sorted(got)}"
        expect("a machine that refuses every set", no_set_fits)

        # (g) review round 3: two sums over the same variables with other weights (3a + 2b + c <= 3 and
        #     a + 2b + 3c <= 3; the first needs a heavier than c, the second c heavier than a).  Each is a
        #     weighted sum, and the detector has to say so; a third diagram that is no sum is counted apart.
        def own_weights():
            first, m1 = toy_diagram([3, 2, 1], 3, 1, 4)
            second, m2 = toy_diagram([1, 2, 3], 3, 1, m1)
            code, out, err = run_quiet(["detect", put("own.cnf", m2 - 1, first + second)])
            row = out.splitlines()[-1].split("\t")
            if code != 0 or row[3:5] != ["2", "2"] or not row[8].startswith("weighted-sums"):
                return f"detect says {row[3:5]} {row[8]}"
            # x1 = x2 written as a diagram over fresh variables (the toy of section 3) beside them
            s = m2 - 1
            no_sum = [tuple(l + s if l > 0 else l - s for l in c)
                      for c in [(1, -3, 4), (-1, -3, 5), (2, -4, 6), (-2, -4, 7), (2, -5, 7), (-2, -5, 6), (3,), (6,), (-7,)]]
            code, out, err = run_quiet(["detect", put("own3.cnf", s + 7, first + second + no_sum)])
            row = out.splitlines()[-1].split("\t")
            if code != 0 or row[3:5] != ["3", "3"] or not row[8].startswith("not-sums") or "2 of 3" not in row[8]:
                return f"with a diagram that is no sum, detect says {row[3:5]} {row[8]}"
        expect("two sums over the same variables with other weights", own_weights)

        # (h) unit propagation over the clauses against the sums, on the toy 5, 4, 3 hours on two machines of 7.
        #     Machine 0's diagram asks about job 0 (variable 1), then job 1 (variable 3), then job 2 (variable 5).
        #     By hand: job 2 (3 hours, variable 5) on machine 0 leaves room 4, so job 0 (5 hours, variable 1) no
        #     longer fits.  The node that asks about job 2 after job 0 is now refused, but the node above it asks
        #     about job 1, which is still open, so nothing reaches the root: the clauses leave variable 1 unset.
        #     Job 1 (variable 3) on machine 0: job 0 no longer fits either, and here the clauses do set variable 1
        #     false, because the refused node hangs directly under the root.  Job 0 (variable 1) on machine 0
        #     leaves room 2: variables 3 and 5 no longer fit, the diagram is asked in its own order, and the
        #     clauses set both false.
        def clauses_against_sums():
            rd = Reading(nv, cl)
            bp = bare_problem(rd, find_weights(rd))
            where = job_places(bp)
            prop = UnitProp(nv, cl)
            root = len(prop.trail)
            for placed, forced, unset in (([5], [1], [1]), ([6], [2], [2]), ([3], [1], []), ([4], [2], []),
                                          ([1], [3, 5], []), ([2], [4, 6], []), ([], [], [])):
                if not prop.assume(placed):
                    return f"the clauses refuse {placed}"
                got = sorted(forced_by_sums(bp, where, placed))
                left = [v for v in got if prop.value(v) == 0]
                slow = propagate_slowly(nv, cl, placed)
                if got != forced or left != unset:
                    return f"{placed} true: the sums force {got} (by hand {forced}), the clauses leave {left} unset (by hand {unset})"
                if slow is None or slow != prop.val:
                    return f"{placed} true: the propagation differs from the one written by its definition"
                prop.back(root)
            # the fast propagation against the definition, on files with pruning rules and at random literals
            rng = random.Random(3)
            for n, c in ((nv3, cl3 + [(-1, -5), (-12, -4), (-13, -17, -6)]), (nvu, clu)):
                p2 = UnitProp(n, c)
                base = len(p2.trail)
                for _ in range(300):
                    lits = [rng.choice((1, -1)) * rng.randint(1, n) for _ in range(rng.randint(1, 4))]
                    if len({abs(l) for l in lits}) != len(lits):
                        continue
                    fast = p2.assume(lits)
                    slow = propagate_slowly(n, c, lits)
                    if fast != (slow is not None) or (fast and slow != p2.val):
                        return f"propagation of {lits} differs from the one written by its definition"
                    p2.back(base)
            # the command, one job a placement.  By hand (the list above): job 2 placed: 1 forced by the sum,
            # missed by the clauses; job 1: 1 forced, seen; job 0: 2 forced, both seen.  With the first job of
            # the diagrams' order (job 0) every placement has 2 forced and none missed.
            rows, why = propagate_rows(good, samples=200, seed=1, depth=1)
            if rows is None or [r["mode"] for r in rows] != ["no-job-placed", "any-jobs", "first-jobs-of-the-diagram-order"]:
                return f"propagate: {why}"
            none, any_, first = rows
            if (none["sum_forced"], first["missed"], first["sum_forced"]) != (0, 0, 2 * first["samples"]):
                return f"propagate, by hand 0 forced with no job, 2 a sample and none missed in order: {none} {first}"
            if any_["samples"] != 200 or any_["missed"] != any_["samples_with_miss"] or not 0 < any_["missed"] < 200 \
                    or not 200 < any_["sum_forced"] < 400 or any_["clauses_forced"] != any_["sum_forced"] - any_["missed"]:
                return f"propagate, any jobs: {any_}"
            code, out, err = run_quiet(["propagate", good, "--true", "5"])
            if code != 0 or "forces 0 of them and leaves 1 not set" not in out:
                return f"propagate --true 5: exit {code}: {(out + err).strip()[-200:]}"
        expect("what the sums force and the clauses do not", clauses_against_sums)

        # (i) the clauses a machine's sum implies.  By hand on the toy: 5 + 4 and 5 + 3 exceed 7 on both machines
        #     (four pairs), 4 + 3 does not, no job is too long alone and no triple is new.  Four jobs of 3 hours on
        #     two machines of 8: every two fit, every three do not: four triples a machine.
        def implied():
            for n, c, by_hand in ((nv, cl, (0, 4, 0)), toy_pcmax([3, 3, 3, 3], 2, 8) + ((0, 0, 8),),
                                  toy_pcmax([5, 4, 3], 2, 6) + ((0, 6, 0),)):
                rd = Reading(n, c)
                found = find_weights(rd)
                bp = bare_problem(rd, found)
                lists = implied_clauses(rd, found, bp)
                if tuple(len(x) for x in lists) != by_hand:
                    return f"{tuple(len(x) for x in lists)} singles, pairs, triples where {by_hand} are counted by hand"
                before = solve_cpsat_full(rd, bp, 20, sums=False)[0]
                for x in lists[0] + lists[1] + lists[2]:
                    # the file with every literal of the clause made false has no model
                    if solve_cpsat_full(Reading(n, c + [(-l,) for l in x]), bp, 20, sums=False)[0] != "UNSAT":
                        return f"the clause {x} does not follow from the file"
                more = c + lists[0] + lists[1] + lists[2]
                rd2 = Reading(n, more)
                if solve_cpsat_full(rd2, bp, 20, sums=False)[0] != before:
                    return "the file with the implied clauses answers otherwise"
                # a pair is a clause of the pruning form "two jobs", so the file with the pairs is still read
                if Reading(n, c + lists[1]).faults:
                    return "the file with the implied pairs is not read"
            out_path = os.path.join(tmp, "good.implied.cnf")
            code, out, err = run_quiet(["implied", good, "--out", out_path])
            if code != 0 or out.splitlines()[-1].split("\t")[3:] != ["0", "4", "0", "no", str(len(cl) + 4)]:
                return f"implied: exit {code}: {(out + err).strip()[-200:]}"
            wrote = read_cnf(out_path)[1]
            if wrote[:len(cl)] != cl or sorted(wrote[len(cl):]) != [(-6, -2), (-5, -1), (-4, -2), (-3, -1)]:
                return f"implied wrote {wrote[len(cl):]}"
        expect("the clauses a machine's sum implies", implied)

        # (j) review round 4: a search with a bound that finds nothing has decided nothing.  32 nodes in a chain,
        #     in turn "job not here: allowed, here: go on" and "job not here: go on, here: refused".  That is a
        #     weighted sum whose smallest weights grow like the Fibonacci numbers, past the first search's bound
        #     of a million (largest weight 2,178,309, room 3,524,577).
        def bounded_search():
            n = 32
            true_end, false_end = 2 * n + 1, 2 * n + 2
            c = []
            for i in range(n):
                nxt = n + 2 + i if i + 1 < n else (true_end if i % 2 else false_end)
                lo, hi = (true_end, nxt) if i % 2 == 0 else (nxt, false_end)
                c += [(i + 1, -(n + 1 + i), lo), (-(i + 1), -(n + 1 + i), hi)]
            c += [(true_end,), (-false_end,), (n + 1,)]
            rd = Reading(false_end, c)
            found = find_weights(rd, shared=False)
            if not found or check_weights(rd, found["weight"], found["room"]):
                return "a weighted sum with weights above a million got no weights"
            kind = run_quiet(["detect", put("chain32.cnf", false_end, c)])[1].splitlines()[-1].split("\t")[8]
            if not kind.startswith("weighted-sums"):
                return f"detect says {kind}"
            if fit_weights(rd, shared=False)[1] != "weighted-sums":
                return "the verdict is not 'weighted-sums'"
            # the first search alone (its bound kept, the second step switched off) must say "not decided"
            got = fit_weights(rd, shared=False, no_bound=False)
            if got[0] is not None or got[1] != "not-decided":
                return f"the bounded search alone says {got[1]}"
            # x1 = x2 as a diagram is no weighted sum, and that is proved: the programme without a bound has no solution
            no_sum = [(1, -3, 4), (-1, -3, 5), (2, -4, 6), (-2, -4, 7), (2, -5, 7), (-2, -5, 6), (3,), (6,), (-7,)]
            got = fit_weights(Reading(7, no_sum), shared=False)
            if got[0] is not None or got[1] != "no-weighted-sums":
                return f"x1 = x2 gets the verdict {got[1]}"
            code, out, err = run_quiet(["detect", put("nosum.cnf", 7, no_sum)])
            kind = out.splitlines()[-1].split("\t")[8]
            if not kind.startswith("not-sums") or "proved" not in kind:
                return f"on x1 = x2 detect says {kind}"
            code, out, err = run_quiet(["read", put("nosum.cnf", 7, no_sum)])
            if code != 1 or "proved" not in out:
                return f"on x1 = x2 read says: {out.strip().splitlines()[-1]}"
        expect("a bounded search that finds nothing decides nothing", bounded_search)

        # (k) review round 4: two machines that ask about the three jobs in opposite orders share no order.
        #     Jobs A, B, C of 5, 4, 3 hours; variables A: 1, 2; B: 3, 4; C: 5, 6 (machine 0, machine 1), the
        #     clauses of job C first.  Machine 0 asks A, B, C; machine 1 asks C, B, A.  There is no "first jobs
        #     of the diagrams' order", so nothing may be reported under that name, and `order` has no list.
        def no_shared_order():
            c = []
            for vs in ((5, 6), (3, 4), (1, 2)):
                c += [vs, (-vs[0], -vs[1])]
            d0, m = toy_diagram([5, 4, 3], 7, 101, 7)          # 101, 102, 103 stand for the questions in turn
            d1, m2 = toy_diagram([3, 4, 5], 7, 201, m)
            ren = {101: 1, 102: 3, 103: 5, 201: 6, 202: 4, 203: 2}
            c += [tuple((1 if l > 0 else -1) * ren.get(abs(l), abs(l)) for l in x) for x in d0 + d1]
            rd = Reading(m2 - 1, c)
            if rd.faults or job_order(rd)[1] or refusal(rd, find_weights(rd)):
                return "the toy is not two readable machines without a shared order"
            path = put("opposite.cnf", m2 - 1, c)
            rows, why = propagate_rows(path, samples=20, seed=0, depth=1)
            if rows is None or rows[-1]["mode"] != "no-shared-diagram-order" or rows[-1]["sum_forced"] != "NA":
                return f"propagate reports {rows and {k: rows[-1][k] for k in ('mode', 'samples', 'share_missed')}}"
            if rows[1]["mode"] != "any-jobs" or rows[1]["samples"] != 20:
                return "the row for any jobs is gone too"
            code, out, err = run_quiet(["order", path])
            if code == 0 or out.strip():
                return f"order printed a list (exit {code}): {out.strip()}"
        expect("machines that share no order of the jobs", no_shared_order)
    return fails


def run(argv=None):
    """Read the command line and run the command; returns its exit code."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("read")
    p.add_argument("file")
    p.add_argument("--json")
    p.add_argument("--small", type=float, default=0.0, help="seconds to look for the smallest weights")
    p.set_defaults(fn=cmd_read)
    p = sub.add_parser("detect")
    p.add_argument("files", nargs="+")
    p.add_argument("--max-bytes", type=int, default=60_000_000, help="skip files larger than this on disk")
    p.add_argument("--max-clauses", type=int, default=6_000_000)
    p.add_argument("--max-nodes", type=int, default=400_000)
    p.set_defaults(fn=cmd_detect)
    p = sub.add_parser("solve")
    p.add_argument("file")
    p.add_argument("--method", choices=["cpsat", "plain", "fill", "cpsat-full", "cpsat-cnf"], default="cpsat",
                   help="cpsat: the bare problem; plain, fill: the two searches written here; cpsat-full: the whole formula with the "
                        "sums stated beside it; cpsat-cnf: the whole formula alone")
    p.add_argument("--model", help="with cpsat-full or cpsat-cnf: write the model of the formula here (s and v lines)")
    p.add_argument("--hint", help="with cpsat-full or cpsat-cnf: a schedule file (from --out) as the starting point")
    p.add_argument("--fixed", action="store_true", help="with cpsat-full or cpsat-cnf: decide the jobs in the file's order")
    p.add_argument("--seconds", type=float, default=60.0)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--small", type=float, default=0.0)
    p.add_argument("--log", action="store_true")
    p.add_argument("--out")
    p.set_defaults(fn=cmd_solve)
    p = sub.add_parser("units")
    p.add_argument("file")
    p.add_argument("schedule")
    p.set_defaults(fn=cmd_units)
    p = sub.add_parser("rules")
    p.add_argument("file")
    p.add_argument("--small", type=float, default=60.0)
    p.set_defaults(fn=cmd_rules)
    p = sub.add_parser("order")
    p.add_argument("file")
    p.set_defaults(fn=cmd_order)
    p = sub.add_parser("propagate")
    p.add_argument("files", nargs="+")
    p.add_argument("--samples", type=int, default=500, help="placements kept for each of the two ways of drawing them")
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--depth", type=int, default=6, help="a placement has 1 to this many jobs")
    p.add_argument("--small", type=float, default=0.0, help="seconds to look for the smallest weights (they change no count)")
    p.add_argument("--true", help="one placement by hand instead: job variables to set true, comma separated")
    p.set_defaults(fn=cmd_propagate)
    p = sub.add_parser("implied")
    p.add_argument("file")
    p.add_argument("--out", help="write the formula with the implied clauses added here")
    p.add_argument("--triples-max", type=int, default=0, help="add the triples too when there are at most this many")
    p.set_defaults(fn=cmd_implied)
    p = sub.add_parser("selftest")
    p.set_defaults(fn=cmd_selftest)
    a = ap.parse_args(argv)
    try:
        return a.fn(a)
    except ImportError as e:
        raise SystemExit(f"a package is missing ({e}): run with ~/.cache/sat13-cpsat/venv/bin/python") from None
    except OSError as e:
        raise SystemExit(f"a file cannot be read or written: {e}") from None


def main():
    sys.exit(run())


if __name__ == "__main__":
    main()
