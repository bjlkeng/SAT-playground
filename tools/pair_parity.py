#!/usr/bin/env python3
"""Pairs and an odd count: a reading that knows nothing of any puzzle (bead SAT-playground-d96.17).

The argument, in everyday words.  19 dancers must all dance in couples.  "Everyone has a partner"
and "nobody has two" cannot both hold: the number of couples would be nine and a half.  In a
formula: a variable for every possible couple; for every dancer a group "exactly one of my couples
is true"; every couple variable is in two groups (its two dancers); the number of groups is odd.
Add the groups up: twice the number of couples equals 19.  Halve: contradiction.

More generally, without the picture: take any set of "exactly one of these literals" groups.  If
some of them can be picked so that every variable occurs an even number of times among the picked
groups while the number of ones they ask for is odd, the formula has no model.  Which groups to
pick is linear algebra over "even and odd" (Gaussian elimination).

What this tool does, with no knowledge of how the formula was written:
  1. Unit propagation at the root, and failed literals: set a literal, propagate; a conflict makes
     its negation a fact.  (Unit propagation: when all literals of a clause but one are false, the
     last one is true.)
  2. "Not both": a and b exclude each other when setting one makes propagation set the other false.
  3. Groups.  For a literal a, set a and the literals it excludes to false one after the other.
     When propagation fails, or sets one of them true, the literals whose being false caused it
     form a clause "at least one of these" that the formula implies.  If they also exclude each
     other two by two, that is a group "exactly one of these".
  4. Even and odd: elimination over the groups.  If a contradiction comes out, the picked groups.
  5. The proof for VeriPB (cutting planes): the facts of 1 and the clauses of 2 and 3 by reverse
     unit propagation, "at most one" of each group from its "not both" clauses, then both sums
     halved.  VeriPB checks it against the formula; a copy with one group left out must be rejected.

  pair_parity.py run FILE [--out DIR] [--veripb PATH] [--seconds N] [--no-proof]
  pair_parity.py check FILE DUMP [--out DIR] [--veripb PATH]   step 5 alone, for what the fast tool
                                                  found (tools/pair-parity, --dump): proof, VeriPB
  pair_parity.py shuffle FILE OUT [--seed N]      the same formula with variables renamed, some
                                                  flipped, clauses and literals in another order
  pair_parity.py toy KIND N OUT                   KIND: direct | counter  (a perfect matching on
                                                  N points, every two may pair; no model for odd N)
  pair_parity.py selftest [--veripb PATH]

One line per run: "c pairparity status=... key=value ...".  status: refuted (with veripb=accepted
when the proof was checked), root-conflict (failed literals alone refute it), none (no
contradiction among the groups found), limit (time ran out; says where).  --seconds covers
loading the clauses and steps 1 to 4, not reading the file from disk and not the proof check
(tools/pair-parity times all of its run).  Exit 0 unless a proof
that was written is not accepted, or the tampered copy is.
"""
import argparse
import itertools
import lzma
import os
import random
import subprocess
import sys
import time

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
DEFAULT_VERIPB = os.path.join(ROOT_DIR, "tools", "checkers", "VeriPB", "target", "release", "veripb")
ASSUMED, AT_ROOT = -1, -2
MAX_NEIGHBOURS = 4000      # a literal that excludes more than this many is not looked at
PASSES = 4                 # orders tried for one literal


def read_cnf(path):
    """(variables, clauses) of a DIMACS file, plain or .xz; clauses end at their 0, not at a line."""
    op = lzma.open if path.endswith(".xz") else open
    nv, clauses, cur = 0, [], []
    with op(path, "rt") as f:
        for line in f:
            if not line or line[0] in "c%":
                continue
            if line[0] == "p":
                nv = int(line.split()[2])
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(v)
    return nv, clauses


def write_cnf(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def ix(l):
    return 2 * abs(l) + (l < 0)


def lit(i):
    return -(i >> 1) if i & 1 else i >> 1


class Prop:
    """Unit propagation with two watched literals, a trail, and the reason of every literal."""

    def __init__(self, nv, clauses, tick=None):
        n = 2 * nv + 2
        self.nv = nv
        self.val = [0] * n                       # by literal index: 1 true, -1 false, 0 open
        self.watch = [[] for _ in range(n)]
        self.cls = []
        self.trail = []
        self.reason = [None] * (nv + 1)
        self.pos = [-1] * (nv + 1)
        self.qhead = 0
        self.ok = True
        self.work = 0
        units = []
        for n, c in enumerate(clauses):
            if tick and n % 1024 == 0:
                tick()                           # the caller's clock
            seen = dict.fromkeys(ix(l) for l in c)   # a literal once, in the clause's order
            if any(x ^ 1 in seen for x in seen):
                continue                         # a clause with x and not x says nothing
            c2 = list(seen)
            if not c2:
                self.ok = False
            elif len(c2) == 1:
                units.append(c2[0])
            else:
                self.watch[c2[0]].append(len(self.cls))
                self.watch[c2[1]].append(len(self.cls))
                self.cls.append(c2)
        for u in units:
            if self.val[u] == -1:
                self.ok = False
            elif self.val[u] == 0:
                self.set(u, AT_ROOT)
        if self.ok and self.propagate() >= 0:
            self.ok = False
        self.root = len(self.trail)

    def set(self, x, why):
        self.val[x] = 1
        self.val[x ^ 1] = -1
        self.pos[x >> 1] = len(self.trail)
        self.reason[x >> 1] = why
        self.trail.append(x)

    def propagate(self):
        """Returns the index of a clause that is all false, or -1."""
        val, watch, cls, trail = self.val, self.watch, self.cls, self.trail
        while self.qhead < len(trail):
            fl = trail[self.qhead] ^ 1
            self.qhead += 1
            ws = watch[fl]
            i = j = 0
            n = len(ws)
            self.work += n
            while i < n:
                ci = ws[i]
                i += 1
                c = cls[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                o = c[0]
                if val[o] == 1:
                    ws[j] = ci
                    j += 1
                    continue
                for k in range(2, len(c)):
                    if val[c[k]] != -1:
                        c[1], c[k] = c[k], c[1]
                        watch[c[1]].append(ci)
                        break
                else:
                    ws[j] = ci
                    j += 1
                    if val[o] == -1:
                        while i < n:
                            ws[j] = ws[i]
                            j += 1
                            i += 1
                        del ws[j:]
                        return ci
                    self.set(o, ci)
            del ws[j:]
        return -1

    def back(self, size):
        val, trail = self.val, self.trail
        while len(trail) > size:
            x = trail.pop()
            val[x] = 0
            val[x ^ 1] = 0
        self.qhead = size

    def probe(self, x):
        """The literals that follow from x by propagation, or None when x fails."""
        base = len(self.trail)
        self.set(x, ASSUMED)
        bad = self.propagate() >= 0
        out = None if bad else self.trail[base + 1:]
        self.back(base)
        return out

    def fact(self, x):
        """x is true in every model: set it at the root for good."""
        assert len(self.trail) == self.root
        if self.val[x] == -1:
            self.ok = False
            return
        if self.val[x] == 0:
            self.set(x, AT_ROOT)
            if self.propagate() >= 0:
                self.ok = False
        self.root = len(self.trail)

    def causes(self, start):
        """The assumed literals that the false literals `start` go back to."""
        seen, out, stack = set(), [], list(start)
        while stack:
            v = stack.pop() >> 1
            if v in seen or self.pos[v] < self.root:
                continue
            seen.add(v)
            r = self.reason[v]
            if r == ASSUMED:
                out.append(self.trail[self.pos[v]])
            else:
                stack.extend(y for y in self.cls[r] if y >> 1 != v)
        return out

    def demand(self, order):
        """Set the literals of `order` false one after the other.  Returns the first clause "at
        least one of these" that shows, as a list of literals of `order`, or None.  It shows when
        propagation fails, or when it sets a literal of `order` true: the ones set false so far
        then leave that one as the last."""
        base = len(self.trail)
        inorder = set(order)
        found = None
        for b in order:
            v = self.val[b]
            if v == -1:
                continue
            if v == 1:
                continue                         # true at the root, or its own negation is in the list
            mark = len(self.trail)
            self.set(b ^ 1, ASSUMED)
            ci = self.propagate()
            if ci >= 0:
                found = [x ^ 1 for x in self.causes(self.cls[ci])]
                break
            for t in self.trail[mark + 1:]:
                if t in inorder:                 # the ones already false force this one true
                    r = self.reason[t >> 1]
                    found = [x ^ 1 for x in self.causes(y for y in self.cls[r] if y != t)] + [t]
                    break
            if found:
                break
        self.back(base)
        return found


class Limit(Exception):
    pass


def analyse(nv, clauses, seconds, say=lambda *_: None):
    """Steps 1 to 4.  Returns a dict: status, counts, and for a contradiction the facts and the
    picked groups (lists of DIMACS literals)."""
    t0 = time.time()
    res = {"vars": nv, "clauses": len(clauses), "status": "none", "where": ""}

    def check(where):
        if time.time() - t0 > seconds:
            res["where"] = where
            raise Limit()

    p = None
    facts = []                                   # failed literals, in the order they were found
    try:
        p = Prop(nv, clauses, lambda: check("loading"))
        res["root_units"] = p.root
        if not p.ok:
            res["status"] = "root-conflict"
            return res
        # 1 and 2: every open literal set once; rounds until no literal fails any more
        imp = {}
        for rounds in range(1, 6):
            changed = False
            imp = {}
            for x in range(2, 2 * nv + 2):
                if p.val[x]:
                    continue
                check("probing")                 # before every probe: a skipped literal costs nothing
                out = p.probe(x)
                if out is None:
                    facts.append(x ^ 1)
                    p.fact(x ^ 1)
                    changed = True
                    if not p.ok:
                        res.update(status="root-conflict", failed=len(facts), facts=[lit(f) for f in facts])
                        return res
                else:
                    imp[x] = out
            res["rounds"] = rounds
            if not changed:
                break
        res["failed"] = len(facts)
        excl = {x: set() for x in imp if p.val[x] == 0}   # x excludes y: one set true sets the other false
        for x, out in imp.items():
            if x not in excl:
                continue
            for y in out:
                b = y ^ 1
                if b in excl and p.val[b] == 0:
                    excl[x].add(b)
                    excl[b].add(x)
        imp = None
        res["exclusions"] = sum(len(s) for s in excl.values()) // 2
        say(f"probed: {len(facts)} failed literals, {res['exclusions']} exclusions, {time.time() - t0:.0f} s")
        # 3: groups.  For a literal a: first all it excludes, set false in any order (no clause
        # shows: nothing to find near a).  Then sets of literals that exclude each other two by two
        # (cliques), a first, grown greedily and so that each new one holds literals no group of a
        # has yet; the clause that shows inside such a set is a group.
        groups = {}
        member = {}                              # literal -> the groups it is in
        demands = 0

        def record(d):
            key = frozenset(d)
            if key not in groups:
                groups[key] = sorted(d)
                for x in d:
                    member.setdefault(x, []).append(key)

        for n, a in enumerate(sorted(excl)):
            nb = excl[a]
            if not nb or len(nb) > MAX_NEIGHBOURS or p.val[a]:
                continue
            check("groups")                      # for every literal that is looked at
            covered = set()
            for g in member.get(a, ()):
                covered |= g
            if not nb - covered:
                continue
            d = p.demand([a] + sorted(nb))
            demands += 1
            if d is None:
                continue
            for _ in range(PASSES):
                unc = nb - covered
                if not unc:
                    break
                score = sorted(nb, key=lambda v: (-len(excl[v] & unc), -len(excl[v] & nb), v not in unc, v))
                clique = [a]
                for v in sorted(unc, key=lambda v: (-len(excl[v] & unc), v))[:1] + score:
                    if v not in clique and all(v in excl[u] for u in clique):
                        clique.append(v)
                d = p.demand(clique)
                demands += 1
                if d is not None and len(d) >= 2:
                    record(d)
                    covered |= set(d)
                covered |= set(clique)
        res["demands"] = demands
        res["groups"] = len(groups)
        res["largest_group"] = max((len(g) for g in groups.values()), default=0)
        say(f"groups: {len(groups)}, {time.time() - t0:.0f} s")
        # 4: even and odd.  A group "exactly one of l1..lk" says: the variables add up to an odd
        # number when the count of negated literals is even, to an even number otherwise.
        glist = list(groups.values())
        pivots = {}                              # highest variable -> (variables, parity, picked)
        picked = None
        for gi, g in enumerate(glist):
            row = 0
            for x in g:
                row ^= 1 << (x >> 1)
            par = (1 + sum(x & 1 for x in g)) & 1
            comb = 1 << gi
            while row:
                h = row.bit_length() - 1
                if h not in pivots:
                    pivots[h] = (row, par, comb)
                    break
                r2, p2, c2 = pivots[h]
                row ^= r2
                par ^= p2
                comb ^= c2
            else:
                if par:
                    picked = [glist[i] for i in range(len(glist)) if comb >> i & 1]
                    break
        if picked is not None:
            res["status"] = "refuted"
            res["picked"] = len(picked)
            res["picked_sizes"] = f"{min(map(len, picked))}-{max(map(len, picked))}"
            res["facts"] = [lit(f) for f in facts]
            res["picked_groups"] = [[lit(x) for x in g] for g in picked]
    except Limit:
        res["status"] = "limit"
    finally:
        res["seconds"] = round(time.time() - t0, 1)
        res["work"] = p.work if p else 0
    return res


def pb(lits):
    return " ".join(f"1 {'~' if l < 0 else ''}x{abs(l)}" for l in lits)


def write_proof(path, nclauses, facts, groups, leave_out=None):
    """The proof of step 5; with `leave_out` the group of that index is left out of both sums (a
    copy that VeriPB has to reject)."""
    lines = ["pseudo-Boolean proof version 3.0"]
    nid = [nclauses]

    def step(s):
        lines.append(s)
        nid[0] += 1
        return nid[0]

    for f in facts:
        step(f"rup {pb([f])} >= 1 ;")
    if groups is None:                           # failed literals alone
        lines += ["rup >= 1 ;", "output NONE ;", "conclusion UNSAT ;", "end pseudo-Boolean proof ;"]
    else:
        alo, amo = [], []
        for g in groups:
            alo.append(step(f"rup {pb(g)} >= 1 ;"))
            pair = {}
            for i, j in itertools.combinations(range(len(g)), 2):
                pair[i, j] = step(f"rup {pb([-g[i], -g[j]])} >= 1 ;")
            cur = pair[0, 1]
            for i in range(2, len(g)):           # at most one of the first i + 1, from the first i
                cur = step(f"pol {cur} {i - 1} * " + " ".join(f"{pair[j, i]} +" for j in range(i)) + f" {i} d ;")
            amo.append(cur)
        keep = [k for k in range(len(groups)) if k != leave_out]
        lower = step("pol " + " ".join(f"{alo[k]}" + (" +" if n else "") for n, k in enumerate(keep)) + " 2 d ;")
        upper = step("pol " + " ".join(f"{amo[k]}" + (" +" if n else "") for n, k in enumerate(keep)) + " 2 d ;")
        step(f"pol {lower} {upper} + ;")
        lines += ["rup >= 1 ;", "output NONE ;", "conclusion UNSAT ;", "end pseudo-Boolean proof ;"]
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")
    return len(lines)


def veripb_ok(veripb, cnf, proof):
    r = subprocess.run([veripb, cnf, proof], capture_output=True, text=True)
    return r.returncode == 0 and "s VERIFIED UNSATISFIABLE" in r.stdout


def run(path, out, veripb, seconds, proof=True, quiet=False):
    """Analyse one formula and, for a contradiction, write and check the proof.  Returns (the
    result dict, exit code)."""
    nv, clauses = read_cnf(path)
    res = analyse(nv, clauses, seconds, say=(lambda *_: None) if quiet else lambda s: print("c " + s, flush=True))
    code = 0
    plain = path
    if proof and res["status"] in ("refuted", "root-conflict") and "facts" in res:
        os.makedirs(out, exist_ok=True)
        name = os.path.basename(path).split(".cnf")[0]
        if path.endswith(".xz"):                 # VeriPB reads a plain file
            plain = os.path.join(out, name + ".cnf")
            write_cnf(plain, nv, clauses)
        good = os.path.join(out, name + ".pbp")
        groups = res.get("picked_groups")
        res["proof_lines"] = write_proof(good, len(clauses), res["facts"], groups)
        t = time.time()
        res["veripb"] = "accepted" if veripb_ok(veripb, plain, good) else "REJECTED"
        res["veripb_seconds"] = round(time.time() - t, 1)
        if res["veripb"] != "accepted":
            code = 1
        if groups:
            bad = os.path.join(out, name + ".tampered.pbp")
            write_proof(bad, len(clauses), res["facts"], groups, leave_out=len(groups) - 1)
            res["tampered"] = "ACCEPTED" if veripb_ok(veripb, plain, bad) else "rejected"
            if res["tampered"] != "rejected":
                code = 1
    keys = ["status", "where", "vars", "clauses", "root_units", "rounds", "failed", "exclusions", "demands",
            "groups", "largest_group", "picked", "picked_sizes", "proof_lines", "veripb", "tampered",
            "seconds", "veripb_seconds", "work"]
    line = "c pairparity " + " ".join(f"{k}={res[k]}" for k in keys if res.get(k) not in (None, ""))
    if not quiet:
        print(line, flush=True)
    res["line"] = line
    return res, code


def read_dump(path, nv):
    """What tools/pair-parity wrote with --dump: line 1 "facts" and the failed literals in the
    order found, then a line "group l1 l2 ..." for every picked group.  Returns (facts, groups);
    groups is None when there is no group line (failed literals alone refute the formula)."""
    def lits(tokens):
        out = [int(t) for t in tokens]
        if any(l == 0 or abs(l) > nv for l in out):
            raise SystemExit(f"{path}: a literal that is not a variable of the formula")
        return out

    with open(path) as f:
        first = f.readline().split()
        if not first or first[0] != "facts":
            raise SystemExit(f"{path}: not a dump (the first line has to start with 'facts')")
        facts, groups = lits(first[1:]), []
        for line in f:
            t = line.split()
            if not t:
                continue
            if t[0] != "group" or len(t) < 3:
                raise SystemExit(f"{path}: not a dump (a line that is no group of two or more)")
            groups.append(lits(t[1:]))
    return facts, groups or None


def check(path, dump, out, veripb):
    """Step 5 for a dump: write the proof, and the tampered copy when there are groups, and have
    VeriPB check both.  Returns the exit code: 0 only when the proof is accepted and the tampered
    copy is rejected."""
    nv, clauses = read_cnf(path)
    facts, groups = read_dump(dump, nv)
    os.makedirs(out, exist_ok=True)
    name = os.path.basename(path).split(".cnf")[0]
    plain = path
    if path.endswith(".xz"):                     # VeriPB reads a plain file
        plain = os.path.join(out, name + ".cnf")
        write_cnf(plain, nv, clauses)
    good = os.path.join(out, name + ".pbp")
    res = {"proof_lines": write_proof(good, len(clauses), facts, groups)}
    res["veripb"] = "accepted" if veripb_ok(veripb, plain, good) else "REJECTED"
    code = 0 if res["veripb"] == "accepted" else 1
    if groups:
        bad = os.path.join(out, name + ".tampered.pbp")
        write_proof(bad, len(clauses), facts, groups, leave_out=len(groups) - 1)
        res["tampered"] = "ACCEPTED" if veripb_ok(veripb, plain, bad) else "rejected"
        if res["tampered"] != "rejected":
            code = 1
    print("c pairparity-check " + " ".join(f"{k}={res[k]}" for k in ("veripb", "tampered", "proof_lines") if k in res),
          flush=True)
    return code


def shuffled(nv, clauses, seed):
    """The same formula in another dress: variables renamed, about a third of them flipped,
    clauses and the literals inside them in another order."""
    rng = random.Random(seed)
    perm = list(range(1, nv + 1))
    rng.shuffle(perm)
    sign = [rng.choice((1, 1, -1)) for _ in range(nv)]
    out = []
    for c in clauses:
        d = [(perm[abs(l) - 1]) * sign[abs(l) - 1] * (1 if l > 0 else -1) for l in c]
        rng.shuffle(d)
        out.append(d)
    rng.shuffle(out)
    return nv, out


def toy(kind, n):
    """A perfect matching on n points where every two may pair: a variable for every two points,
    and every point in exactly one pair.  No model when n is odd.  `direct` writes "at most one"
    as one clause for every two variables, `counter` with helper variables (a sequential counter),
    so that the "not both" clauses are nowhere in the file."""
    var = {}
    for i, j in itertools.combinations(range(n), 2):
        var[i, j] = len(var) + 1
    nv = len(var)
    clauses = []
    for i in range(n):
        star = [var[min(i, j), max(i, j)] for j in range(n) if j != i]
        clauses.append(list(star))
        if kind == "direct":
            clauses += [[-a, -b] for a, b in itertools.combinations(star, 2)]
        elif len(star) > 1:                      # one possible pair: its clause is all there is to say
            s = list(range(nv + 1, nv + len(star)))          # s[k]: one of the first k + 1 is true
            nv += len(star) - 1
            for k in range(len(star) - 1):
                clauses.append([-star[k], s[k]])
                if k:
                    clauses.append([-s[k - 1], s[k]])
                    clauses.append([-star[k], -s[k - 1]])
            clauses.append([-star[-1], -s[-1]])
    return nv, clauses


def selftest(veripb):
    import tempfile
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import oddball_read as o
    fails = 0
    cases = []
    for kind in ("direct", "counter"):
        # three points: every pair fails as a literal by itself, so the facts alone refute it
        for n, want in ((3, "root-conflict"), (5, "refuted"), (7, "refuted"), (9, "refuted"), (4, "none"), (6, "none")):
            cases.append((f"matching {kind} {n}", toy(kind, n), want))
    # the weighing puzzle with forced rows and an odd weighing (3 and 5 balls on the scale in it)
    cases.append(("weighing toy 6 balls 3 weighings, forced rows", o.toy_clauses(6, 3, ttf=True), "root-conflict"))
    cases.append(("weighing toy 8 balls 3 weighings, forced rows", o.toy_clauses(8, 3, ttf=True), "refuted"))
    with tempfile.TemporaryDirectory(prefix="pair-parity-") as d:
        for name, (nv, cls), want in cases:
            got = []
            for seed in range(6):                # 0: as written; 1 to 5: five other dresses
                nv2, cls2 = (nv, cls) if seed == 0 else shuffled(nv, cls, seed)
                path = os.path.join(d, "t.cnf")
                write_cnf(path, nv2, cls2)
                res, code = run(path, d, veripb, 120, quiet=True)
                ok = res["status"] == want and code == 0
                if want != "none":
                    ok = ok and res.get("veripb") == "accepted" and res.get("tampered", "rejected") == "rejected"
                fails += not ok
                got.append(res["status"] + ("" if want == "none" else "/" + str(res.get("veripb"))) + ("" if ok else " <-- wrong"))
            print(f"  {name}: wanted {want}; as written and in five other dresses: {', '.join(sorted(set(got)))}")
    print("selftest:", "FAILED" if fails else "ok")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("file")
    r.add_argument("--out", default=".")
    r.add_argument("--veripb", default=DEFAULT_VERIPB)
    r.add_argument("--seconds", type=float, default=3600)
    r.add_argument("--no-proof", action="store_true")
    c = sub.add_parser("check")
    c.add_argument("file")
    c.add_argument("dump")
    c.add_argument("--out", default=".")
    c.add_argument("--veripb", default=DEFAULT_VERIPB)
    s = sub.add_parser("shuffle")
    s.add_argument("file")
    s.add_argument("out")
    s.add_argument("--seed", type=int, default=1)
    t = sub.add_parser("toy")
    t.add_argument("kind", choices=("direct", "counter"))
    t.add_argument("n", type=int)
    t.add_argument("out")
    st = sub.add_parser("selftest")
    st.add_argument("--veripb", default=DEFAULT_VERIPB)
    a = ap.parse_args()
    if a.cmd == "run":
        _, code = run(a.file, a.out, a.veripb, a.seconds, proof=not a.no_proof)
        sys.exit(code)
    if a.cmd == "check":
        sys.exit(check(a.file, a.dump, a.out, a.veripb))
    if a.cmd == "shuffle":
        nv, cls = read_cnf(a.file)
        write_cnf(a.out, *shuffled(nv, cls, a.seed))
    elif a.cmd == "toy":
        write_cnf(a.out, *toy(a.kind, a.n))
    else:
        sys.exit(selftest(a.veripb))


if __name__ == "__main__":
    main()
