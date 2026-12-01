#!/usr/bin/env python3
"""A Karatsuba multiplier against a plain one, small enough to work on by hand
(bead SAT-playground-skz.28).

The `lec_mult_*` formulas of the 2024 track compare two multipliers.  One of
the four designs is Karatsuba's: split both numbers into a high and a low
half, x = a*2^h + b and y = c*2^h + d, and multiply three times instead of
four:

    x*y = ac*2^(2h) + ((a+b)*(c+d) - ac - bd)*2^h + bd

This tool builds the same circuit the generator of those formulas builds
(Transalg, SemanticLibrary.cpp: KaratsubaMultiply, WallaceMultiply,
ColumnMultiply, SimpleSum, sub), as an and-inverter graph, keeps the names of
every word and every adder cell, and uses them for four things:

  gen N M OUT.cnf [--other column|wallace|dadda]
      a check "Karatsuba N x M against the other design", in the form of the
      competition's files (and gates, one xor a compared bit, one long clause)
  read FILE.cnf N M
      a real file: simulate it beside this tool's circuit on the same inputs
      and say which words of the Karatsuba tree the file holds as signals
  emulate N M [--minimal]
      the linear argument of the arithmetic pass, done with linear algebra
      over the named cells: does "both outputs are the same number" follow
      from the cells' equations, and which extra facts does it need
  lemma KIND N M OUT.cnf
      a missing fact as a question to a solver (mid: the middle product of
      the top split against the four products of the halves, over the
      check's inputs; word: Karatsuba N x M against the column design)
  proof N M OUT_DIR [--other ...]
      a VeriPB proof of the whole check for this tool's own circuit, checked,
      and a tampered copy that must be rejected
  realproof FILE.cnf N M OUT_DIR [--other ...] [--first DESIGN]
      the same proof for a real file: this tool's circuit is laid over the
      file's signals (each matched by its exact function of its cell's
      inputs) and every step is written over the file's variables.  With
      --first the file compares two plain designs and has no Karatsuba side.
  selftest

The proof has four kinds of step.  (1) Every adder cell says "inputs = sum +
2 carry".  (2) For every split, the product fact: the bits of (a+b) times the
bits of (c+d), added up with their weights, are the four products ac, ad, bc,
bd; it comes from "word(a+b) = word(a) + word(b)" multiplied by one bit of
the other factor at a time (a case split on that bit).  (3) The generator
subtracts by adding a complement and dropping the carry, so each subtraction
leaves "result = difference + 2^m (two dropped carries - 1)"; the difference
is known to lie in 0 .. 2^m - 1, so the bracket is zero (weaken, divide).
(4) Both results are then the same weighted sum of products of input bits,
and the bits are equal one by one from the top.

Literals are 2*node + sign; node 0 is the constant false (0 false, 1 true).
"""
from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERIPB = ROOT / "tools" / "checkers" / "VeriPB" / "target" / "release" / "veripb"
F, T = 0, 1
P = (1 << 61) - 1
# A fault for the tests of the solver's Karatsuba step (`gen --fault`): while
# the Karatsuba side is built, ("drop", k) makes its k-th small product false,
# ("dup", k) makes it a copy of the product before it, ("invert", k) turns the
# second bit of its k-th sum of halves round.  None: no fault.
FAULT = None
COUNT = {"prod": 0, "sum": 0}


class Net:
    """And-inverter graph with constant folding and one node a function of two literals."""

    def __init__(self):
        self.ands = [None]
        self.inputs = []
        self.table = {}
        self.cells = []      # {'ins': [lits], 's': lit, 'c': lit or ('k', id), 'tag': str}
        self.fresh = []      # dropped carries: ('k', id) -> the cell's inputs
        self.products = {}   # (lit, lit) -> and literal, for the partial products made as gates

    def inp(self):
        self.ands.append(None)
        self.inputs.append(len(self.ands) - 1)
        return 2 * (len(self.ands) - 1)

    def and_(self, a, b):
        if a == F or b == F:
            return F
        if a == T:
            return b
        if b == T:
            return a
        if a == b:
            return a
        if a == b ^ 1:
            return F
        key = (a, b) if a < b else (b, a)
        if key in self.table:
            return self.table[key]
        self.ands.append(key)
        self.table[key] = 2 * (len(self.ands) - 1)
        return self.table[key]

    def or_(self, a, b):
        return self.and_(a ^ 1, b ^ 1) ^ 1

    def xor_(self, a, b):
        if a == F:
            return b
        if a == T:
            return b ^ 1
        if b == F:
            return a
        if b == T:
            return a ^ 1
        if a == b:
            return F
        if a == b ^ 1:
            return T
        return self.and_(self.and_(a, b ^ 1) ^ 1, self.and_(a ^ 1, b) ^ 1) ^ 1

    def xor3(self, a, b, c):
        return self.xor_(self.xor_(a, b), c)

    def maj(self, a, b, c):
        ins = sorted([a, b, c])
        if ins[0] == F:
            return self.and_(ins[1], ins[2])
        if ins[0] == T:
            return self.or_(ins[1], ins[2])
        if ins[1] == T:
            return self.or_(ins[0], ins[2])
        return self.or_(self.and_(a, b), self.and_(c, self.or_(a, b)))

    # ---- adder cells -------------------------------------------------
    def dropped(self, ins, tag):
        """The carry of a cell whose carry no gate computes: a literal when it
        folds, a fresh name otherwise."""
        ins = [l for l in ins if l != F]
        ones = sum(1 for l in ins if l == T)
        rest = [l for l in ins if l != T]
        if ones + len(rest) <= 1:
            return F
        if ones >= 2:
            return T
        if ones == 1 and len(rest) == 1:
            return rest[0]
        k = ("k", len(self.fresh))
        self.fresh.append((k, list(ins), tag))
        return k

    def cell(self, ins, s, c, tag):
        self.cells.append({"ins": list(ins), "s": s, "c": c, "tag": tag})

    def prod(self, lu, lv):
        if FAULT is not None and FAULT[0] in ("drop", "dup"):
            COUNT["prod"] += 1
            if COUNT["prod"] == FAULT[1]:
                return F if FAULT[0] == "drop" else COUNT.get("last", F)
        z = self.and_(lu, lv)
        COUNT["last"] = z
        if z > T:
            key = (lu, lv) if lu < lv else (lv, lu)
            self.products[key] = z
        return z

    # ---- simulation --------------------------------------------------
    def simulate(self, invals, width):
        mask = (1 << width) - 1
        val = [0] * len(self.ands)
        for n, v in zip(self.inputs, invals):
            val[n] = v
        for n in range(1, len(self.ands)):
            g = self.ands[n]
            if g is not None:
                a, b = g
                va = val[a >> 1] ^ (mask if a & 1 else 0)
                vb = val[b >> 1] ^ (mask if b & 1 else 0)
                val[n] = va & vb
        return val, mask


def lv(val, mask, l):
    return val[l >> 1] ^ (mask if l & 1 else 0)


def strip(bits):
    bits = list(bits)
    while bits and bits[-1] == F:
        bits.pop()
    return bits or [F]


def simple_sum(net, x, y, bit_size=None, tag="sum"):
    """SimpleSum of the generator: a ripple adder, the longer word first; the
    result has one more bit than the longer word unless bit_size cuts it.
    Returns (bits, top) where top is the carry out of the last cell when the
    result is cut (a literal or a fresh name), else None."""
    if len(x) < len(y):
        x, y = y, x
    xs, ys = len(x), len(y)
    rs = min(bit_size if bit_size is not None else 10 ** 9, xs + 1)
    res = [F] * rs
    carry = [F] * max(rs - 1, 0)
    top = None

    def step(i, ins, s):
        nonlocal top
        if i < rs - 1:
            if len(ins) == 3:
                carry[i] = net.maj(*ins)
            else:
                carry[i] = net.and_(*ins)
            net.cell(ins, s, carry[i], tag)
        else:
            top = net.dropped(ins, tag)
            net.cell(ins, s, top, tag)

    res[0] = net.xor_(x[0], y[0])
    step(0, [x[0], y[0]], res[0])
    for i in range(1, min(rs, ys)):
        res[i] = net.xor3(x[i], y[i], carry[i - 1])
        step(i, [x[i], y[i], carry[i - 1]], res[i])
    for i in range(min(rs, ys), min(rs, xs)):
        res[i] = net.xor_(x[i], carry[i - 1])
        step(i, [x[i], carry[i - 1]], res[i])
    if rs > xs:
        res[xs] = carry[xs - 1]
    return strip(res), top


def sub(net, x, y, tag="sub"):
    """x - y as the generator writes it: x + (not y + 1), every sum cut to the
    size of x.  Returns (bits, info)."""
    xs, ys = len(x), len(y)
    assert xs >= ys, "sub: the first word is the shorter one"
    y_inv = [y[i] ^ 1 for i in range(ys)] + [T] * (xs - ys)
    if xs == 1:
        t = [net.xor_(y_inv[0], T)]
        k2 = net.dropped([y_inv[0], T], tag)
        net.cell([y_inv[0], T], t[0], k2, tag + ".neg")
        r = [net.xor_(x[0], t[0])]
        k1 = net.dropped([x[0], t[0]], tag)
        net.cell([x[0], t[0]], r[0], k1, tag + ".add")
    else:
        t, k2 = simple_sum(net, y_inv, [T], xs, tag + ".neg")
        r, k1 = simple_sum(net, x, t, xs, tag + ".add")
    return r, {"t": t, "k_neg": k2, "k_add": k1, "m": xs, "x": list(x), "y": list(y), "r": r}


def column(net, x, y, tag="col"):
    xs, ys = len(x), len(y)
    mm = [[net.prod(x[j], y[i]) for j in range(xs)] for i in range(ys)]
    size = xs + ys
    mult = [F] * size
    for j in range(xs):
        mult[j] = mm[0][j]
    for i in range(1, ys):
        c = net.and_(mult[i], mm[i][0])
        s = net.xor_(mult[i], mm[i][0])
        net.cell([mult[i], mm[i][0]], s, c, tag)
        mult[i] = s
        for j in range(i + 1, xs + i):
            nc = net.maj(mult[j], mm[i][j - i], c)
            s = net.xor3(mult[j], mm[i][j - i], c)
            net.cell([mult[j], mm[i][j - i], c], s, nc, tag)
            mult[j] = s
            c = nc
        mult[xs + i] = c
    return strip(mult)


def wallace(net, x, y, tag="wal"):
    xs, ys = len(x), len(y)
    size = xs + ys
    rows = []
    for i in range(ys):
        row = [F] * size
        for j in range(xs):
            row[i + j] = net.prod(x[j], y[i])
        rows.append(row)
    while len(rows) > 2:
        new = []
        for i in range(0, len(rows) - 2, 3):
            r1 = [F] * size
            r2 = [F] * size
            for j in range(size):
                ins = [rows[i][j], rows[i + 1][j], rows[i + 2][j]]
                cur = net.xor3(*ins)
                r1[j] = cur
                if j != size - 1:
                    nxt = net.maj(*ins)
                    r2[j + 1] = nxt
                else:
                    nxt = net.dropped(ins, tag)
                net.cell(ins, cur, nxt, tag)
            new.append(r1)
            new.append(r2)
        for i in range(len(rows) % 3):
            new.append(rows[len(rows) - i - 1])
        rows = new
    if len(rows) == 2:
        out = [F] * size
        c = F
        for i in range(size):
            ins = [c, rows[0][i], rows[1][i]]
            out[i] = net.xor3(*ins)
            if i != size - 1:
                nc = net.maj(*ins)
            else:
                nc = net.dropped(ins, tag)
            net.cell(ins, out[i], nc, tag)
            c = nc
        rows = [out]
    return strip(rows[0])


def dadda(net, x, y, tag="dad"):
    """DaddaMultiply of the generator: columns of products, reduced in stages
    to heights 2, 3, 4, 6, 9, ... from the last pushed bits, then one ripple."""
    xs, ys = len(x), len(y)
    size = xs + ys
    cols = [[] for _ in range(size)]
    for i in range(ys):
        for j in range(xs):
            cols[i + j].append(net.prod(x[j], y[i]))
    ds = [2]
    while (ds[-1] * 3) // 2 < min(xs, ys):
        ds.append((ds[-1] * 3) // 2)
    while ds:
        lim = ds.pop()
        for i in range(size):
            while len(cols[i]) > lim:
                k = 2 if len(cols[i]) == lim + 1 else 3
                ins = [cols[i].pop() for _ in range(k)]
                sbit = net.xor_(ins[0], ins[1]) if k == 2 else net.xor3(ins[0], ins[1], ins[2])
                if i + 1 < size:
                    cbit = net.and_(ins[0], ins[1]) if k == 2 else net.maj(*ins)
                    cols[i + 1].append(cbit)
                else:
                    cbit = net.dropped(ins, tag)
                net.cell(ins, sbit, cbit, tag)
                cols[i].append(sbit)
    out = [F] * size
    cy = F
    for i in range(size):
        ins = [cy] + cols[i][:2]
        assert len(cols[i]) <= 2
        if len(cols[i]) == 0:
            out[i] = cy
            cy = F
            continue
        out[i] = net.xor_(ins[0], ins[1]) if len(ins) == 2 else net.xor3(*ins)
        if i + 1 < size:
            nc = net.and_(ins[0], ins[1]) if len(ins) == 2 else net.maj(*ins)
        else:
            nc = net.dropped(ins, tag)
        net.cell(ins, out[i], nc, tag)
        cy = nc
    return strip(out)


def karatsuba(net, x, y, path="K", out_bits=None):
    """KaratsubaMultiply of the generator.  Returns the node of the tree."""
    if len(x) <= 3 and len(y) <= 3:
        r = wallace(net, x, y, path + ".wal")
        return {"kind": "base", "path": path, "X": list(x), "Y": list(y), "R": r}
    n = max(len(x), len(y))
    size = 2 * n if out_bits is None else min(2 * n, out_bits)
    h = n // 2
    a = [x[i] if i < len(x) else F for i in range(h, n)]
    b = [x[i] if i < len(x) else F for i in range(h)]
    c = [y[i] if i < len(y) else F for i in range(h, n)]
    d = [y[i] if i < len(y) else F for i in range(h)]
    ac = karatsuba(net, a, c, path + ".ac")
    bd = karatsuba(net, b, d, path + ".bd")
    s_ab, _ = simple_sum(net, a, b, None, path + ".sAB")
    if FAULT is not None and FAULT[0] == "invert":
        COUNT["sum"] += 1
        if COUNT["sum"] == FAULT[1] and len(s_ab) > 1:
            s_ab = [s_ab[0], s_ab[1] ^ 1] + s_ab[2:]
    s_cd, _ = simple_sum(net, c, d, None, path + ".sCD")
    abcd = karatsuba(net, s_ab, s_cd, path + ".mid")
    r1, sub1 = sub(net, abcd["R"], ac["R"], path + ".sub1")
    pt, sub2 = sub(net, r1, bd["R"], path + ".sub2")
    mult = [F] * size
    cy = F
    k_top = None
    for i in range(size):
        b1 = bd["R"][i] if i < len(bd["R"]) else F
        b2 = pt[i - h] if h <= i < len(pt) + h else F
        b3 = ac["R"][i - 2 * h] if 2 * h <= i < len(ac["R"]) + 2 * h else F
        if i < 2 * h:
            assert b3 == F
            ins = [b1, b2, cy]
        else:
            assert b1 == F, "the low product is wider than two halves"
            ins = [b2, b3, cy]
        mult[i] = net.xor3(*ins)
        if i != size - 1:
            nc = net.maj(*ins)
        else:
            nc = net.dropped(ins, path + ".final")
            k_top = nc
        net.cell(ins, mult[i], nc, path + ".final")
        cy = nc
    # bits of the three terms above the result's width (none unless the result is cut): (weight above the width, bit)
    unread = [(i - size, l) for i, l in enumerate(bd["R"]) if i >= size and l != F]
    unread += [(i + h - size, l) for i, l in enumerate(pt) if i + h >= size and l != F]
    unread += [(i + 2 * h - size, l) for i, l in enumerate(ac["R"]) if i + 2 * h >= size and l != F]
    assert out_bits is not None or not unread, "a term is cut by the result's width"
    return {"kind": "inner", "path": path, "X": list(x), "Y": list(y), "R": strip(mult), "h": h, "n": n,
            "a": a, "b": b, "c": c, "d": d, "sAB": s_ab, "sCD": s_cd, "ac": ac, "bd": bd, "mid": abcd,
            "sub1": sub1, "sub2": sub2, "pt": pt, "r1": r1, "k_top": k_top, "size": size, "unread": unread}


def nodes_of(node):
    out = []
    if node["kind"] == "inner":
        for ch in ("ac", "bd", "mid"):
            out += nodes_of(node[ch])
    out.append(node)
    return out


def build(n, m, other="column", cut=False, fault=None):
    """Karatsuba n x m against the other design over the same inputs."""
    net = Net()
    x = [net.inp() for _ in range(n)]
    y = [net.inp() for _ in range(m)]
    design = {"column": column, "wallace": wallace, "dadda": dadda}[other]
    ref = design(net, x, y) if n >= m else design(net, y, x)
    ob = n + m if cut else None
    global FAULT
    FAULT, held = fault, FAULT
    COUNT.update(prod=0, sum=0)
    try:
        tree = karatsuba(net, x, y, "K", ob) if n >= m else karatsuba(net, y, x, "K", ob)
    finally:
        FAULT = held
    return net, x, y, tree, ref


def renumber(nv, clauses, seed):
    """The same formula with its variables renamed and its clauses and
    literals in another order."""
    R = random.Random(seed)
    perm = list(range(1, nv + 1))
    R.shuffle(perm)
    out = []
    for c in clauses:
        d = [(perm[abs(l) - 1] if l > 0 else -perm[abs(l) - 1]) for l in c]
        R.shuffle(d)
        out.append(d)
    R.shuffle(out)
    return out


def change_gate(net, clauses, seed, keep):
    """One and gate of the given nodes with one input turned round."""
    R = random.Random(seed)
    gates = sorted(n for n in keep if net.ands[n] is not None)
    n = R.choice(gates)
    a = dimacs(net.ands[n][0])
    out = []
    for c in clauses:
        if n in map(abs, c) and set(map(abs, c)) <= {n, abs(dimacs(net.ands[n][0])), abs(dimacs(net.ands[n][1]))}:
            c = [(-l if abs(l) == abs(a) else l) for l in c]
        out.append(c)
    return out


# ---- CNF ---------------------------------------------------------------
def dimacs(l):
    assert l > T, "a constant literal in a clause"
    return -(l >> 1) if l & 1 else (l >> 1)


def cnf_of(net, pairs, keep=None, with_meta=False, twin=False):
    """The and gates (all, or those in `keep`) and the compare of the pairs:
    one xor variable a pair and one clause over them.  With with_meta the
    third value is {'and_id': node -> id of its first clause, 'xvars':
    [(pair index, xor variable)]} (clause ids start at 1)."""
    clauses = []
    and_id = {}
    xvars = []
    for n in range(1, len(net.ands)):
        g = net.ands[n]
        if g is None or (keep is not None and n not in keep):
            continue
        a, b = g
        and_id[n] = len(clauses) + 1
        clauses.append([-n, dimacs(a)])
        clauses.append([-n, dimacs(b)])
        clauses.append([n, -dimacs(a), -dimacs(b)])
    nv = len(net.ands) - 1
    top = []
    for w, (p, q) in enumerate(pairs):
        if p == q and twin and p > T and net.ands[p >> 1] is not None:
            # one signal on both sides: the second side gets a gate of its own that repeats
            # it, as the competition's files have (each side makes its own small products)
            nv += 1
            a, b = (dimacs(l) for l in net.ands[p >> 1])
            clauses += [[-nv, a], [-nv, b], [nv, -a, -b]]
            t = nv if not p & 1 else -nv
            nv += 1
            a, b = dimacs(p), t
            clauses += [[-nv, -a, -b], [-nv, a, b], [nv, -a, b], [nv, a, -b]]
            top.append(nv)
            xvars.append((w, nv))
            continue
        if p == q:
            continue
        assert p != q ^ 1, "a compared pair that always differs"
        if p <= T or q <= T:
            # a bit one side lacks: "this bit is not the constant"
            const, other = (p, q) if p <= T else (q, p)
            top.append(dimacs(other) if const == F else -dimacs(other))
            continue
        nv += 1
        a, b = dimacs(p), dimacs(q)
        clauses += [[-nv, -a, -b], [-nv, a, b], [nv, -a, b], [nv, a, -b]]
        top.append(nv)
        xvars.append((w, nv))
    clauses.append(top)
    return nv, clauses, ({"and_id": and_id, "xvars": xvars} if with_meta else False)


def cone(net, lits):
    seen = set()
    stack = [l >> 1 for l in lits if l > T]
    while stack:
        n = stack.pop()
        if n in seen:
            continue
        seen.add(n)
        g = net.ands[n]
        if g is not None:
            stack += [g[0] >> 1, g[1] >> 1]
    return seen


def write_cnf(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def pad_pairs(r1, r2):
    k = max(len(r1), len(r2))
    return [(r1[i] if i < len(r1) else F, r2[i] if i < len(r2) else F) for i in range(k)]


# ---- linear forms --------------------------------------------------------
def order(k):
    if k is None:
        return (-1, 0, 0)
    if k[0] == "p":
        return (0, k[1], k[2])
    if k[0] == "v":
        return (1, k[1], 0)
    return (2, k[1], 0)


def add_to(form, key, c):
    v = form.get(key, 0) + c
    if v:
        form[key] = v
    else:
        form.pop(key, None)


def lit_form(l, c=1, form=None):
    form = {} if form is None else form
    if isinstance(l, tuple):
        add_to(form, l, c)
    elif l == F:
        pass
    elif l == T:
        add_to(form, None, c)
    elif l & 1:
        add_to(form, None, c)
        add_to(form, ("v", l >> 1), -c)
    else:
        add_to(form, ("v", l >> 1), c)
    return form


def prod_form(net, lu, lv, c=1, form=None):
    """c times the product of two literals: a constant, a literal, the and gate
    that computes it, or the name of a product no gate computes."""
    form = {} if form is None else form
    if lu == F or lv == F or lu == lv ^ 1:
        return form
    if lu == T:
        return lit_form(lv, c, form)
    if lv == T or lu == lv:
        return lit_form(lu, c, form)
    key = (lu, lv) if lu < lv else (lv, lu)
    if key in net.table:
        return lit_form(net.table[key], c, form)
    add_to(form, ("p",) + key, c)
    return form


def word_form(bits, c=1, form=None):
    form = {} if form is None else form
    for i, l in enumerate(bits):
        lit_form(l, c << i, form)
    return form


def product_word_form(net, xb, yb, c=1, form=None):
    form = {} if form is None else form
    for i, lu in enumerate(xb):
        for j, lw in enumerate(yb):
            prod_form(net, lu, lw, c << (i + j), form)
    return form


def combine(*parts):
    out = {}
    for form, c in parts:
        for k, v in form.items():
            add_to(out, k, v * c)
    return out


def cell_form(cell):
    f = {}
    for l in cell["ins"]:
        lit_form(l, 1, f)
    lit_form(cell["s"], -1, f)
    lit_form(cell["c"], -2, f)
    return f


class Span:
    """Rows in echelon form over the integers modulo a 61-bit prime."""

    def __init__(self):
        self.basis = {}

    def reduce(self, form):
        row = {k: v % P for k, v in form.items() if v % P}
        while row:
            k = max(row, key=order)
            b = self.basis.get(k)
            if b is None:
                return row
            c = row[k]
            for k2, v2 in b.items():
                nv = (row.get(k2, 0) - c * v2) % P
                if nv:
                    row[k2] = nv
                else:
                    row.pop(k2, None)
        return row

    def add(self, form):
        row = self.reduce(form)
        if not row:
            return False
        k = max(row, key=order)
        inv = pow(row[k], P - 2, P)
        self.basis[k] = {k2: v * inv % P for k2, v in row.items()}
        return True

    def has(self, form):
        return not self.reduce(form)


def value_of(net, val, mask, form, width, fresh_val):
    """The form's value on every simulated pattern (a list of integers)."""
    out = [form.get(None, 0)] * width
    for k, c in form.items():
        if k is None:
            continue
        if k[0] == "v":
            w = val[k[1]]
        elif k[0] == "p":
            w = lv(val, mask, k[1]) & lv(val, mask, k[2])
        else:
            w = fresh_val[k]
        for p in range(width):
            if (w >> p) & 1:
                out[p] += c
    return out


def simulate_all(net, width=256, seed=1):
    R = random.Random(seed)
    invals = [R.getrandbits(width) for _ in net.inputs]
    val, mask = net.simulate(invals, width)
    fresh_val = {}
    for k, ins, _tag in net.fresh:
        vs = [lv(val, mask, l) for l in ins]
        if len(vs) == 2:
            fresh_val[k] = vs[0] & vs[1]
        else:
            fresh_val[k] = (vs[0] & vs[1]) | (vs[2] & (vs[0] | vs[1]))
    return val, mask, fresh_val, invals


# ---- the missing facts ----------------------------------------------------
def star_form(net, node):
    """(*) of an inner node: the product of the two sums of halves, written
    out bit by bit, equals the four products of the halves."""
    f = product_word_form(net, node["sAB"], node["sCD"])
    for xb in (node["a"], node["b"]):
        for yb in (node["c"], node["d"]):
            product_word_form(net, xb, yb, -1, f)
    return f


def sum_identity(xb, yb, sb):
    """word(sb) = word(xb) + word(yb)."""
    return combine((word_form(sb), 1), (word_form(xb), -1), (word_form(yb), -1))


def node_fact(net, node):
    """F_N: the node's result, as a number, is the sum of the products of its
    operands' bits."""
    return combine((word_form(node["R"]), 1), (product_word_form(net, node["X"], node["Y"]), -1))


def nonneg_below(form, m):
    """Every coefficient at least zero, no constant, and the total under 2^m."""
    if form.get(None, 0):
        return False
    if any(v < 0 for v in form.values()):
        return False
    return sum(form.values()) < (1 << m)


def sub_fact(info):
    """k_neg + k_add = 1 for a subtraction that cannot go below zero."""
    f = {}
    lit_form(info["k_neg"], 1, f)
    lit_form(info["k_add"], 1, f)
    add_to(f, None, -1)
    return f


def emulate(n, m, other="column", verbose=True, lemma_filter=None, word_lemmas=()):
    """The pass's argument with the missing facts added one node at a time.
    Returns a dict of what held."""
    net, x, y, tree, ref = build(n, m, other)
    val, mask, fresh_val, _ = simulate_all(net)
    width = 256

    def holds(form):
        return all(v == 0 for v in value_of(net, val, mask, form, width, fresh_val))

    span = Span()
    for c in net.cells:
        f = cell_form(c)
        assert holds(f), ("cell equation false in simulation", c)
        span.add(f)
    report = {"cells": len(net.cells), "fresh": len(net.fresh), "gates": len(net.ands) - 1 - len(net.inputs),
              "nodes": [], "ok": True}
    target = combine((word_form(tree["R"]), 1), (word_form(ref), -1))
    report["target_from_cells_alone"] = span.has(target)
    # the reference side: its top carries (none for the column design)
    ref_fact = combine((word_form(ref), 1), (product_word_form(net, x, y), -1))
    report["reference_fact"] = span.has(ref_fact)
    facts = []   # (label, form) added beyond the cells
    for node in nodes_of(tree):
        entry = {"path": node["path"], "kind": node["kind"], "x": len(node["X"]), "y": len(node["Y"])}
        fn = node_fact(net, node)
        assert holds(fn), ("node fact false in simulation", node["path"])
        if node["path"] in word_lemmas:
            span.add(fn)
            facts.append(("word:" + node["path"], fn))
            entry["by"] = "word lemma (a solver's)"
            report["nodes"].append(entry)
            continue
        if node["kind"] == "base":
            entry["fact"] = span.has(fn)
            entry["by"] = "cells"
        else:
            use_star = lemma_filter is None or node["path"] in lemma_filter
            i_s = sum_identity(node["a"], node["b"], node["sAB"])
            i_t = sum_identity(node["c"], node["d"], node["sCD"])
            entry["sum_identities"] = span.has(i_s) and span.has(i_t)
            st = star_form(net, node)
            assert holds(st)
            entry["star_before"] = span.has(st)
            if use_star:
                span.add(st)
                facts.append(("star:" + node["path"], st))
            # the first subtraction: r1 + 2^m (k_add + k_neg - 1) = mid - ac
            v_mid = product_word_form(net, node["sAB"], node["sCD"])
            v_cross = combine((v_mid, 1), (st, -1))            # the four products
            v_ac = product_word_form(net, node["a"], node["c"])
            v_bd = product_word_form(net, node["b"], node["d"])
            g1 = combine((v_cross, 1), (v_ac, -1))
            s1 = node["sub1"]
            phi1 = combine((word_form(s1["r"]), 1), (sub_fact(s1), 1 << s1["m"]), (g1, -1))
            entry["sub1_identity"] = span.has(phi1)
            entry["sub1_bound"] = nonneg_below(g1, s1["m"])
            f1 = sub_fact(s1)
            assert holds(f1)
            if entry["sub1_identity"] and entry["sub1_bound"]:
                span.add(f1)
                facts.append(("sub1:" + node["path"], f1))
            g2 = combine((g1, 1), (v_bd, -1))
            s2 = node["sub2"]
            phi2 = combine((word_form(s2["r"]), 1), (sub_fact(s2), 1 << s2["m"]), (g2, -1))
            entry["sub2_identity"] = span.has(phi2)
            entry["sub2_bound"] = nonneg_below(g2, s2["m"])
            f2 = sub_fact(s2)
            assert holds(f2)
            if entry["sub2_identity"] and entry["sub2_bound"]:
                span.add(f2)
                facts.append(("sub2:" + node["path"], f2))
            if isinstance(node["k_top"], tuple):
                v_all = product_word_form(net, node["X"], node["Y"])
                phi3 = combine((word_form(node["R"]), 1), (lit_form(node["k_top"]), 1 << node["size"]), (v_all, -1))
                entry["top_identity"] = span.has(phi3)
                entry["top_bound"] = nonneg_below(v_all, node["size"])
                f3 = lit_form(node["k_top"])
                assert holds(f3)
                if entry["top_identity"] and entry["top_bound"]:
                    span.add(f3)
                    facts.append(("top:" + node["path"], f3))
            entry["fact"] = span.has(fn)
            entry["by"] = "cells, the product fact, two borrows" if use_star else "cells only"
        report["nodes"].append(entry)
        if not entry.get("fact", True):
            report["ok"] = False
    report["target"] = span.has(target)
    report["facts"] = facts
    report["net"] = net
    report["tree"] = tree
    report["ref"] = ref
    if verbose:
        inner = [e for e in report["nodes"] if e["kind"] == "inner"]
        base = [e for e in report["nodes"] if e["kind"] == "base"]
        print(f"{n}x{m} against {other}: {report['gates']} and gates, {report['cells']} adder cells, "
              f"{len(inner)} splitting nodes, {len(base)} small multipliers, {report['fresh']} carries no gate computes")
        print(f"  both outputs equal from the cells alone: {report['target_from_cells_alone']}")
        for e in report["nodes"]:
            extra = "" if e["kind"] == "base" else (
                f" sums {e.get('sum_identities')} product-fact-from-cells {e.get('star_before')}"
                f" borrow1 {e.get('sub1_identity')}/{e.get('sub1_bound')} borrow2 {e.get('sub2_identity')}/{e.get('sub2_bound')}"
                + (f" top {e.get('top_identity')}/{e.get('top_bound')}" if "top_identity" in e else ""))
            print(f"  {e['path']:<22} {e['kind']:<5} {e['x']}x{e['y']}: result = product of operands: {e.get('fact', 'given')} ({e['by']}){extra}")
        print(f"  both outputs equal with the added facts: {report['target']} ({len(facts)} facts added)")
    return report


def minimal(n, m, other="column"):
    """Which product facts can be left out: leave each one out in turn."""
    net, x, y, tree, ref = build(n, m, other)
    inner = [nd["path"] for nd in nodes_of(tree) if nd["kind"] == "inner"]
    full = emulate(n, m, other, verbose=False)
    print(f"{n}x{m}: {len(inner)} splitting nodes; all product facts: closes {full['target']}")
    needed = 0
    for pth in inner:
        r = emulate(n, m, other, verbose=False, lemma_filter=set(inner) - {pth})
        if not r["target"]:
            needed += 1
        print(f"  without the fact of {pth}: closes {r['target']}")
    print(f"  needed: {needed} of {len(inner)}")
    top3 = [tree["ac"]["path"], tree["bd"]["path"], tree["mid"]["path"]] if tree["kind"] == "inner" else []
    if top3:
        r = emulate(n, m, other, verbose=False, lemma_filter={tree["path"]}, word_lemmas=set(top3))
        print(f"  with a solver's word lemma for each of the top node's three products and the top product fact only: closes {r['target']}")
        r = emulate(n, m, other, verbose=False, lemma_filter=set(), word_lemmas=set(top3))
        print(f"  the three word lemmas and no product fact: closes {r['target']}")


# ---- lemma questions -------------------------------------------------------
def lemma_mid(n, m):
    """The middle product of the top node against the four products of the
    halves, over the check's own inputs."""
    net = Net()
    x = [net.inp() for _ in range(n)]
    y = [net.inp() for _ in range(m)]
    if n < m:
        x, y = y, x
    nn = max(len(x), len(y))
    h = nn // 2
    a = [x[i] if i < len(x) else F for i in range(h, nn)]
    b = [x[i] if i < len(x) else F for i in range(h)]
    c = [y[i] if i < len(y) else F for i in range(h, nn)]
    d = [y[i] if i < len(y) else F for i in range(h)]
    # the reference: four column products and three sums
    ref = None
    for xb in (a, b):
        for yb in (c, d):
            xb2, yb2 = strip(xb), strip(yb)
            if xb2 == [F] or yb2 == [F]:
                continue
            p = column(net, xb2, yb2) if len(xb2) >= len(yb2) else column(net, yb2, xb2)
            ref = p if ref is None else simple_sum(net, ref, p)[0]
    s_ab, _ = simple_sum(net, a, b)
    s_cd, _ = simple_sum(net, c, d)
    mid = karatsuba(net, s_ab, s_cd, "mid")
    return net, pad_pairs(mid["R"], ref)


def lemma_word(kx, ky, other="column"):
    net, x, y, tree, ref = build(kx, ky, other)
    return net, pad_pairs(tree["R"], ref)


# ---- reading a real file -----------------------------------------------------
def read_cnf(path):
    nv, cls = 0, []
    for line in open(path):
        if line.startswith("p "):
            nv = int(line.split()[2])
            continue
        if not line.strip() or line[0] in "c%":
            continue
        t = [int(v) for v in line.split()]
        if t and t[-1] == 0:
            t.pop()
        cls.append(t)
    return nv, cls


def aig_of_cnf(cls):
    """The and gates of a file written from an and-inverter graph: o -> (a, b)
    in DIMACS literals, in the order they can be evaluated."""
    binp = {}
    for c in cls:
        if len(c) == 2 and c[0] < 0:
            binp.setdefault(-c[0], []).append(c[1])
    ands = {}
    for c in cls:
        if len(c) == 3:
            for o in c:
                if o > 0 and o in binp and len(binp[o]) == 2 and sorted(binp[o]) == sorted(-l for l in c if l != o):
                    ands[o] = tuple(binp[o])
    return ands


def simulate_file(ands, nin, invals, width):
    mask = (1 << width) - 1
    val = {i + 1: invals[i] for i in range(nin)}

    def get(l):
        return val[l] if l > 0 else val[-l] ^ mask

    for o in sorted(ands):
        a, b = ands[o]
        val[o] = get(a) & get(b)
    return val, mask


def read_file(path, n, m, verbose=True):
    """Which words of the Karatsuba tree are signals of the file."""
    nv, cls = read_cnf(path)
    ands = aig_of_cnf(cls)
    net, x, y, tree, ref = build(n, m)
    width = 2048
    R = random.Random(7)
    invals = [R.getrandbits(width) for _ in range(n + m)]
    fval, mask = simulate_file(ands, n + m, invals, width)
    sig = {}
    for v, w in fval.items():
        sig.setdefault(w, []).append(v)
        sig.setdefault(w ^ mask, []).append(-v)
    val, _ = net.simulate(invals, width)

    def find(bits):
        out = []
        for l in bits:
            if l <= T:
                out.append("const")
                continue
            hits = sig.get(lv(val, mask, l))
            out.append(min(hits, key=abs) if hits else None)
        return out

    rows = []
    for node in nodes_of(tree):
        words = [("X", node["X"]), ("Y", node["Y"]), ("R", node["R"])]
        if node["kind"] == "inner":
            words += [("sAB", node["sAB"]), ("sCD", node["sCD"]), ("neg(ac)", node["sub1"]["t"]), ("mid-ac", node["r1"]),
                      ("neg(bd)", node["sub2"]["t"]), ("pt", node["pt"])]
        for name, bits in words:
            got = find(bits)
            rows.append((node["path"], node["kind"], name, len(bits), sum(1 for g in got if g is not None), got))
    total = sum(r[3] for r in rows)
    found = sum(r[4] for r in rows)
    if verbose:
        print(f"{path}: {nv} variables, {len(ands)} and gates; this tool's circuit has {len(net.ands) - 1 - len(net.inputs)} and gates "
              f"({len(cone(net, tree['R']))} in the Karatsuba cone)")
        for pth, kind, name, k, got_n, got in rows:
            flag = "" if got_n == k else "   <-- not all found"
            print(f"  {pth:<24} {kind:<5} {name:<8} {got_n}/{k} bits are signals of the file{flag}  {got if k <= 14 else got[:14] + ['...']}")
        print(f"  {found} of {total} word bits found; nodes: {sum(1 for nd in nodes_of(tree) if nd['kind'] == 'inner')} splitting, "
              f"{sum(1 for nd in nodes_of(tree) if nd['kind'] == 'base')} small multipliers")
    return rows, ands, tree, net


# ---- a checked proof --------------------------------------------------------------
class Ident:
    """form = 0, proven: ge is the id of "form >= 0", le of "-form >= 0"."""

    def __init__(self, form, ge, le):
        self.form, self.ge, self.le = form, ge, le


def express(target, idents):
    """Integer multipliers m with target = sum m[i] * idents[i].form, or None
    (exact arithmetic)."""
    from fractions import Fraction
    basis = {}

    def reduce(row, combo):
        while row:
            k = max(row, key=order)
            b = basis.get(k)
            if b is None:
                break
            c = row[k]
            brow, bcombo = b
            for k2, v2 in brow.items():
                nv = row.get(k2, 0) - c * v2
                if nv:
                    row[k2] = nv
                else:
                    row.pop(k2, None)
            for i2, v2 in bcombo.items():
                nv = combo.get(i2, 0) - c * v2
                if nv:
                    combo[i2] = nv
                else:
                    combo.pop(i2, None)
        return row, combo

    for i, idn in enumerate(idents):
        row, combo = reduce({k: Fraction(v) for k, v in idn.form.items()}, {i: Fraction(1)})
        if row:
            k = max(row, key=order)
            inv = 1 / row[k]
            basis[k] = ({kk: v * inv for kk, v in row.items()}, {ii: v * inv for ii, v in combo.items()})
    row, combo = reduce({k: Fraction(v) for k, v in target.items()}, {})
    if row:
        return None
    out = {}
    for i, v in combo.items():
        assert v.denominator == 1, "a multiplier that is not a whole number"
        out[i] = -int(v)
    return out


class Pbp:
    """A VeriPB 3 proof over the clauses of a check written by cnf_of."""

    def __init__(self, net, nv, n_clauses, and_id, tr=None):
        self.net = net
        self.tr = tr         # node of this tool's circuit -> literal of a real file (DIMACS), or None
        self.lines = ["pseudo-Boolean proof version 3.0"]
        self.next_id = n_clauses + 1
        self.next_var = nv + 1
        self.names = {}
        self.and_id = and_id
        self.pdefs = {}      # product key -> {lit: id of "~z + lit >= 1", 'and': id of "z + ~l + ~t >= 1"}
        self.stats = {"pol": 0, "pbc": 0, "red": 0, "rup": 0, "fresh_products": 0, "fresh_carries": 0}

    def rv(self, key):
        """(variable in the proof, sign) of a name."""
        if key[0] == "v":
            if self.tr is None:
                return key[1], 1
            r = self.tr[key[1]]
            return abs(r), (1 if r > 0 else -1)
        if key not in self.names:
            self.names[key] = self.next_var
            self.next_var += 1
        return self.names[key], 1

    def var(self, key):
        return self.rv(key)[0]

    def lit(self, l, flip=False):
        if isinstance(l, tuple):
            v, sg = self.rv(l)
            pos = sg > 0
        else:
            v, sg = self.rv(("v", l >> 1))
            pos = (sg > 0) != bool(l & 1)
        return f"x{v}" if pos != flip else f"~x{v}"

    def nlit(self, l):
        return self.lit(l, flip=True)

    def cons(self, form):
        """form >= 0 as text."""
        const = form.get(None, 0)
        acc = {}
        for k, c in form.items():
            if k is None:
                continue
            v, sg = self.rv(k)
            if sg > 0:
                acc[v] = acc.get(v, 0) + c
            else:
                const += c
                acc[v] = acc.get(v, 0) - c
        rhs = -const
        parts = []
        for v in sorted(acc):
            c = acc[v]
            if c > 0:
                parts.append(f"{c} x{v}")
            elif c < 0:
                parts.append(f"{-c} ~x{v}")
                rhs += -c
        return " ".join(parts) + f" >= {rhs}"

    def new_id(self):
        i = self.next_id
        self.next_id += 1
        return i

    def pol(self, expr):
        self.lines.append(f"pol {expr} ;")
        self.stats["pol"] += 1
        return self.new_id()

    def rup(self, text):
        self.lines.append(f"rup {text} ;")
        self.stats["rup"] += 1
        return self.new_id()

    def red(self, text, var, value):
        self.lines.append(f"red {text} : x{var} -> {value} ;")
        self.stats["red"] += 1
        return self.new_id()

    def pbc(self, text, sub):
        """A constraint by contradiction; `sub` is a function of the id of the
        negated constraint that returns the subproof's lines."""
        neg = self.next_id
        steps = sub(neg)
        self.lines.append(f"pbc {text} : subproof")
        self.lines += ["    " + s for s in steps]
        self.lines.append("qed;")
        self.next_id += 1 + len(steps)
        self.stats["pbc"] += 1
        return self.new_id()

    # -- pieces ------------------------------------------------------------
    def define_carry(self, k, ins):
        v = self.var(k)
        self.stats["fresh_carries"] += 1
        terms = " ".join(f"1 {self.lit(l)}" for l in ins)
        nterms = " ".join(f"1 {self.nlit(l)}" for l in ins)
        if len(ins) == 3:
            self.red(f"2 ~x{v} {terms} >= 2", v, 0)
            self.red(f"2 x{v} {nterms} >= 2", v, 1)
        else:
            self.red(f"2 ~x{v} {terms} >= 2", v, 0)
            self.red(f"1 x{v} {nterms} >= 1", v, 1)

    def product(self, lu, lw):
        """The variable of lu*lw and the ids of its three defining clauses."""
        key = (lu, lw) if lu < lw else (lw, lu)
        if key in self.pdefs:
            return self.pdefs[key]
        assert lu > T and lw > T and lu >> 1 != lw >> 1
        if key in self.net.table and self.tr is None:
            z = self.net.table[key]
            n = z >> 1
            base = self.and_id[n]
            a, b = self.net.ands[n]
            d = {"z": z, a: base, b: base + 1, "and": base + 2}
        else:
            zk = ("p",) + key
            v = self.var(zk)
            self.stats["fresh_products"] += 1
            d = {"z": zk}
            d[key[0]] = self.red(f"1 ~x{v} 1 {self.lit(key[0])} >= 1", v, 0)
            d[key[1]] = self.red(f"1 ~x{v} 1 {self.lit(key[1])} >= 1", v, 0)
            d["and"] = self.red(f"1 x{v} 1 {self.nlit(key[0])} 1 {self.nlit(key[1])} >= 1", v, 1)
            if key in self.net.table:
                # the file has a gate for this product: the fresh name equals it
                g = self.net.table[key]
                ge = self.rup(f"1 x{v} 1 {self.nlit(g)} >= 1")
                le = self.rup(f"1 ~x{v} 1 {self.lit(g)} >= 1")
                d["link"] = Ident(combine(({zk: 1}, 1), (lit_form(g), -1)), ge, le)
        self.pdefs[key] = d
        return d

    def cell(self, cell, tamper=False):
        form = cell_form(cell)
        if not form:
            return None
        split = sorted({self.var(("v", l >> 1)) for l in cell["ins"] if l > T})

        def sub(_neg):
            steps = []
            import itertools
            for depth in range(len(split), -1, -1):
                for assign in itertools.product((0, 1), repeat=depth):
                    cl = " ".join(f"1 {'~' if a else ''}x{split[i]}" for i, a in enumerate(assign))
                    steps.append(f"rup {cl} >= 1 ;" if cl else "rup >= 1 ;")
            return steps

        ge_form = dict(form)
        if tamper:
            add_to(ge_form, None, -1)
        ge = self.pbc(self.cons(ge_form), sub)
        le = self.pbc(self.cons({k: -v for k, v in form.items()}), sub)
        return Ident(form, ge, le)

    def lincomb(self, parts, expect=None):
        """sum m * ident over parts [(ident, m)]."""
        parts = [(i, m) for i, m in parts if m]
        form = combine(*[(i.form, m) for i, m in parts])
        if expect is not None:
            assert form == expect, "a combination that is not the form wanted"
        if not parts:
            return Ident({}, None, None)     # 0 = 0: nothing to write (a product that is a plain wire)

        def side(ge):
            ops = []
            for i, m in parts:
                cid = (i.ge if m > 0 else i.le) if ge else (i.le if m > 0 else i.ge)
                ops.append(f"{cid} {abs(m)} *" if abs(m) != 1 else f"{cid}")
            return self.pol(" ".join([ops[0]] + [o + " +" for o in ops[1:]]))

        return Ident(form, side(True), side(False))

    def derive(self, target, idents):
        m = express(target, idents)
        assert m is not None, "the target does not follow from the identities given"
        return self.lincomb([(idents[i], c) for i, c in m.items()], expect=target)

    def mulbit(self, terms, ident, t):
        """ident says sum c*l = 0 over literals l (no constant); the result
        says sum c*(l and t) = 0."""
        merged = {}
        for c, l in terms:
            merged[l] = merged.get(l, 0) + c
        terms = [(c, l) for l, c in merged.items() if c]
        defs = [(c, l, self.product(l, t)) for c, l in terms]
        form = {}
        for c, l, d in defs:
            lit_form(d["z"], c, form)
        links = [(d["link"], -c) for c, l, d in defs if "link" in d]

        def side(src, sign):
            pos = [(sign * c, l, d) for c, l, d in defs if sign * c > 0]
            neg = [(-sign * c, l, d) for c, l, d in defs if sign * c < 0]
            ops = [f"{src}"] + [f"{d['and']} {c} * +" for c, l, d in pos] + [f"{d[l]} {c} * +" for c, l, d in neg]
            d1 = self.pol(" ".join(ops))
            d2 = None
            if neg:
                ops = [f"{d[t]} {c} *" for c, l, d in neg]
                d2 = self.pol(" ".join([ops[0]] + [o + " +" for o in ops[1:]]))

            def sub(negid):
                steps = [f"pol {negid} {d1} + ;"]
                if d2 is not None:
                    steps.append(f"pol {negid} {d2} + ;")
                steps.append("rup >= 1 ;")
                return steps

            return self.pbc(self.cons({k: sign * v for k, v in form.items()}), sub)

        res = Ident(form, side(ident.ge, 1), side(ident.le, -1))
        return self.lincomb([(res, 1)] + links) if links else res

    def range_fact(self, phi, fact, m):
        """phi says 2^m * fact + rest = 0 with rest strictly between -2^m and
        2^m whatever its variables are: so fact = 0."""
        rest = combine((phi.form, 1), (fact, -(1 << m)))
        c0 = rest.get(None, 0)
        hi = c0 + sum(v for k, v in rest.items() if k is not None and v > 0)
        lo = c0 + sum(v for k, v in rest.items() if k is not None and v < 0)
        assert -(1 << m) < lo and hi < (1 << m), "the bound of a borrow fact does not hold"
        assert not (set(rest) - {None}) & (set(fact) - {None})
        wk = " ".join(f"x{self.var(k)} w" for k in sorted((k for k in rest if k is not None), key=order))
        ge = self.pol(f"{phi.ge} {wk} {1 << m} d")
        le = self.pol(f"{phi.le} {wk} {1 << m} d")
        return Ident(fact, ge, le)


def word_terms(bits, sign=1):
    return [(sign << i, l) for i, l in enumerate(bits) if l != F]


def proof_body(pf, net, x, y, tree, ref, n, m, pairs, tamper=False):
    """Everything up to "bit w of both sides is equal" for every compared
    pair; returns nothing (the clauses are in the proof)."""
    for k, ins, _tag in net.fresh:
        pf.define_carry(k, ins)
    by_tag = {}
    first = True
    for c in net.cells:
        idn = pf.cell(c, tamper=(tamper and first and bool(cell_form(c))))
        if idn is not None:
            first = False
            by_tag.setdefault(c["tag"], []).append(idn)
    facts = {}
    for node in nodes_of(tree):
        pth = node["path"]
        fn = node_fact(net, node)
        if node["kind"] == "base":
            facts[pth] = pf.derive(fn, by_tag.get(pth + ".wal", []))
            continue
        local = []
        for tag in (".sub1.neg", ".sub1.add", ".sub2.neg", ".sub2.add", ".final"):
            local += by_tag.get(pth + tag, [])
        f_ac, f_bd, f_mid = facts[node["ac"]["path"]], facts[node["bd"]["path"]], facts[node["mid"]["path"]]
        local += [f for f in (f_ac, f_bd, f_mid) if f.form]
        a, b, c, d, s_ab, s_cd = (node[w] for w in ("a", "b", "c", "d", "sAB", "sCD"))
        i_s = pf.derive(sum_identity(a, b, s_ab), by_tag.get(pth + ".sAB", []))
        i_t = pf.derive(sum_identity(c, d, s_cd), by_tag.get(pth + ".sCD", []))
        t_s = word_terms(s_ab) + word_terms(a, -1) + word_terms(b, -1)
        t_t = word_terms(s_cd) + word_terms(c, -1) + word_terms(d, -1)
        parts = []
        for l, tl in enumerate(s_cd):
            parts.append((pf.mulbit(t_s, i_s, tl), 1 << l))
        for xb in (a, b):
            for i, u in enumerate(xb):
                if u != F:
                    parts.append((pf.mulbit(t_t, i_t, u), 1 << i))
        star = pf.lincomb(parts, expect=star_form(net, node))
        local.append(star)
        v_mid = product_word_form(net, s_ab, s_cd)
        v_cross = combine((v_mid, 1), (star.form, -1))
        g1 = combine((v_cross, 1), (product_word_form(net, a, c), -1))
        s1, s2 = node["sub1"], node["sub2"]
        phi1 = pf.derive(combine((word_form(s1["r"]), 1), (sub_fact(s1), 1 << s1["m"]), (g1, -1)), local)
        local.append(pf.range_fact(phi1, sub_fact(s1), s1["m"]))
        g2 = combine((g1, 1), (product_word_form(net, b, d), -1))
        phi2 = pf.derive(combine((word_form(s2["r"]), 1), (sub_fact(s2), 1 << s2["m"]), (g2, -1)), local + [phi1])
        local.append(pf.range_fact(phi2, sub_fact(s2), s2["m"]))
        local += [phi1, phi2]
        # what leaves the result at the top: the last cell's carry and any bit of a term above the width
        f3 = lit_form(node["k_top"])
        for e, l in node["unread"]:
            lit_form(l, 1 << e, f3)
        if f3:
            v_all = product_word_form(net, node["X"], node["Y"])
            phi3 = pf.derive(combine((word_form(node["R"]), 1), (f3, 1 << node["size"]), (v_all, -1)), local)
            local.append(pf.range_fact(phi3, f3, node["size"]))
        facts[pth] = pf.derive(fn, local)
    ref_fact = plain_fact(pf, net, x, y, ref, ("col", "wal", "dad"), by_tag, n + m)
    top = pf.derive(combine((word_form(tree["R"]), 1), (word_form(ref), -1)), [facts[tree["path"]], ref_fact])
    bit_by_bit(pf, top, pairs)


def plain_fact(pf, net, x, y, word, tags, by_tag, width):
    """A plain multiplier's result is the sum of the products of the input
    bits: from its cells, and from "the carries out of its top column that
    no gate computes are zero together" where it has such carries."""
    cells = [i for t in tags for i in by_tag.get(t, [])]
    target = combine((word_form(word), 1), (product_word_form(net, x, y), -1))
    k_ref = [k for k, _ins, tag in net.fresh if tag in tags]
    if k_ref:
        f_k = {}
        for k in k_ref:
            lit_form(k, 1, f_k)
        phi = pf.derive(combine((target, 1), (f_k, 1 << width)), cells)
        cells = cells + [pf.range_fact(phi, f_k, width)]
    return pf.derive(target, cells)


def bit_by_bit(pf, top, pairs):
    """From "the two words are the same number" to one equality a bit, from the top."""
    cur_ge, cur_le = top.ge, top.le
    for w in range(len(pairs) - 1, -1, -1):
        p, q = pairs[w]
        if p == q:
            continue
        lower = sorted({pf.var(("v", l >> 1)) for u in range(w) if pairs[u][0] != pairs[u][1] for l in pairs[u] if l > T})
        wk = " ".join(f"x{v} w" for v in lower)
        if q == F:
            # a bit only the first side has: it is zero
            c = pf.pol(f"{cur_le} {wk} {1 << w} d".replace("  ", " "))
            cur_ge = pf.pol(f"{cur_ge} {c} {1 << w} * +")
            cur_le = pf.pol(f"{cur_le} x{pf.var(('v', p >> 1))} w")
            continue
        if p == F:
            c = pf.pol(f"{cur_ge} {wk} {1 << w} d".replace("  ", " "))
            cur_le = pf.pol(f"{cur_le} {c} {1 << w} * +")
            cur_ge = pf.pol(f"{cur_ge} x{pf.var(('v', q >> 1))} w")
            continue
        assert p > T and q > T
        c1 = pf.pol(f"{cur_ge} {wk} {1 << w} d".replace("  ", " "))    # first_w or not second_w
        c2 = pf.pol(f"{cur_le} {wk} {1 << w} d".replace("  ", " "))    # second_w or not first_w
        cur_ge = pf.pol(f"{cur_ge} {c2} {1 << w} * +")
        cur_le = pf.pol(f"{cur_le} {c1} {1 << w} * +")


def finish(pf, path, extra):
    pf.lines += ["output NONE ;", "conclusion UNSAT ;", "end pseudo-Boolean proof ;"]
    with open(path, "w") as f:
        f.write("\n".join(pf.lines) + "\n")
    return {"lines": len(pf.lines), "bytes": Path(path).stat().st_size, "pbp": str(path), **pf.stats, **extra}


def write_opb(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"* #variable= {nv} #constraint= {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(f"+1 {'~' if l < 0 else ''}x{abs(l)}" for l in cl) + " >= 1 ;\n")


def write_proof(n, m, out_dir, other="column", tamper=False):
    """A proof for this tool's own check."""
    net, x, y, tree, ref = build(n, m, other)
    pairs = pad_pairs(tree["R"], ref)
    nv, clauses, meta = cnf_of(net, pairs, with_meta=True)
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    name = f"k{n}x{m}" + ("-tampered" if tamper else "")
    write_cnf(out / f"k{n}x{m}.cnf", nv, clauses)
    write_opb(out / f"k{n}x{m}.opb", nv, clauses)
    pf = Pbp(net, nv, len(clauses), meta["and_id"])
    proof_body(pf, net, x, y, tree, ref, n, m, pairs, tamper)
    for w, xv in meta["xvars"]:
        p, q = pairs[w]
        pf.rup(f"1 ~x{xv} 1 {pf.lit(p)} >= 1")
        pf.rup(f"1 ~x{xv} >= 1")
    pf.rup(">= 1")
    inner = sum(1 for nd in nodes_of(tree) if nd["kind"] == "inner")
    return finish(pf, out / f"{name}.pbp", {"vars": nv, "clauses": len(clauses), "cells": len(net.cells), "inner": inner,
                                           "opb": str(out / f"k{n}x{m}.opb")})


def map_to_file(net, n, m, cls, nv_r):
    """Every signal of this tool's circuit that a real file holds, found by
    what it computes (simulation) and confirmed by structure: the file's
    signal must be built from the file's signals of the cell's inputs.  The
    file can hold several signals with one function (an inner gate of an xor
    equals the xor when its inputs exclude each other), so every match is
    kept.  Returns (cand, dups, producer, ands): node -> the file's literals
    for it (empty: the file lacks it); the file's gates that repeat an
    earlier gate, with that gate; node -> the inputs it is made from."""
    ands_r = aig_of_cnf(cls)
    rp = list(range(nv_r + 1))

    def R(l):
        return rp[l] if l > 0 else -rp[-l]

    table, dups = {}, []
    for o in sorted(ands_r):
        ga, gb = ands_r[o]
        ra, rb = R(ga), R(gb)
        if ra == rb:
            rp[o] = ra
            dups.append((o, ra))
            continue
        key = (ra, rb) if ra < rb else (rb, ra)
        if key in table:
            rp[o] = table[key]
            dups.append((o, table[key]))
        else:
            table[key] = o
    gate = {o: (R(ga), R(gb)) for o, (ga, gb) in ands_r.items() if rp[o] == o}
    # simulation only narrows the search (a quarter of the patterns lean to
    # ones and a quarter to zeros); what decides is the exact check below
    quarter = 1 << 12
    width = 4 * quarter
    Rn = random.Random(11)
    invals = []
    for _ in range(n + m):
        r = [Rn.getrandbits(quarter) for _ in range(6)]
        invals.append(r[0] | (r[1] << quarter) | ((r[2] | r[3]) << (2 * quarter)) | ((r[4] & r[5]) << (3 * quarter)))
    fval, mask = simulate_file(ands_r, n + m, invals, width)
    sig = {}
    for v in sorted(fval):
        if rp[v] == v:
            sig.setdefault(fval[v], []).append(v)
            sig.setdefault(fval[v] ^ mask, []).append(-v)
    val, _ = net.simulate(invals, width)
    cand = {nd: [i + 1] for i, nd in enumerate(net.inputs)}
    producer = {}

    def cl(l):
        cs = cand.get(l >> 1)
        if cs is None:
            return None
        return [-r for r in cs] if l & 1 else list(cs)

    def cut_ok(c0, leaves):
        stack, seen = [abs(c0)], set()
        while stack:
            v = stack.pop()
            if v in leaves or v in seen:
                continue
            seen.add(v)
            g = gate.get(v)
            if g is None or len(seen) > 60:
                return False
            stack += [abs(g[0]), abs(g[1])]
        return True

    def map_prod(l):
        nd = l >> 1
        if l <= T or nd in cand or net.ands[nd] is None:
            return
        ga, gb = net.ands[nd]
        ca, cb = cl(ga), cl(gb)
        if not ca or not cb:
            return
        found = set()
        for ra in ca:
            for rb in cb:
                key = (ra, rb) if ra < rb else (rb, ra)
                if key in table:
                    found.add(table[key])
        if found:
            cand[nd] = sorted(found)
            producer[nd] = [ga, gb]

    import itertools

    def my_table(nd, mynodes):
        """The node of this tool's circuit as a function of the given nodes."""
        out = []
        for assign in itertools.product((0, 1), repeat=len(mynodes)):
            memo = {}

            def ev(l):
                n_ = l >> 1
                if n_ in mynodes:
                    return assign[mynodes.index(n_)] ^ (l & 1)
                if n_ not in memo:
                    g = net.ands[n_]
                    memo[n_] = ev(g[0]) & ev(g[1])
                return memo[n_] ^ (l & 1)

            out.append(ev(2 * nd))
        return out

    def file_table(r, leaf_of, k):
        """The file's signal as a function of the cell's inputs, or None when
        it is built from anything else."""
        out = []
        for assign in itertools.product((0, 1), repeat=k):
            memo = {}

            def ev(v):
                if v in leaf_of:
                    i, fl = leaf_of[v]
                    return assign[i] ^ fl
                if v not in memo:
                    g = gate[v]
                    memo[v] = (ev(abs(g[0])) ^ (g[0] < 0)) & (ev(abs(g[1])) ^ (g[1] < 0))
                return memo[v]

            out.append(ev(abs(r)) ^ (r < 0))
        return out

    for c in net.cells:
        for l in c["ins"]:
            map_prod(l)
        ins = [l for l in c["ins"] if l > T]
        mynodes = sorted({l >> 1 for l in ins})
        leaf_of = {}
        for i, n_ in enumerate(mynodes):
            for r in cand.get(n_, []):
                leaf_of[abs(r)] = (i, r < 0)
        leaves = set(leaf_of)
        for o in (c["s"], c["c"]):
            if isinstance(o, tuple) or o <= T or (o >> 1) in cand:
                continue
            nd = o >> 1
            producer[nd] = ins
            if any(not cand.get(n_) for n_ in mynodes):
                cand[nd] = []        # made from something the file lacks
                continue
            want = my_table(nd, mynodes)
            # same function of the cell's inputs, exactly: a signal that only looks the same on
            # the inputs the circuit can produce (an inner gate of an xor) is turned down here
            cand[nd] = sorted((r for r in sig.get(val[nd], []) if abs(r) not in leaves and cut_ok(r, leaves)
                               and file_table(r, leaf_of, len(mynodes)) == want), key=abs)
    for z in sorted(set(net.products.values())):
        map_prod(z)

    def touched(r, leaves):
        """The leaves the cone of a file signal ends in."""
        stack, seen, hit = [abs(r)], set(), set()
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            if v in leaves and v != abs(r):
                hit.add(v)
                continue
            g = gate.get(v)
            if g is not None:
                stack += [abs(g[0]), abs(g[1])]
        return hit

    return cand, dups, producer, ands_r, touched, rp


def write_real_proof(path, n, m, other, out_dir, first=None):
    """A proof for a real file: this tool's circuit is laid over the file's
    signals, and every step is written over the file's variables.  With
    `first` the file compares two plain designs (first against other) and
    there is no Karatsuba side."""
    import itertools
    nv_r, cls = read_cnf(path)
    if first is None:
        net, x, y, tree, ref = build(n, m, other, cut=True)
        pairs = pad_pairs(tree["R"], ref)
    else:
        designs = {"column": (column, "col"), "wallace": (wallace, "wal"), "dadda": (dadda, "dad")}
        assert first != other and n >= m
        net = Net()
        x = [net.inp() for _ in range(n)]
        y = [net.inp() for _ in range(m)]
        w1 = designs[first][0](net, x, y)
        w2 = designs[other][0](net, x, y)
        tree = None
        pairs = pad_pairs(w1, w2)
    cand, dups, producer, ands_r, touched, rp = map_to_file(net, n, m, cls, nv_r)
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    stem = Path(path).stem
    write_opb(out / f"{stem}.opb", nv_r, cls)
    top = [c for c in cls if len(c) > 3]
    assert len(top) == 1
    by_var = {}
    for c in cls:
        if len(c) == 3:
            for l in c:
                by_var.setdefault(abs(l), []).append(c)
    several = 0
    tr = {nd: cs[0] for nd, cs in cand.items() if cs}
    pf = Pbp(net, nv_r, len(cls), None, tr=tr)

    def rl(r, flip=False):
        return f"x{abs(r)}" if (r > 0) != flip else f"~x{abs(r)}"

    # the file's gates that repeat an earlier gate are equal to it
    for o, r in dups:
        pf.rup(f"1 ~x{o} 1 {rl(r)} >= 1")
        pf.rup(f"1 x{o} 1 {rl(r, True)} >= 1")
    # signals the file lacks (logic no output reads): fresh names, defined from what they are made from
    lacking = 0
    variants = sum(len(cs) - 1 for cs in cand.values() if cs)
    for nd in sorted(cand):
        cs = cand[nd]
        if len(cs) == 1:
            continue
        ins = producer[nd]
        if len(cs) > 1:
            # several signals of the file compute this one from the same inputs: they are equal
            split = sorted({pf.var(("v", l >> 1)) for l in ins})

            def sub(_neg, split=split):
                steps = []
                for depth in range(len(split), -1, -1):
                    for assign in itertools.product((0, 1), repeat=depth):
                        cl_ = " ".join(f"1 {'~' if a_ else ''}x{split[i]}" for i, a_ in enumerate(assign))
                        steps.append(f"rup {cl_} >= 1 ;" if cl_ else "rup >= 1 ;")
                return steps

            for r2 in cs[1:]:
                pf.pbc(f"1 {rl(cs[0], True)} 1 {rl(r2)} >= 1", sub)
                pf.pbc(f"1 {rl(cs[0])} 1 {rl(r2, True)} >= 1", sub)
            continue
        lacking += 1
        v = pf.next_var
        k = pf.next_var + 1
        pf.next_var += 2
        tr[nd] = v
        terms = " ".join(f"1 {pf.lit(l)}" for l in ins)
        nterms = " ".join(f"1 {pf.nlit(l)}" for l in ins)
        cnt = len(ins)
        kind = node_function(net, nd, ins)
        if kind == "and":
            pf.red(f"{cnt} ~x{v} {terms} >= {cnt}", v, 0)
            pf.red(f"1 x{v} {nterms} >= 1", v, 1)
        elif kind in ("maj", "nmaj"):
            on, off = (0, 1) if kind == "maj" else (1, 0)
            a, na = (f"~x{v}", f"x{v}") if kind == "maj" else (f"x{v}", f"~x{v}")
            pf.red(f"2 {a} {terms} >= 2", v, on)
            pf.red(f"{cnt - 1} {na} {nterms} >= {cnt - 1}", v, off)
        elif kind in ("xor", "xnor"):
            # a private carry first, then the sum bit: sum = inputs - 2 carry
            pf.red(f"2 ~x{k} {terms} >= 2", k, 0)
            pf.red(f"{cnt - 1} x{k} {nterms} >= {cnt - 1}", k, 1)
            a, na = (f"~x{v}", f"x{v}") if kind == "xor" else (f"x{v}", f"~x{v}")
            on, off = (0, 1) if kind == "xor" else (1, 0)
            pf.red(f"3 {a} {terms} 2 ~x{k} >= 3", v, on)
            pf.red(f"{cnt} {na} {nterms} 2 x{k} >= {cnt}", v, off)
        else:
            raise SystemExit(f"a signal the file lacks is no and, majority or parity of its cell's inputs: node {nd}")
    unmapped = [l for p_, q_ in pairs for l in (p_, q_) if l > T and (l >> 1) not in tr]
    if unmapped:
        raise SystemExit(f"an output bit has no signal in the file: {unmapped[:4]}")
    if tree is not None:
        proof_body(pf, net, x, y, tree, ref, n, m, pairs)
    else:
        for k, ins, _tag in net.fresh:
            pf.define_carry(k, ins)
        by_tag = {}
        for c in net.cells:
            idn = pf.cell(c)
            if idn is not None:
                by_tag.setdefault(c["tag"], []).append(idn)
        f1 = plain_fact(pf, net, x, y, w1, (designs[first][1],), by_tag, n + m)
        f2 = plain_fact(pf, net, x, y, w2, (designs[other][1],), by_tag, n + m)
        bit_by_bit(pf, pf.derive(combine((word_form(w1), 1), (word_form(w2), -1)), [f1, f2]), pairs)
    # the file's compare: one xor variable a pair, one clause over them
    for xl in top[0]:
        others = sorted({abs(l) for c in by_var.get(abs(xl), []) for l in c} - {abs(xl)})
        nx = f"~x{xl}" if xl > 0 else f"x{-xl}"
        if len(others) == 2 and abs(xl) not in ands_r:
            pf.rup(f"1 {nx} 1 x{others[0]} >= 1")
        pf.rup(f"1 {nx} >= 1")
    pf.rup(">= 1")
    inner = sum(1 for nd in nodes_of(tree) if nd["kind"] == "inner") if tree is not None else 0
    return finish(pf, out / f"{stem}.pbp", {"vars": nv_r, "clauses": len(cls), "cells": len(net.cells), "inner": inner,
                                            "opb": str(out / f"{stem}.opb"), "repeated_gates": len(dups),
                                            "outputs_the_file_lacks": lacking, "extra_matches": variants, "undecided": several})


def node_function(net, nd, ins):
    """What a node of this tool's circuit is, as a function of the given
    literals: 'and', 'maj', 'nmaj', 'xor', 'xnor' or None."""
    import itertools
    k = len(ins)
    table = []
    for assign in itertools.product((0, 1), repeat=k):
        val = {}

        def ev(l):
            n_ = l >> 1
            for i, il in enumerate(ins):
                if il >> 1 == n_:
                    return assign[i] ^ (il & 1) ^ (l & 1)
            if n_ not in val:
                g = net.ands[n_]
                assert g is not None, "the node reads something outside its cell"
                val[n_] = ev(g[0]) & ev(g[1])
            return val[n_] ^ (l & 1)

        table.append((sum(assign), ev(2 * nd)))
    if all(o == (cnt == k) for cnt, o in table):
        return "and"
    if all(o == (cnt >= 2) for cnt, o in table):
        return "maj"
    if all(o == (cnt < 2) for cnt, o in table):
        return "nmaj"
    if all(o == (cnt & 1) for cnt, o in table):
        return "xor"
    if all(o == 1 - (cnt & 1) for cnt, o in table):
        return "xnor"
    return None


def check_proof(info, veripb=str(VERIPB), limit=170):
    t0 = time.time()
    try:
        p = subprocess.run([veripb, info["opb"], info["pbp"]], capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return "timeout", time.time() - t0, ""
    ok = p.returncode == 0 and "s VERIFIED UNSATISFIABLE" in p.stdout
    last = [l for l in (p.stdout + p.stderr).splitlines() if l.strip()][-3:]
    return ("accepted" if ok else "rejected"), time.time() - t0, " | ".join(last)[:300]


# ---- selftest -------------------------------------------------------------------
def selftest():
    R = random.Random(5)
    for n, m in ((2, 2), (3, 3), (4, 4), (5, 4), (5, 5), (6, 6), (7, 6), (7, 7), (8, 8), (10, 10), (11, 10), (12, 12)):
        for other in ("column", "wallace", "dadda"):
            net, x, y, tree, ref = build(n, m, other)
            width = 512
            invals = [R.getrandbits(width) for _ in net.inputs]
            val, mask = net.simulate(invals, width)
            for p in range(width):
                xv = sum(((lv(val, mask, l) >> p) & 1) << i for i, l in enumerate(x))
                yv = sum(((lv(val, mask, l) >> p) & 1) << i for i, l in enumerate(y))
                kv = sum(((lv(val, mask, l) >> p) & 1) << i for i, l in enumerate(tree["R"]))
                rv = sum(((lv(val, mask, l) >> p) & 1) << i for i, l in enumerate(ref))
                assert kv == xv * yv == rv, (n, m, other, p, xv, yv, kv, rv)
    print("selftest: Karatsuba and the column, Wallace and Dadda designs give the product on 512 random inputs each, sizes 2x2 to 12x12")
    for n in (4, 5, 6, 8):
        r = emulate(n, n, verbose=False)
        assert not r["target_from_cells_alone"], n
        assert r["target"] and r["ok"], n
        r0 = emulate(n, n, verbose=False, lemma_filter=set())
        assert not r0["target"], n
    print("selftest: the linear argument fails from the cells alone and closes with the product facts, sizes 4, 5, 6, 8")
    net, pairs = lemma_mid(6, 6)
    nv, cls, _ = cnf_of(net, pairs)
    assert nv > 0 and cls
    if VERIPB.exists():
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            for n, m, other in ((4, 4, "column"), (6, 5, "wallace"), (5, 5, "dadda")):
                good = check_proof(write_proof(n, m, d, other, False))[0]
                bad = check_proof(write_proof(n, m, d, other, True))[0]
                assert good == "accepted" and bad == "rejected", (n, m, other, good, bad)
        print("selftest: VeriPB accepts the proof and rejects a tampered one, sizes 4x4, 6x5, 5x5")
    else:
        print("selftest: VeriPB not built, the proofs were not checked")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    g = sp.add_parser("gen")
    g.add_argument("n", type=int)
    g.add_argument("m", type=int)
    g.add_argument("out")
    g.add_argument("--other", choices=["column", "wallace", "dadda"], default="column")
    g.add_argument("--first", choices=["column", "wallace", "dadda"], help="no Karatsuba side: this design against --other")
    g.add_argument("--cut", action="store_true", help="the Karatsuba result cut to N + M bits, as the competition's files have it")
    g.add_argument("--renumber", type=int, help="rename the variables and reorder the clauses (seed)")
    g.add_argument("--fault", choices=["drop", "dup", "invert", "gate"], help="a faulty Karatsuba side: a dropped or doubled small product, an inverted sum bit, one gate changed")
    g.add_argument("--at", type=int, default=3, help="which product, sum or (as a seed) gate the fault takes")
    r = sp.add_parser("read")
    r.add_argument("file")
    r.add_argument("n", type=int)
    r.add_argument("m", type=int)
    e = sp.add_parser("emulate")
    e.add_argument("n", type=int)
    e.add_argument("m", type=int)
    e.add_argument("--other", choices=["column", "wallace", "dadda"], default="column")
    e.add_argument("--minimal", action="store_true")
    le = sp.add_parser("lemma")
    le.add_argument("kind", choices=["mid", "word"])
    le.add_argument("n", type=int)
    le.add_argument("m", type=int)
    le.add_argument("out")
    pr = sp.add_parser("proof")
    pr.add_argument("n", type=int)
    pr.add_argument("m", type=int)
    pr.add_argument("out")
    pr.add_argument("--other", choices=["column", "wallace", "dadda"], default="column")
    pr.add_argument("--limit", type=int, default=170)
    pr.add_argument("--no-tamper", action="store_true")
    rp = sp.add_parser("realproof")
    rp.add_argument("file")
    rp.add_argument("n", type=int)
    rp.add_argument("m", type=int)
    rp.add_argument("out")
    rp.add_argument("--other", choices=["column", "wallace", "dadda"], default="column")
    rp.add_argument("--limit", type=int, default=170)
    rp.add_argument("--first", choices=["column", "wallace", "dadda"], help="no Karatsuba side: this design against --other")
    sp.add_parser("selftest")
    a = ap.parse_args()
    if a.cmd == "realproof":
        t0 = time.time()
        info = write_real_proof(a.file, a.n, a.m, a.other, a.out, a.first)
        t1 = time.time()
        verdict, secs, last = check_proof(info, limit=a.limit)
        print(f"{a.file}: {info['vars']} variables, {info['clauses']} clauses; laid over it: {info['cells']} cells, {info['inner']} splitting nodes, "
              f"{info['repeated_gates']} repeated gates, {info['extra_matches']} extra matches ({info['undecided']} signals left with several), {info['outputs_the_file_lacks']} signals the file lacks; proof {info['lines']} lines, "
              f"{info['bytes']} bytes (pol {info['pol']}, pbc {info['pbc']}, red {info['red']}, rup {info['rup']}; fresh products {info['fresh_products']}), "
              f"written in {t1 - t0:.1f} s; VeriPB: {verdict} in {secs:.1f} s; {last}")
        return 0 if verdict == "accepted" else 1
    if a.cmd == "proof":
        rc = 0
        for tamper in ((False,) if a.no_tamper else (False, True)):
            info = write_proof(a.n, a.m, a.out, a.other, tamper)
            verdict, secs, last = check_proof(info, limit=a.limit)
            want = "rejected" if tamper else "accepted"
            print(f"{'tampered proof' if tamper else 'proof'} {a.n}x{a.m} against {a.other}: {info['vars']} variables, {info['clauses']} clauses, "
                  f"{info['cells']} cells, {info['inner']} splitting nodes; {info['lines']} lines, {info['bytes']} bytes "
                  f"(pol {info['pol']}, pbc {info['pbc']}, red {info['red']}, rup {info['rup']}; fresh products {info['fresh_products']}, "
                  f"fresh carries {info['fresh_carries']}); VeriPB: {verdict} in {secs:.1f} s (wanted {want}); {last}")
            if verdict != want:
                rc = 1
        return rc
    if a.cmd == "selftest":
        return selftest()
    if a.cmd == "gen":
        if a.first:
            designs = {"column": column, "wallace": wallace, "dadda": dadda}
            net = Net()
            x = [net.inp() for _ in range(a.n)]
            y = [net.inp() for _ in range(a.m)]
            w1 = designs[a.first](net, x, y, "first")
            nv, cls, _ = cnf_of(net, pad_pairs(w1, designs[a.other](net, x, y, "second")), twin=True)
        else:
            fault = (a.fault, a.at) if a.fault in ("drop", "dup", "invert") else None
            net, x, y, tree, ref = build(a.n, a.m, a.other, cut=a.cut, fault=fault)
            nv, cls, _ = cnf_of(net, pad_pairs(tree["R"], ref), twin=True)
            if a.fault == "gate":
                cls = change_gate(net, cls, a.at, cone(net, tree["R"]) - cone(net, ref))
        if a.renumber is not None:
            cls = renumber(nv, cls, a.renumber)
        write_cnf(a.out, nv, cls)
        print(f"{a.out}: {nv} variables, {len(cls)} clauses")
        return 0
    if a.cmd == "read":
        read_file(a.file, a.n, a.m)
        return 0
    if a.cmd == "emulate":
        if a.minimal:
            minimal(a.n, a.m, a.other)
        else:
            emulate(a.n, a.m, a.other)
        return 0
    if a.cmd == "lemma":
        net, pairs = lemma_mid(a.n, a.m) if a.kind == "mid" else lemma_word(a.n, a.m)
        nv, cls, _ = cnf_of(net, pairs)
        write_cnf(a.out, nv, cls)
        print(f"{a.out}: {nv} variables, {len(cls)} clauses, {sum(1 for p, q in pairs if p != q)} compared bits")
        return 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
