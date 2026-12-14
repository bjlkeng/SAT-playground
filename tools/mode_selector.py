#!/usr/bin/env python3
"""Reproduce the optional search schedule selector on the 2023–2025 tracks.

Only extract opens DIMACS files. The other commands use saved observations.
The earliest edition of a repeated formula supplies its family and timing.
Fold zero is for validation. Never use its results to choose the rule.
"""
import argparse
import csv
import hashlib
import lzma
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RL = ROOT / "benchmarks/rl"
STAGE1 = RL / "modes_stage1_2026-12-11.tsv"
FEATURES = RL / "mode_features_2026-12-14.tsv"
SUITES = {2023: ROOT / "log/sc2023-2026-12-05/suite",
          2024: ROOT / "log/sc2024-2026-11-30/suite",
          2025: ROOT / "benchmarks/sat-comp-2025"}
LIMIT = 32768
FIELDS = ("size", "density", "ends", "unit", "binary", "ternary", "long",
          "positive", "negative", "horn", "dual_horn", "sign", "changes")


def read(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write(path, fields, rows):
    with open(path, "w", newline="") as f:
        writer = csv.DictWriter(f, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def partition():
    """Assign folds from input identifiers alone before inspecting any scores."""
    first = {}
    for r in sorted(read(STAGE1), key=lambda r: int(r["year"])):
        first.setdefault(r["formula"], (int(r["year"]), r["family"]))
    if len(first) != 1146 or len({key[:32] for key in first}) != len(first):
        raise ValueError("unexpected set of distinct inputs")
    groups = defaultdict(list)
    for name, (_, family) in first.items():
        groups[family].append(name)

    def rank(s):
        return int(hashlib.sha256(("modes-2026-12-14/" + s).encode()).hexdigest(), 16)

    fold = {name: (rank(family) + i) % 5 for family, names in groups.items()
            for i, name in enumerate(sorted(names, key=rank))}
    return [dict(formula=n, year=y, family=f, fold=fold[n]) for n, (y, f) in sorted(first.items())]


def prefix(f):
    """Read at most LIMIT signed literals and clause delimiters after the header."""
    for line in f:
        if line.lstrip().startswith(b"p "):
            p, fmt, variables, clauses = line.split()[:4]
            if p != b"p" or fmt != b"cnf":
                raise ValueError("expected p cnf")
            break
    else:
        raise ValueError("missing header")
    words = []
    for line in f:
        for token in line.split():
            if token.startswith(b"c"):
                break
            words.append(int(token))
            if len(words) == LIMIT:
                return int(variables), int(clauses), words
    return int(variables), int(clauses), words


def features(variables, clauses, words):
    """The Rust code reads the same prefix of the already buffered input."""
    counts = [0] * 8
    width = pos = prior = ends = changes = plus = literals = 0
    for lit in words:
        if lit:
            width += 1
            pos += lit > 0
            continue
        ends += 1
        flags = (width == 1, width == 2, width == 3, width >= 9,
                 pos == width, pos == 0, pos <= 1, width - pos <= 1)
        for i, flag in enumerate(flags):
            counts[i] += flag
        changes += ends > 1 and width != prior
        literals += width
        plus += pos
        prior = width
        width = pos = 0

    def ratio(a, b):
        return 1000 * a // max(1, b)

    return (variables.bit_length(), ratio(clauses, variables + clauses),
            ratio(ends, ends + literals), *(ratio(n, ends) for n in counts),
            ratio(plus, literals), ratio(changes, ends - 1))


def extract(row):
    path = SUITES[row["year"]] / (row["formula"] + ".cnf.xz")
    if "sat-comp-2026" in path.resolve().parts:
        raise ValueError("unexpected suite link")
    with lzma.open(path) as f:
        variables, clauses, words = prefix(f)
    return dict(row, variables=variables, clauses=clauses, sample=len(words),
                **dict(zip(FIELDS, features(variables, clauses, words), strict=True)))


MODES = ("focus", "stable")
ANSWERS = ("SATISFIABLE", "UNSATISFIABLE")


def answered(r, mode):
    return r[mode + "_result"] in ANSWERS


def observation(r, mode):
    """A solve difference outweighs a twofold work difference on shared solves."""
    a, b = answered(r, "default"), answered(r, mode)
    if a != b:
        return 4 if b else -4
    if not a or min(float(r[k + "_seconds"]) for k in ("default", mode)) < 30:
        return 0
    x, y = int(r["default_work"]), int(r[mode + "_work"])
    return int(x > 2*y) - int(y > 2*x)


def distance(x, y):
    return abs(x[0] - y[0]) * 25 + sum(abs(a - b) for a, b in zip(x[1:], y[1:]))


def vector(r):
    if int(r["sample"]) != LIMIT or int(r["clauses"]) > 50_000_000:
        return None
    return tuple(int(r[k]) for k in FIELDS)


def train(rows, features, radius, support):
    """Keep a neighborhood only if multiple inputs agree and it loses no solve."""
    examples = []
    for r in rows:
        v = vector(features[r["formula"]])
        points = tuple(observation(r, m) for m in MODES)
        if v and any(points):
            examples.append((v, points))
    centers = []
    for x in sorted({x for x, p in examples if max(p) > 0}):
        neighbors = [p for y, p in examples if distance(x, y) <= radius]
        scores = []
        for votes in zip(*neighbors):
            eligible = min(votes) > -4 and sum(v > 0 for v in votes) >= support
            scores.append(sum(votes) if eligible else 0)
        if max(scores) > 0 and scores[0] != scores[1]:
            centers.append((x, MODES[scores.index(max(scores))]))
    return centers


def choose(x, centers, radius):
    if not x:
        return "default"
    best, choice = radius + 1, "default"
    for y, mode in centers:
        d = distance(x, y)
        if d < best:
            best, choice = d, mode
        elif d == best and choice != mode:
            choice = "default"
    return choice


def score(predictions):
    gains = losses = savings = work = changes = 0
    for r, mode in predictions:
        if mode == "default":
            continue
        changes += 1
        old, new = answered(r, "default"), answered(r, mode)
        gains += new and not old
        losses += old and not new

        def cost(m):
            return round(1000 * float(r[m + "_seconds"])) if answered(r, m) else 3600000

        def effort(m):
            return int(r[m + "_work"]) * (1 if answered(r, m) else 2)

        savings += cost("default") - cost(mode)
        work += effort("default") - effort(mode)
    return gains, losses, work, savings, changes


def fit(features):
    """Choose parameters by rotating across the four development folds."""
    table = {}
    for r in sorted(read(STAGE1), key=lambda r: int(r["year"])):
        if features[r["formula"]]["fold"] != "0":
            table.setdefault(r["formula"], r)
    rows = list(table.values())
    results = []
    for radius in (50, 100, 200, 400):
        for support in (2, 3):
            predictions = []
            for f in "1234":
                subset = [r for r in rows if features[r["formula"]]["fold"] != f]
                centers = train(subset, features, radius, support)
                for r in rows:
                    x = features[r["formula"]]
                    if x["fold"] == f:
                        predictions.append((r, choose(vector(x), centers, radius)))
            if len(predictions) != len(rows):
                raise ValueError("incomplete development folds")
            gains, losses, work, savings, changes = score(predictions)
            print(f"development radius={radius} support={support} changed={changes} "
                  f"gained={gains} lost={losses} saved_par2_work={work} saved_par2_s={savings / 1000:.1f}")
            results.append((gains - losses, work, savings, -radius, support))
    _, _, _, neg_radius, support = max(results)
    radius = -neg_radius
    centers = train(rows, features, radius, support)
    print(f"fitted on {len(rows)} inputs, radius={radius}, support={support}, centers={len(centers)}")
    return centers, radius, support


def rust(centers, radius, support):
    lines = [
        "// Generated by tools/mode_selector.py fit from the four development folds.",
        f"// Each neighborhood needs at least {support} supporting inputs.",
        f"const RADIUS: u32 = {radius};",
        "const CENTERS: &[(Features, Choice)] = &[",
    ]
    for values, mode in centers:
        lines.append(f"    ({list(values)}, Choice::{mode.title()}),")
    return "\n".join(lines + ["];", ""])


def evaluate(features, centers, radius, out):
    """Replay the existing runs, without making any claim about new builds."""
    rows, selected = {}, []
    for r in sorted(read(STAGE1), key=lambda r: int(r["year"])):
        rows.setdefault(r["formula"], r)
    for name, r in rows.items():
        x = features[name]
        mode = choose(vector(x), centers, radius)
        result = {k: x[k] for k in ("year", "formula", "family", "fold")}
        result["mode"] = mode
        for label, key in [("default", "default"), ("predicted", mode)]:
            for field in ("result", "seconds", "work", "check"):
                result[label + "_" + field] = r[key + "_" + field]
        selected.append(result)
    if out:
        write(out, selected[0].keys(), selected)
    for held in (False, True):
        group = [r for r in selected if (r["fold"] == "0") == held]
        predictions = [(rows[r["formula"]], r["mode"]) for r in group]
        baseline = sum(answered(r, "default") for r, _ in predictions)
        chosen = sum(answered(r, m) for r, m in predictions)
        gains, losses, work, savings, changed = score(predictions)
        print("validation" if held else "training", len(group), "changed", changed,
              "answers", baseline, chosen, "gained", gains, "lost", losses,
              "saved_par2_work", work, "saved_par2_seconds", savings / 1000)
        for mode in ("default", "predicted"):
            print(mode, "checked", sum(r[mode + "_check"] == "ok" for r in group))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["extract", "fit", "evaluate"])
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--features", type=Path, default=FEATURES)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.command in ("fit", "evaluate"):
        features = {r["formula"]: r for r in read(args.features)}
        if len(features) != 1146:
            raise ValueError("unexpected feature count")
        for r in partition():
            if any(str(value) != features[r["formula"]][k] for k, value in r.items()):
                raise ValueError("features do not match the split")
        centers, radius, support = fit(features)
        model = rust(centers, radius, support)
        if args.command == "evaluate":
            if (ROOT / "solver/13-kissat-rs/src/mode_centers.rs").read_text() != model:
                raise ValueError("the compiled rule and fitted rule differ")
            evaluate(features, centers, radius, args.out)
        elif args.out:
            args.out.write_text(model)
    if args.command == "extract":
        rows = partition()
        with ProcessPoolExecutor(args.jobs) as pool:
            result = list(pool.map(extract, rows, chunksize=4))
        write(args.features, result[0].keys(), result)
        print(len(result), "distinct inputs", sum(r["fold"] == 0 for r in rows), "reserved")


if __name__ == "__main__":
    main()
