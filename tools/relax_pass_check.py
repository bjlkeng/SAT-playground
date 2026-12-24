#!/usr/bin/env python3
"""The solver's pass for rows of relaxed constraints under a budget (`--structrelax`,
src/structrelax.rs) beside its reference, tools/relax_toy_proof.py, on toy formulas.

    python3 tools/relax_pass_check.py --solver solver/13-kissat-rs/target/release/sat-solver [--work DIR]

For every toy, written as a CNF file:

  1. The reference reads it: no shape, or a budget with its number, the rows, the sets of
     patterns that exclude each other, the bound, and whether the budget is below the bound
     (refuted), equal to it (tight) or above it (loose).
  2. The solver runs with the pass alone in the stage and `--structrelaxtight=0`. Its line has to
     give the same status and the same numbers. A refutation has to be the run's answer and
     its proof has to pass tools/proof_gate.py. In every other case the pass must hand nothing over.
  3. Where the budget equals the bound the solver also runs with `--structrelaxtight=1` and `=2`.
     The clauses it hands the search over the file's own variables have to be the reference's, as
     a set (a relaxation literal in no row is false; no two relaxation literals of a row are
     true). With `=1` there are no others. With `=2` the clauses "one pattern of this set is
     true" have to be as many and as long as the reference's sets. The stage's proof has to pass
     VeriPB with exactly those clauses as its output (proof_gate.check_stream), and the run's
     answer has to be the formula's: a model is checked against the file, a refutation goes
     through the gate.

One line a toy; the last line is "toys passed" or "toys FAILED (n)", and the exit code is 1 on a
failure. Nothing here knows what a toy is about beyond what the reference reads.
"""
import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import proof_gate  # noqa: E402
import relax_toy_proof as T  # noqa: E402
from pair_pass_check import STOCK_PATH  # noqa: E402  (the pass alone in the stage: every other one off)


def toy_one_set(net):
    """Three rows of which no two go without their relaxation (a clause (b b') for every two of
    them), and at most two relaxations: all six patterns exclude each other."""
    enc = T.Enc()
    x = [enc.new() for _ in range(3)]
    y = [enc.new() for _ in range(3)]
    b = [enc.new() for _ in range(3)]
    for i in range(3):
        enc.add(b[i], x[i], y[i])
        enc.add(b[i], -x[i], -y[i])
        for j in range(i):
            enc.add(b[i], b[j])
    T.NETS[net](enc, b, 2)
    return enc


def toys():
    out = []
    for net in T.NETS:
        for n, k in ((4, 1), (4, 2), (4, 3), (7, 4), (7, 5), (9, 2), (12, 9)):
            out.append((f"rows{n}_k{k}_{net}", T.toy_rows(n, k, net)))
    for seed in range(3):
        out.append((f"rows6_k3_sort3_ren{seed}", T.renamed(T.toy_rows(6, 3, "sort3"), seed)))
        out.append((f"rows6_k4_counter_ren{seed}", T.renamed(T.toy_rows(6, 4, "counter"), seed)))
        out.append((f"rows8_k5_totalizer_ren{seed}", T.renamed(T.toy_rows(8, 5, "totalizer"), seed)))
    for net in T.NETS:
        out.append((f"sched4_k3_{net}", T.toy_break(4, 3, net)))
        out.append((f"sched4_k4_{net}", T.toy_break(4, 4, net)))
        out.append((f"sched6_k7_{net}", T.toy_break(6, 7, net)))
        out.append((f"oneset_{net}", toy_one_set(net)))
    out.append(("sched4_k6_sort3", T.toy_break(4, 6, "sort3")))
    out.append(("sched4_k3_triple", T.toy_break(4, 3, "sort3", triple=True)))
    out.append(("sched4_k4_triple", T.toy_break(4, 4, "sort3", triple=True)))
    out.append(("sched4_k4_ren5", T.renamed(T.toy_break(4, 4, "sort3"), 5)))
    out.append(("sched6_k7_triple_ren1", T.renamed(T.toy_break(6, 7, "totalizer", triple=True), 1)))
    out.append(("sched6_k8_sort3", T.toy_break(6, 8, "sort3")))
    out.append(("sched6_k8_counter_ren2", T.renamed(T.toy_break(6, 8, "counter"), 2)))
    # a budget of 0: as many sets as rows (a true equality), and more sets than rows (no bound)
    for net in T.NETS:
        out.append((f"rows2_k0_{net}", T.toy_rows(2, 0, net)))
        out.append((f"fewexcl_k0_{net}", T.toy_few_exclusions(0, net)))
    out.append(("fewexcl_k1_totalizer", T.toy_few_exclusions(1, "totalizer")))
    # sets of one pattern, and a unit clause inside the network (a second budget, without a bound)
    for net in T.NETS:
        out.append((f"lone_k0_{net}", T.toy_lone_patterns(0, net)))
        out.append((f"lone_k1_{net}", T.toy_lone_patterns(1, net)))
    out.append(("lone_k2_totalizer", T.toy_lone_patterns(2)))
    for net in T.NETS:
        out.append((f"lone8_k2_{net}", T.toy_lone_patterns(2, net, n=8)))
        out.append((f"lone8_k3_{net}", T.toy_lone_patterns(3, net, n=8)))
    for k in (0, 1, 3):
        out.append((f"lone_k{k}_inner", T.toy_lone_patterns(k, inner=True)))
    e = T.toy_rows(4, 1, "totalizer")
    e.c = [c for c in e.c if len(c) != 1]
    out.append(("rows4_nounit", e))
    return out


def run(solver, options, cnf, proof):
    for ext in ("", ".pbp", ".derived.cnf"):
        if os.path.exists(proof + ext):
            os.remove(proof + ext)
    r = subprocess.run([solver] + STOCK_PATH + options + [cnf, proof], capture_output=True, text=True)
    lines = r.stdout.splitlines()
    line = [l for l in lines if l.startswith("c structrelax ")]
    fields = dict(t.split("=", 1) for t in line[0].split()[2:]) if line else {}
    answer = [l[2:] for l in lines if l.startswith("s ")]
    model = {int(t) for l in lines if l.startswith("v ") for t in l[2:].split() if t != "0"}
    return r.returncode, fields, (answer[0] if len(answer) == 1 else "?"), model


def handed_over(proof):
    """The clauses the stage handed the search: the lines of <proof>.derived.cnf."""
    path = proof + ".derived.cnf"
    if not os.path.exists(path):
        return []
    out = []
    for l in open(path):
        if l.strip() and l[0] not in "pc":
            out.append(tuple(sorted(int(t) for t in l.split()[:-1])))
    return out


def check(solver, name, enc, work):
    """One toy. Returns (ok, text)."""
    cnf = os.path.join(work, name + ".cnf")
    proof = os.path.join(work, name + ".proof")
    T.write_cnf(cnf, enc.nv, enc.c)
    rd = T.Reading(enc.nv, enc.c)
    numbers = None
    if rd.budget is not None and not rd.budget.why and hasattr(rd, "L"):
        numbers = (str(rd.k), str(len(rd.rows)), str(len(rd.sets)), str(rd.L), str(rd.p))
    code, f, answer, model = run(solver, ["--structrelax=1", "--structrelaxtight=0"], cnf, proof)
    text = f"status={f.get('status')}"
    if f.get("status") != rd.status:
        return False, f"{text}: the reference says {rd.status}"
    if numbers and rd.status in ("refuted", "tight", "loose"):
        got = (f.get("budget"), f.get("rows"), f.get("sets"), f.get("bound"), f.get("split"))
        text += " budget={} rows={} sets={} bound={} split={}".format(*got)
        if got != numbers:
            return False, f"{text}: the reference says {numbers}"
    if rd.status == "refuted":
        if (answer, code) != ("UNSATISFIABLE", 20):
            return False, f"{text}: refuted, and the run says {answer} (exit {code})"
        gate = proof_gate.check_unsat(cnf, proof)
        text += f" gate={gate}"
        return gate == "ok", text
    if handed_over(proof) or os.path.exists(proof + ".pbp"):
        return False, f"{text}: nothing to derive, and the stage wrote a proof"
    if rd.status != "tight":
        return True, text
    # the budget equals the bound: the clauses for the search
    kind, derived, _ = T.prove(rd, os.path.join(work, name + ".ref.pbp"))
    if kind != "tight":
        return False, f"{text}: the reference's proof is {kind}"
    own = lambda c: all(abs(l) <= enc.nv for l in c)
    want_own = sorted({tuple(sorted(c)) for c in derived if own(c)})
    want_sets = sorted(len(c) for c in derived if not own(c))
    for mode in (1, 2):
        code, f, answer, model = run(solver, ["--structrelax=1", f"--structrelaxtight={mode}"], cnf, proof)
        got = handed_over(proof)
        text += f" | tight={mode} derived={f.get('derived')}"
        if (f.get("status"), f.get("where")) != ("tight", "derived") or f.get("derived") != str(len(got)):
            return False, f"{text}: the line says {f.get('status')} {f.get('where')} {f.get('derived')}, the stage handed over {len(got)}"
        if len(set(got)) != len(got):
            return False, f"{text}: a clause handed over twice"
        if sorted(c for c in got if own(c)) != want_own:
            return False, f"{text}: over the file's variables {len([c for c in got if own(c)])} clauses, the reference has {len(want_own)}"
        other = [c for c in got if not own(c)]
        if mode == 1 and other:
            return False, f"{text}: a variable of its own with --structrelaxtight=1"
        if mode == 2:
            sets = sorted(len(c) for c in other if all(l > enc.nv for l in c))
            if sets != want_sets:
                return False, f"{text}: clauses 'one pattern of a set' of sizes {sets}, the reference has {want_sets}"
        if got:
            stream = proof_gate.check_stream(cnf, proof)
            text += f" stream={stream}"
            if stream != "ok":
                return False, text
        elif os.path.exists(proof + ".pbp"):
            return False, f"{text}: nothing handed over, and a proof written"
        if answer == "SATISFIABLE":
            if any(abs(l) > enc.nv for l in model) or not all(any(l in model for l in c) for c in enc.c):
                return False, f"{text}: the model does not satisfy the file"
        elif answer == "UNSATISFIABLE":
            gate = proof_gate.check_unsat(cnf, proof)
            if gate != "ok":
                return False, f"{text}: refuted by the search, gate={gate}"
        else:
            return False, f"{text}: the run says {answer} (exit {code})"
        text += f" {answer[:5].lower()}"
    return True, text


def main(argv) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--solver", required=True)
    ap.add_argument("--work", default="", help="a folder for the toys and the proofs (default: a temporary one)")
    ap.add_argument("--only", default="", help="only the toys whose name holds this text")
    a = ap.parse_args(argv)
    solver = os.path.abspath(a.solver)
    if not os.access(solver, os.X_OK):
        print(f"no solver at {solver}", file=sys.stderr)
        return 2
    if not proof_gate.find_veripb():
        print("VeriPB is not built (tools/checkers): nothing can be checked", file=sys.stderr)
        return 2
    bad = 0
    with tempfile.TemporaryDirectory(prefix="relax-pass-check-") as tmp:
        work = a.work or tmp
        os.makedirs(work, exist_ok=True)
        n = 0
        for name, enc in toys():
            if a.only not in name:
                continue
            n += 1
            ok, text = check(solver, name, enc, work)
            print(("ok   " if ok else "FAIL ") + name + ": " + text, flush=True)
            bad += not ok
    if n == 0:
        print("no toy of that name", file=sys.stderr)
        return 2
    print(f"{n} toys", "passed" if not bad else f"FAILED ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
