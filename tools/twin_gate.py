#!/usr/bin/env python3
"""twin_gate.py — tools/proof_gate.py for a refutation whose DRAT proof defines many new
variables (bead SAT-playground-d96.49: the twin-block step, src/twin.rs, `--factortwin`).

Why.  drat-trim looks for the resolution partners of each RAT step by walking every clause it
holds.  A new variable's definitions are RAT steps, and the twin-block step writes one for every
new clause: 243,727 of them on a formula of 3.3 million clauses (REGRandom-K4-L2), 948,239 on one
of 13.2 million (K4-L3).  The gate took 918 s on K4-L1 (825,728 clauses, 64,015 definitions); by
the measured cost a clause scanned, K4-L3 would take about nine hours, K4-L4 days.

What.  The same two stages as tools/proof_gate.py, with one step between them:
  1. When the solver left a structure proof (<proof>.pbp and <proof>.derived.cnf), VeriPB checks
     it exactly as the gate does (proof_gate.veripb_stage): the input against the extended
     formula F' = input plus derived.  Otherwise F' is the input.
  2. tools/twin-check moves the definitions of the new variables (variables in no clause of F')
     into the formula: a new variable is moved when every resolvent of two of its definitions is
     a tautology or a clause of F' or of a definition moved before it.  Then every model of F'
     extends to F'' = F' plus the moved definitions (tools/twin-check/src/main.rs says why).
  3. drat-trim checks the proof without the moved lines against F'' (proof_gate.run_drat).
A refutation of F'' refutes F', and VeriPB showed that F' has a model when the input has one.  A
definition twin-check does not move stays in the proof, and drat-trim checks it as before.

Moving can change the check of a line that stays (review round 4): a RAT step on p is checked
against every clause that holds -p, and a moved clause may be one.  twin-check moves no definition
that a RAT step before it could meet in that way (it says `kept=` for those).  And when drat-trim
rejects the proof of F'' after anything was moved, the gate checks the proof as written against F'
as tools/proof_gate.py does, in the time that is left, and says so (`written=` on its line): a
proof the plain gate accepts is never rejected here, and a rejection is never hidden behind that
second check's time limit.

    python3 tools/twin_gate.py <cnf[.xz|.gz]> <proof> [--timeout S]
    python3 tools/twin_gate.py selftest
    exit 0 and "ok" on a verified refutation, else a reason (proof_gate's words)
"""
from __future__ import annotations

import argparse
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import proof_gate as pg  # noqa: E402

TOOL_DIR = ROOT / "tools" / "twin-check"
TOOL = TOOL_DIR / "target" / "release" / "twin-check"


def tool() -> str:
    """The twin-check binary, built when it is not there or older than its source."""
    src = TOOL_DIR / "src" / "main.rs"
    if not TOOL.is_file() or TOOL.stat().st_mtime < src.stat().st_mtime:
        cargo = shutil.which("cargo") or str(Path.home() / ".cargo" / "bin" / "cargo")
        subprocess.run([cargo, "build", "--release", "--quiet"], cwd=TOOL_DIR, check=True)
    return str(TOOL)


def run_drat(drat, cnf, proof, timeout: float, binary: bool, what: str) -> str:
    """proof_gate.run_drat, with drat-trim told the proof's format (`-i` for binary): the
    proof without the moved lines can begin with a line that drat-trim's own test on the first
    bytes would read as text."""
    limit = str(int(math.ceil(timeout)) + 60)
    args = [drat, str(cnf), str(proof), "-t", limit] + (["-i"] if binary else [])
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
    lines = [l.strip() for l in (p.stdout or "").splitlines()]
    if any(l in ("s VERIFIED", "s ACCEPTED") for l in lines):
        return "ok"
    if "s TIMEOUT" in lines:
        return "checker-timeout"
    return f"FAIL:drat-trim rejected the proof{what}"


def check(cnf, proof, timeout: float = 3600.0, workdir=None) -> tuple[str, str]:
    """(verdict, twin-check's line): verdict ok | FAIL:<why> | no-proof | no-checker |
    checker-timeout | checker-error."""
    t0 = time.monotonic()
    left = lambda: max(1.0, timeout - (time.monotonic() - t0))
    cnf, proof = Path(cnf), Path(proof)
    if not proof.is_file():
        return "no-proof", ""
    drat = pg.find_drat_trim()
    if not drat:
        return "no-checker", ""
    pbp = Path(str(proof) + ".pbp")
    derived = Path(str(proof) + ".derived.cnf")
    try:
        with tempfile.TemporaryDirectory(prefix="twin-gate-", dir=workdir) as d:
            if pbp.is_file():
                veripb = pg.find_veripb()
                if not veripb:
                    return "no-checker", ""
                if not derived.is_file():
                    return "FAIL:VeriPB proof without the derived clauses", ""
                verdict, base = pg.veripb_stage(cnf, pbp, derived, veripb, timeout, d)
                if verdict:
                    return verdict, ""
            else:
                if derived.is_file():
                    return "FAIL:derived clauses without a VeriPB proof", ""
                base = os.path.join(d, "f.cnf")
                with pg.open_cnf(cnf) as src, open(base, "wb") as dst:
                    shutil.copyfileobj(src, dst)
            fplus, pplus = os.path.join(d, "fplus.cnf"), os.path.join(d, "pplus.proof")
            p = subprocess.run([tool(), base, str(proof), fplus, pplus], capture_output=True, text=True, timeout=timeout)
            line = (p.stdout or "").strip().splitlines()[-1] if (p.stdout or "").strip() else ""
            if p.returncode != 0 or " binary=" not in line:
                return f"checker-error:twin-check ({(p.stderr or '').strip()[:120]})", line
            binary = " binary=1" in line
            verdict = run_drat(drat, fplus, pplus, left(), binary, " of the formula with the definitions")
            m = re.search(r" moved=(\d+)", line)
            moved = int(m.group(1)) if m else 0
            if verdict.startswith("FAIL") and moved > 0:
                # the proof as written, against F', as tools/proof_gate.py checks it
                try:
                    written = pg.run_drat(drat, base, proof, left())
                except subprocess.TimeoutExpired:
                    written = "checker-timeout"
                line += f" written={written}"
                if written == "ok":
                    return "ok", line
                return f"{verdict} (the proof as written: {written})", line
            return verdict, line
    except subprocess.TimeoutExpired:
        return "checker-timeout", ""
    except pg.MalformedCnf as e:
        return f"FAIL:malformed CNF ({e})", ""
    except Exception as e:  # a malformed artifact is a failure, not a crash
        return f"checker-error:{e.__class__.__name__}", ""


def write(path, data):
    with open(path, "wb" if isinstance(data, bytes) else "w") as fh:
        fh.write(data)


def enc(lit: int) -> bytes:
    """A literal in binary DRAT: 2 * variable + sign, seven bits a byte, low bits first."""
    u = 2 * abs(lit) + (lit < 0)
    out = bytearray()
    while True:
        b = u & 0x7F
        u >>= 7
        if u:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def selftest() -> int:
    """The toys of log/twin-2026-12-21/toy/make_toys.py, written here again: a complete bipartite
    block and a product block refuted through definitions (accepted), and the control with one
    clause of the block missing (the formula then has a model: rejected)."""
    fails = 0
    with tempfile.TemporaryDirectory(prefix="twin-gate-selftest-") as d:
        A, B = [1, 2], [3, 4, 5]
        block = [[-a, -b] for a in A for b in B]
        cnf = [[1, 2], [3, 4, 5]] + block
        t = 6
        proof = [f"{t} {-a} 0" for a in A] + [f"{-t} {-b} 0" for b in B]
        proof += ["d " + " ".join(map(str, c)) + " 0" for c in block] + [f"{t} 0", "0"]
        cases = []
        cases.append(("bipartite", "p cnf 5 %d\n" % len(cnf) + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf), "\n".join(proof) + "\n", "ok", "kept=0 moved=5"))
        bad = [c for c in cnf if c != [-2, -5]]
        badp = [p for p in proof if p != "d -2 -5 0"]
        cases.append(("bipartite, a clause missing", "p cnf 5 %d\n" % len(bad) + "".join(" ".join(map(str, c)) + " 0\n" for c in bad), "\n".join(badp) + "\n", "FAIL"))
        X, Y, Z = [1, 2, 3], [4, 5, 6], [7, 8]
        block = [[-x, -y, -z] for x in X for y in Y for z in Z]
        cnf = [X, Y, Z] + block
        t, b = 9, 10
        proof = [f"{t} {-x} 0" for x in X] + [f"{-t} {-y} {-z} 0" for y in Y for z in Z]
        proof += ["d " + " ".join(map(str, c)) + " 0" for c in block]
        mid = [[-t, -y, -z] for y in Y for z in Z]
        proof += [f"{b} {-y} 0" for y in Y] + [f"{-b} {-t} {-z} 0" for z in Z]
        proof += ["d " + " ".join(map(str, c)) + " 0" for c in mid] + [f"{t} 0", f"{b} 0", "0"]
        cases.append(("product", "p cnf 8 %d\n" % len(cnf) + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf), "\n".join(proof) + "\n", "ok", "kept=0 moved=14"))
        # review round 1: (a) a binary record of variable 0 (bytes 61 01 02 00, "a -0 1") against
        # the formula (1), which has a model: no reading may turn it into a clause; (b) a binary
        # proof that starts with a deletion longer than 64 KiB (the solver writes one for a first
        # input clause it finds a tautology), then the refutation; (c) a comment after a clause
        # on the same line of the formula, which kissat reads
        cases.append(("binary record of variable 0", "p cnf 1 1\n1 0\n", b"a\x01\x02\x00", "FAIL"))
        long_del = b"d" + b"".join(enc(v) for v in range(1, 30001)) + enc(-1) + b"\x00"
        cases.append(("binary proof that starts with a long deletion", "p cnf 30000 3\n" + " ".join(map(str, range(1, 30001))) + " -1 0\n1 0\n-1 0\n",
                      long_del + b"a\x00", "ok"))
        cases.append(("a comment after a clause", "p cnf 1 2\n1 0 c a comment\n-1 0\n", "0\n", "ok"))
        # review round 4: a RAT step before a definition, on the complement of one of its
        # literals.  The unit (4) is a RAT step while no clause holds -4; the definitions
        # (5 | -4), (-5 | 4) of the new variable 5 follow; moved into the formula, they would
        # make (4) fail.  Then the same with a second new variable 6 = -5 over the kept 5, a
        # deletion that names the new variable 6 of the bipartite toy before its definitions,
        # and the first case with the guard off, where the gate has to check the proof as written
        core = [[a, b, c] for a in (1, -1) for b in (2, -2) for c in (3, -3)]
        small = "p cnf 4 9\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in core + [[4, 1]])
        mid = ["d 4 1 0"] + [" ".join(map(str, [-5] + c)) + " 0" for c in core] + ["d " + " ".join(map(str, c)) + " 0" for c in core]
        tail = ["1 2 0", "1 -2 0", "1 0", "2 0", "0"]
        rat = "\n".join(["4 0", "5 -4 0", "-5 4 0"] + mid + tail) + "\n"
        cases.append(("a RAT step before a definition, on the complement of its literal", small, rat, "ok", "kept=1 moved=0"))
        over = "\n".join(["4 0", "5 -4 0", "-5 4 0", "6 5 0", "-6 -5 0"] + mid + tail) + "\n"
        cases.append(("a definition over a kept new variable", small, over, "ok", "kept=2 moved=0"))
        A, B = [1, 2], [3, 4, 5]
        block = [[-a, -b] for a in A for b in B]
        bip = [[1, 2], [3, 4, 5]] + block
        early = ["d 6 -1 0"] + [f"6 {-a} 0" for a in A] + [f"-6 {-b} 0" for b in B]
        early += ["d " + " ".join(map(str, c)) + " 0" for c in block] + ["6 0", "0"]
        cases.append(("a deletion that names a new variable before its definitions",
                      "p cnf 5 %d\n" % len(bip) + "".join(" ".join(map(str, c)) + " 0\n" for c in bip), "\n".join(early) + "\n", "ok", "new=0 "))
        cases.append(("the RAT step with the guard off: the proof as written", small, rat, "ok", "written=ok", {"TWIN_CHECK_UNGUARDED": "1"}))
        for case in cases:
            name, f, p, want = case[:4]
            expect = case[4] if len(case) > 4 else ""
            env = case[5] if len(case) > 5 else {}
            cp, pp = os.path.join(d, "t.cnf"), os.path.join(d, "t.drat")
            write(cp, f)
            write(pp, p)
            saved = {k: os.environ.get(k) for k in env}
            os.environ.update(env)
            try:
                verdict, line = check(cp, pp, 120)
            finally:
                for k, v in saved.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v
            got = "ok" if verdict == "ok" else "FAIL"
            ok = got == want and expect in line
            fails += not ok
            print(f"  {name}: wanted {want}{' with ' + expect if expect else ''}, got {verdict}  [{line}]" + ("" if ok else "  <-- wrong"))
            # and the plain gate agrees
            plain = pg.check_unsat(cp, pp, 120)
            if (plain == "ok") != (want == "ok"):
                fails += 1
                print(f"  {name}: tools/proof_gate.py says {plain}  <-- disagrees")
    print("selftest:", "FAILED" if fails else "ok")
    return 1 if fails else 0


def main(argv) -> int:
    if argv[1:2] == ["selftest"]:
        return selftest()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cnf")
    ap.add_argument("proof")
    ap.add_argument("--timeout", type=float, default=3600.0)
    a = ap.parse_args(argv[1:])
    verdict, line = check(a.cnf, a.proof, a.timeout)
    if line:
        print(line)
    print(verdict)
    return 0 if verdict == "ok" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
