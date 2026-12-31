#!/usr/bin/env python3
"""proof_gate.py — check an UNSAT answer of solver 13, with or without the
structure pass (plan section 11, 2026-10-07; bead SAT-playground-1v2.1).

Stock answer: `<proof>` is a DRAT proof of the input, checked with
drat-trim. Structure-pass answer: the solver also left `<proof>.pbp` (a
VeriPB 3 proof over the input's clause numbering) and
`<proof>.derived.cnf` (the clauses the pass added). Then the gate checks
two stages: VeriPB on the input with the extended formula F' = input plus
derived as the output file (`output EQUISATISFIABLE FILE`), and drat-trim on
F' with `<proof>`. When the pass derived the empty clause its proof ends in
`conclusion UNSAT` and stage 1 alone settles it.

VeriPB 3 reads CNF input but not CNF output files, so both formulas are
handed to it as OPB with the same constraint ids (clause i is constraint
i, duplicates and tautologies included).

    python3 tools/proof_gate.py <cnf[.xz|.gz]> <proof> [--timeout S]
    exit 0 and "ok" on a verified refutation, else a reason

An answer under assumptions (epic SAT-playground-bp3): `--units "1 -2 3"`
gives the failed core. The claim is then "the formula plus these literals is
unsatisfiable". It is checked with drat-trim on the formula plus one unit
clause per literal, against the DRAT file (its first `--proof-bytes` bytes,
the solver prints that number with each answer) with the empty clause added
at the end.

A core together with a structure proof (`<proof>.pbp`) is refused. That proof
only shows that the extended formula is satisfiable if the input is; a pass
such as symmetry breaking cuts off models, and one of them may be the model
that satisfies the assumptions. (Four pigeons, five holes: symmetry derives
"pigeon 1 is not in hole 1", and with that clause the claim "the formula plus
'pigeon 1 in hole 1' is unsatisfiable" would pass, though it is false.) The
solver writes no structure proof in a run with assumptions, so nothing is
lost; a check that the derived clauses hold under the assumptions comes with
the passes themselves (plan/assumptions-plan.md, step 3). An empty core is
the plain claim "the formula is unsatisfiable" and goes through both stages
as always.

One VeriPB proof (bead SAT-playground-m6x; the solver's `--veripb=1`): a
`<proof>` whose first line is `pseudo-Boolean proof ...` is checked the way
the SAT Competition checks a team that registered VeriPB, on the input and
`<proof>` alone: `veripb -u --cnf --elaborate KERNEL INPUT PROOF`, then
`cake_pb_cnf INPUT KERNEL` with CakePB's own default heap and stack (4 GB
each), as the competition's documented command line has no flag for them.
`--cakepb-heap MB` and `--cakepb-stack MB` (as a module: the environment
variables SAT_CAKEPB_HEAP_MB and SAT_CAKEPB_STACK_MB) hand CakePB its
`--CML_HEAP_SIZE` and `--CML_STACK_SIZE` instead: a larger proof needs a larger
heap, and a check that runs out of it is checker-error, not a rejection.
Sidecars next to such a proof are not read.

A checker that dies is not a verdict (bead SAT-playground-n7e): an exit by
signal, a failed allocation ("memory allocation of ... failed"), CakeML's
"heap space exhausted" and a Rust panic are `checker-error:...` with the
checker's own words, never FAIL. A rejection is FAIL. CakePB exits 0 when it
rejects, so its verdict is read from its `s VERIFIED UNSAT` line alone.

As a module: `check_unsat(cnf, proof, timeout) -> str` returns ok | FAIL:<why>
| no-proof | no-checker | checker-timeout | checker-error[:<why>].
"""
from __future__ import annotations

import argparse
import gzip
import lzma
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKERS = ROOT / "tools" / "checkers"


def find_drat_trim() -> str | None:
    local = CHECKERS / "drat-trim" / "drat-trim"
    if local.is_file() and os.access(local, os.X_OK):
        return str(local)
    return shutil.which("drat-trim")


def find_veripb() -> str | None:
    local = CHECKERS / "VeriPB" / "target" / "release" / "veripb"
    if local.is_file() and os.access(local, os.X_OK):
        return str(local)
    return shutil.which("veripb")


def find_cakepb() -> str | None:
    local = CHECKERS / "cakepb" / "cnf" / "cake_pb_cnf"
    if local.is_file() and os.access(local, os.X_OK):
        return str(local)
    return shutil.which("cake_pb_cnf")


def is_veripb_proof(proof) -> bool:
    """Whether the proof file is one VeriPB proof (the solver's `--veripb=1`):
    its first line starts `pseudo-Boolean proof`. A DRAT proof never does: a
    binary one starts with the byte 'a' or 'd', a text one with a literal."""
    try:
        with open(proof, "rb") as f:
            head = f.read(64)
    except OSError:
        return False
    return head.lstrip(b" \t").startswith(b"pseudo-Boolean proof")


# what a checker prints when it dies for want of memory, or of its own fault
_DIED = ("memory allocation of", "out of memory", "heap space exhausted", "stack space exhausted",
         "Cannot allocate memory", "MemoryError", "panicked at", "not implemented")


def checker_died(name, code, text) -> str:
    """'' when the checker ended by itself with a verdict; else checker-error
    with the reason (n7e): out of memory, a panic, killed by a signal (the
    checker's own words first: a failed allocation aborts, signal 6)."""
    low = (text or "")
    for sign in _DIED:
        if sign in low:
            line = next((l.strip() for l in low.splitlines() if sign in l), sign)
            return f"checker-error:{name} died ({line[:160]})"
    if code is not None and code < 0:
        return f"checker-error:{name} killed by signal {-code}"
    if code == 101:                                # a Rust panic whose text was not found
        return f"checker-error:{name} panicked (exit 101)"
    return ""


def check_veripb_proof(cnf, proof, timeout: float, workdir=None, heap_mb=None, stack_mb=None) -> str:
    """The SAT Competition's check of one VeriPB proof (see the module text):
    ok | FAIL:<why> | no-checker | checker-timeout | checker-error:<why>.

    The two commands run at once, VeriPB writing the elaborated (kernel)
    proof into a named pipe that CakePB reads: CakePB reads the same bytes it
    would read from the file the competition writes, and the kernel, often
    30 times the proof's size, takes no disk. `heap_mb` and `stack_mb`
    (None: CakePB's own defaults) are CakePB's heap and stack."""
    veripb, cake = find_veripb(), find_cakepb()
    if not veripb or not cake:
        return "no-checker"
    deadline = time.monotonic() + timeout
    with tempfile.TemporaryDirectory(prefix="proof-gate-", dir=workdir) as d:
        plain = str(cnf)
        if plain.endswith((".xz", ".gz")):
            plain = os.path.join(d, "f.cnf")
            with open_cnf(cnf) as src, open(plain, "wb") as dst:
                shutil.copyfileobj(src, dst)
        kernel = os.path.join(d, "kernel.pbp")
        os.mkfifo(kernel)
        logs = {k: open(os.path.join(d, k), "w+") for k in ("v.out", "v.err", "c.out", "c.err")}
        procs = []
        try:
            vp = subprocess.Popen([veripb, "-u", "--cnf", "--elaborate", kernel, plain, str(proof)],
                                  stdout=logs["v.out"], stderr=logs["v.err"], stdin=subprocess.DEVNULL)
            procs.append(vp)
            sizes = ([f"--CML_HEAP_SIZE={int(heap_mb)}"] if heap_mb else []) \
                + ([f"--CML_STACK_SIZE={int(stack_mb)}"] if stack_mb else [])
            cp = subprocess.Popen([cake] + sizes + [plain, kernel], stdout=logs["c.out"], stderr=logs["c.err"],
                                  stdin=subprocess.DEVNULL)
            procs.append(cp)
            v_killed = False
            while True:
                if time.monotonic() > deadline:
                    return "checker-timeout"
                v_done, c_done = vp.poll() is not None, cp.poll() is not None
                if v_done and c_done:
                    break
                if c_done:
                    # CakePB ended first. When it accepted, VeriPB has the rest
                    # of the time to end with its own verdict. Otherwise (it
                    # died, it rejected a step, or it never opened the pipe)
                    # VeriPB may wait on the pipe forever.
                    logs["c.out"].seek(0)
                    accepted = "s VERIFIED UNSAT" in [l.strip() for l in text_lines(logs["c.out"].read())]
                    left = max(0.0, deadline - time.monotonic())
                    try:
                        vp.wait(timeout=left if accepted else min(2.0, left))
                    except subprocess.TimeoutExpired:
                        if accepted:
                            return "checker-timeout"
                        vp.kill()
                        vp.wait()
                        v_killed = True
                    break
                if v_done:
                    if vp.returncode != 0:
                        # VeriPB stopped: CakePB's reading of a cut proof says nothing
                        try:
                            cp.wait(timeout=0.5)
                        except subprocess.TimeoutExpired:
                            cp.kill()
                            cp.wait()
                        break
                    try:
                        cp.wait(timeout=max(0.0, deadline - time.monotonic()))
                    except subprocess.TimeoutExpired:
                        return "checker-timeout"
                    break
                time.sleep(0.05)
        finally:
            for q in procs:
                if q.poll() is None:
                    q.kill()
                    q.wait()
        def text(*names):
            out = ""
            for n in names:
                logs[n].seek(0)
                out += logs[n].read()
            return out
        vtext, ctext = text("v.out", "v.err"), text("c.out", "c.err")
        for f in logs.values():
            f.close()
        v_ok = vp.returncode == 0 and "s VERIFIED UNSATISFIABLE" in [l.strip() for l in text_lines(vtext)]
        c_ok = "s VERIFIED UNSAT" in [l.strip() for l in text_lines(ctext)]
        if v_ok and c_ok:
            return "ok"
        # VeriPB's own verdict, unless it stopped because CakePB stopped reading
        piped = "Broken pipe" in vtext or vp.returncode == -13       # SIGPIPE
        if not v_ok and not v_killed and not piped:
            died = checker_died("VeriPB", vp.returncode, vtext)
            if died:
                return died
            tail = [l.strip() for l in text_lines(vtext) if l.strip()]
            return f"FAIL:VeriPB rejected the proof ({(tail[-1] if tail else '')[:160]})"
        if c_ok:
            # CakePB accepted, and VeriPB lost its pipe before its verdict
            return "checker-error:VeriPB ended without its verdict after CakePB accepted"
        died = checker_died("CakePB", cp.returncode, ctext)
        if died:
            return died
        tail = [l.strip() for l in text_lines(ctext) if l.strip()]
        return f"FAIL:CakePB rejected the elaborated proof ({(tail[-1] if tail else '')[:160]})"


def text_lines(t):
    return (t or "").splitlines()


def open_cnf(path):
    """The file as bytes: lines split on newline only, as the solver splits
    them (a carriage return inside a comment does not end it)."""
    p = str(path)
    if p.endswith(".xz"):
        return lzma.open(p, "rb")
    if p.endswith(".gz"):
        return gzip.open(p, "rb")
    return open(p, "rb")


class MalformedCnf(Exception):
    pass


def iter_clauses(cnf):
    """The clauses of a DIMACS file as the solver reads them (kissat's
    rules): a `c` at a token start comments the rest of the line, wherever
    it is on the line and even right after a number; the header is the
    first `p cnf` line; anything else that is not an integer is an error.
    Yields lists of literals as integers; returns the header's variable count."""
    header_vars = 0
    cur: list[int] = []
    with open_cnf(cnf) as f:
        for raw in f:
            line = raw.decode("latin-1")
            i, n = 0, len(line)
            while i < n:
                ch = line[i]
                if ch in " \t\r\n":
                    i += 1
                    continue
                if ch == "\0":
                    raise MalformedCnf("binary data")
                if ch == "c":
                    break                     # comment to the end of the line
                if ch == "p":
                    if header_vars or cur:
                        raise MalformedCnf("second header")
                    parts = line[i:].split()
                    if len(parts) < 4 or parts[1] != "cnf":
                        raise MalformedCnf("bad header")
                    header_vars = int(parts[2])
                    break
                j = i
                if ch == "-":
                    j += 1
                while j < n and line[j].isdigit():
                    j += 1
                tok = line[i:j]
                if tok in ("", "-"):
                    raise MalformedCnf(f"unexpected '{ch}'")
                i = j
                lit = int(tok)                # the solver reads integers: 01 is 1
                if lit == 0:
                    yield cur
                    cur = []
                else:
                    cur.append(lit)
    if cur:
        raise MalformedCnf("trailing zero missing")
    return header_vars


def cnf_to_opb_and_copy(cnf, opb_out, cnf_out, extra_clauses):
    """Write the input as OPB (and as plain CNF) with the extra clauses
    appended; returns (vars, clauses) of the result."""
    n = 0
    with open(opb_out, "w") as o, open(cnf_out, "w") as c:
        o.write("* #variable= 0 #constraint= 0\n")       # fixed below
        c.write("p cnf 0 0\n")
        gen = iter_clauses(cnf)
        header_vars = 0
        while True:
            try:
                cur = next(gen)
            except StopIteration as stop:
                header_vars = stop.value or 0
                break
            n += 1
            o.write(" ".join(f"+1 {'~' if l < 0 else ''}x{abs(l)}" for l in cur) + " >= 1 ;\n")
            c.write(" ".join(map(str, cur)) + " 0\n")
        for clause in extra_clauses:
            n += 1
            o.write(" ".join(f"+1 {'~' if l < 0 else ''}x{abs(l)}" for l in clause) + " >= 1 ;\n")
            c.write(" ".join(map(str, clause)) + " 0\n")
    return header_vars, n


def fix_headers(opb_out, cnf_out, nvars, n):
    for path, header in ((opb_out, f"* #variable= {nvars} #constraint= {n}\n"), (cnf_out, f"p cnf {nvars} {n}\n")):
        with open(path, "r+") as fh:
            body = fh.read().split("\n", 1)[1]
            fh.seek(0)
            fh.write(header + body)
            fh.truncate()


def read_derived(path):
    """The derived clauses, read with the solver's DIMACS rules."""
    gen = iter_clauses(path)
    clauses = []
    while True:
        try:
            clauses.append(next(gen))
        except StopIteration as stop:
            return stop.value or 0, clauses


def run_veripb(veripb, args, timeout):
    """(exit code, stdout lines, the last line of all output, and the
    checker-error reason when VeriPB died instead of answering (n7e))."""
    p = subprocess.run([veripb, *args], capture_output=True, text=True, errors="replace", timeout=timeout)   # no deletions, so the checked-deletion default holds
    lines = [l.strip() for l in (p.stdout or "").splitlines()]
    text = (p.stdout or "") + (p.stderr or "")
    tail = [l.strip() for l in text.splitlines() if l.strip()]
    died = "" if (p.returncode == 0 and any(l.startswith("s VERIFIED") for l in lines)) else checker_died("VeriPB", p.returncode, text)
    return p.returncode, lines, (tail[-1] if tail else ""), died


def veripb_stage(cnf, pbp, derived, veripb, timeout, d):
    """VeriPB reads the stream from F. The stream must refute F, or end with the
    extended formula F' as its checked output. Returns (verdict, F' as CNF): the
    verdict is empty when VeriPB checked F', so that the DRAT stage can follow."""
    # the proof must end in a refutation or in the extended formula as
    # its checked output (lines split on newline only, as VeriPB does;
    # a comment cannot pass as a section line this way, and a second
    # output section fails VeriPB's own parse)
    tail = [l.rstrip("\r") for l in pbp.read_text(errors="replace").rstrip("\n").split("\n")[-4:]]
    concluded_unsat = any(l.startswith("conclusion UNSAT") for l in tail)
    names_output = any(l.startswith("output EQUISATISFIABLE FILE") or l.startswith("output DERIVABLE FILE") for l in tail)
    if not concluded_unsat and not names_output:
        return "FAIL:the structure proof neither refutes nor names the extended formula as its output", None
    dvars, extra = read_derived(derived)
    f_opb, fp_opb, fp_cnf = os.path.join(d, "f.opb"), os.path.join(d, "fprime.opb"), os.path.join(d, "fprime.cnf")
    nvars, n0 = cnf_to_opb_and_copy(cnf, f_opb, os.path.join(d, "f.cnf"), [])
    fix_headers(f_opb, os.path.join(d, "f.cnf"), max(nvars, dvars), n0)
    nvars2, n1 = cnf_to_opb_and_copy(cnf, fp_opb, fp_cnf, extra)
    fix_headers(fp_opb, fp_cnf, max(nvars2, dvars), n1)
    if concluded_unsat:
        code, lines, last, died = run_veripb(veripb, [f_opb, str(pbp)], timeout)
        if code == 0 and "s VERIFIED UNSATISFIABLE" in lines:
            return "ok", None
        if died:
            return died, None
        return f"FAIL:VeriPB rejected the structure proof ({last[:120]})", None
    code, lines, last, died = run_veripb(veripb, [f_opb, str(pbp), fp_opb], timeout)
    if code != 0 or "s VERIFIED NO CONCLUSION" not in lines:
        if died:
            return died, None
        return f"FAIL:VeriPB rejected the structure proof or the extended formula ({last[:120]})", None
    # negative control: the same proof against F' plus one clause the
    # proof never derived must be rejected; this shows VeriPB really
    # compared the output file, whatever the proof's text says
    bad_opb = os.path.join(d, "fprime-bad.opb")
    with open(fp_opb) as src, open(bad_opb, "w") as dst:
        for line in src:
            dst.write(line)
        dst.write(f"+1 x{max(nvars2, dvars) + 1} >= 1 ;\n")
    code, lines, last, _died = run_veripb(veripb, [f_opb, str(pbp), bad_opb], timeout)
    if code == 0 and "s VERIFIED NO CONCLUSION" in lines:
        return "FAIL:VeriPB did not check the extended formula (the proof's output section is not FILE)", None
    return "", fp_cnf


def run_drat(drat, cnf, proof, timeout: float, what: str = "") -> str:
    """drat-trim on (cnf, proof): ok | checker-timeout | FAIL:<why>.

    drat-trim has its own time limit (-t, 40,000 s by default). Past it, it
    prints "s TIMEOUT" and exits 0, which says nothing about the proof. So it
    gets a limit just above the gate's own (the gate's fires first), and its
    timeout line reads as checker-timeout. Before 2026-11-15 a gate allowed
    more than 40,000 s read drat-trim's timeout as a rejection."""
    limit = str(int(math.ceil(timeout)) + 60)
    p = subprocess.run([drat, str(cnf), str(proof), "-t", limit], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, timeout=timeout)
    lines = [l.strip() for l in (p.stdout or "").splitlines()]
    if any(l in ("s VERIFIED", "s ACCEPTED") for l in lines):
        return "ok"
    if "s TIMEOUT" in lines:
        return "checker-timeout"
    return f"FAIL:drat-trim rejected the proof{what}"


def with_units(cnf, out, units):
    """The formula with one unit clause per literal of `units` appended, as
    plain CNF with a header that counts them (drat-trim reads exactly as many
    clauses as the header says)."""
    n = 0
    top = max((abs(u) for u in units), default=0)
    with open(out, "w") as c:
        c.write("p cnf 0 0\n")
        gen = iter_clauses(cnf)
        while True:
            try:
                cur = next(gen)
            except StopIteration as stop:
                top = max(top, stop.value or 0)
                break
            n += 1
            for l in cur:
                if abs(l) > top:
                    top = abs(l)
            c.write(" ".join(map(str, cur)) + " 0\n")
        for u in units:
            n += 1
            c.write(f"{u} 0\n")
    with open(out, "r+") as fh:
        body = fh.read().split("\n", 1)[1]
        fh.seek(0)
        fh.write(f"p cnf {top} {n}\n" + body)
        fh.truncate()


def cut_proof(proof, out, nbytes):
    """The first `nbytes` bytes of the DRAT file (all of it for None) with the
    empty clause added, in the file's own format. A binary proof starts with
    the byte 'a' or holds a zero byte in its first line; a text proof has
    neither."""
    left = nbytes
    head = b""
    last = b""
    with open(proof, "rb") as src, open(out, "wb") as dst:
        while left is None or left > 0:
            block = src.read(1 << 22 if left is None else min(1 << 22, left))
            if not block:
                if left:
                    raise ValueError("the proof is shorter than --proof-bytes")
                break
            if len(head) < (1 << 16):
                head += block[: (1 << 16) - len(head)]
            dst.write(block)
            last = block[-1:]
            if left is not None:
                left -= len(block)
        binary = head[:1] == b"a" or b"\0" in head
        if binary:
            dst.write(b"a\0")
        else:
            if last not in (b"", b"\n"):
                dst.write(b"\n")
            dst.write(b"0\n")


def _env_mb(name):
    """A size in MB from the environment, or None when it is not set."""
    text = os.environ.get(name, "").strip()
    if not text:
        return None
    if not text.isdigit() or int(text) == 0:
        raise ValueError(f"{name} must be a positive number of MB, not {text!r}")
    return int(text)


def check_unsat(cnf, proof, timeout: float = 3600.0, workdir=None, units=None, proof_bytes=None,
                cakepb_heap=None, cakepb_stack=None) -> str:
    """`units` (a list of literals, possibly empty) asks for an answer under
    assumptions: see the module text. `cakepb_heap` and `cakepb_stack` (MB;
    None: SAT_CAKEPB_HEAP_MB and SAT_CAKEPB_STACK_MB, else CakePB's defaults)
    are for a VeriPB proof."""
    cnf, proof = Path(cnf), Path(proof)
    if not proof.is_file():
        return "no-proof"
    if units is None and proof_bytes is not None:
        return "checker-error:proof bytes without units"
    if is_veripb_proof(proof):
        if units is not None:
            return "FAIL:a failed core cannot be checked against one VeriPB proof"
        try:
            heap = cakepb_heap if cakepb_heap is not None else _env_mb("SAT_CAKEPB_HEAP_MB")
            stack = cakepb_stack if cakepb_stack is not None else _env_mb("SAT_CAKEPB_STACK_MB")
        except ValueError as e:
            return f"checker-error:{e}"
        try:
            return check_veripb_proof(cnf, proof, timeout, workdir, heap, stack)
        except subprocess.TimeoutExpired:
            return "checker-timeout"
        except MalformedCnf as e:
            return f"FAIL:malformed CNF ({e})"
        except Exception as e:
            return f"checker-error:{e.__class__.__name__}"
    drat = find_drat_trim()
    pbp = Path(str(proof) + ".pbp")
    derived = Path(str(proof) + ".derived.cnf")
    try:
        if not pbp.is_file():
            if not drat:
                return "no-checker"
            if derived.is_file():
                return "FAIL:derived clauses without a VeriPB proof"
            with tempfile.TemporaryDirectory(prefix="proof-gate-", dir=workdir) as d:
                plain = str(cnf)
                if units is not None:
                    plain = os.path.join(d, "fu.cnf")
                    with_units(cnf, plain, units)
                    cut = os.path.join(d, "cut.drat")
                    cut_proof(proof, cut, proof_bytes)
                    return run_drat(drat, plain, cut, timeout, " under the assumptions")
                if plain.endswith((".xz", ".gz")):
                    plain = os.path.join(d, "f.cnf")
                    with open_cnf(cnf) as src, open(plain, "wb") as dst:
                        shutil.copyfileobj(src, dst)
                return run_drat(drat, plain, proof, timeout)
        if units:
            # the structure proof keeps satisfiability of the formula, not of
            # the formula under these literals (see the module text)
            return "FAIL:a failed core cannot be checked together with a structure proof"
        veripb = find_veripb()
        if not veripb or not drat:
            return "no-checker"
        if not derived.is_file():
            return "FAIL:VeriPB proof without the derived clauses"
        with tempfile.TemporaryDirectory(prefix="proof-gate-", dir=workdir) as d:
            verdict, fp_cnf = veripb_stage(cnf, pbp, derived, veripb, timeout, d)
            if verdict:
                return verdict
            if units is None:
                return run_drat(drat, fp_cnf, proof, timeout, " of the extended formula")
            # an empty core: the formula itself, with the proof cut at the answer
            cut = os.path.join(d, "cut.drat")
            cut_proof(proof, cut, proof_bytes)
            return run_drat(drat, fp_cnf, cut, timeout, " of the extended formula")
    except subprocess.TimeoutExpired:
        return "checker-timeout"
    except MalformedCnf as e:
        return f"FAIL:malformed CNF ({e})"
    except Exception as e:                       # a malformed artifact is a failure, not a crash
        return f"checker-error:{e.__class__.__name__}"


def check_stream(cnf, proof, timeout: float = 3600.0, workdir=None) -> str:
    """The VeriPB stage alone, whatever the solver answered: every line of the
    stream holds and VeriPB checked the extended formula as the stream's output, or
    the stream refutes the input. For a run that stopped, or that ended SATISFIABLE,
    where the search left no refutation to check but the lemmas it wrote can still
    be wrong. Returns ok | FAIL:<why> | no-stream |
    no-checker | checker-timeout | checker-error."""
    cnf, proof = Path(cnf), Path(proof)
    pbp = Path(str(proof) + ".pbp")
    derived = Path(str(proof) + ".derived.cnf")
    if not pbp.is_file():
        return "no-stream"
    veripb = find_veripb()
    if not veripb:
        return "no-checker"
    if not derived.is_file():
        return "FAIL:VeriPB proof without the derived clauses"
    try:
        with tempfile.TemporaryDirectory(prefix="proof-gate-", dir=workdir) as d:
            verdict, _ = veripb_stage(cnf, pbp, derived, veripb, timeout, d)
            return verdict or "ok"
    except subprocess.TimeoutExpired:
        return "checker-timeout"
    except MalformedCnf as e:
        return f"FAIL:malformed CNF ({e})"
    except Exception as e:
        return f"checker-error:{e.__class__.__name__}"


# fake checkers for --selftest: (VeriPB's script, CakePB's script, the verdict)
_FAKES = [
    ("open(K,'w').write('k'); print('s VERIFIED UNSATISFIABLE')",
     "open(K).read(); print('s VERIFIED UNSAT')", "ok"),
    ("open(K,'w').write('k'); print('Caused by: The constraint is not implied by RUP'); sys.exit(1)",
     "open(K).read(); print('c Checking failed for top-level proof step'); sys.exit(0)", "FAIL:VeriPB rejected"),
    ("print('Error: Unexpected token'); sys.exit(1)",
     "open(K).read(); print('s VERIFIED UNSAT')", "FAIL:VeriPB rejected"),
    ("open(K,'w').write('k'); sys.stderr.write('memory allocation of 805306368 bytes failed\\n'); sys.stderr.flush(); os.abort()",
     "open(K).read(); print('c Checking failed')", "checker-error:VeriPB died (memory allocation"),
    ("open(K,'w').write('k'); os.kill(os.getpid(), 9)",
     "open(K).read()", "checker-error:VeriPB killed by signal 9"),
    ("f=open(K,'w'); [f.write('k'*65536) or f.flush() for _ in range(4096)]; print('s VERIFIED UNSATISFIABLE')",
     "sys.stderr.write('CakeML heap space exhausted.\\n'); sys.exit(1)", "checker-error:CakePB died (CakeML heap space exhausted"),
    ("f=open(K,'w'); [f.write('k'*65536) or f.flush() for _ in range(4096)]; print('s VERIFIED UNSATISFIABLE')",
     "f=open(K); f.read(10); print('c Checking failed for top-level proof step starting at line: 3'); sys.exit(0)",
     "FAIL:CakePB rejected"),
    ("open(K,'w').write('k'); print('s VERIFIED UNSATISFIABLE')",
     "open(K).read(); print('c nothing')", "FAIL:CakePB rejected"),
    ("time.sleep(60)", "open(K).read(); print('s VERIFIED UNSAT')", "checker-timeout"),
    # CakePB accepts first, and VeriPB takes its time to end (round 2 of the review)
    ("open(K,'w').write('k'); print('s VERIFIED UNSATISFIABLE'); sys.stdout.flush(); time.sleep(3)",
     "open(K).read(); print('s VERIFIED UNSAT')", "ok"),
    ("open(K,'w').write('k'); print('s VERIFIED UNSATISFIABLE'); sys.stdout.flush(); time.sleep(60)",
     "open(K).read(); print('s VERIFIED UNSAT')", "checker-timeout"),
    ("open(K,'w').write('k')", "open(K).read(); print('s VERIFIED UNSAT')", "FAIL:VeriPB rejected"),
]


def selftest() -> int:
    """The verdicts of check_veripb_proof with fake checkers: each way the two
    can end, ok, a rejection by either, a death of either, a timeout."""
    global find_veripb, find_cakepb
    saved = find_veripb, find_cakepb
    bad = 0
    with tempfile.TemporaryDirectory(prefix="proof-gate-selftest-") as d:
        cnf = os.path.join(d, "f.cnf")
        with open(cnf, "w") as f:
            f.write("p cnf 1 2\n1 0\n-1 0\n")
        proof = os.path.join(d, "p.pbp")
        with open(proof, "w") as f:
            f.write("pseudo-Boolean proof version 3.0\nrup >= 1 ;\noutput NONE ;\nconclusion UNSAT ;\nend pseudo-Boolean proof ;\n")
        try:
            for i, (vs, cs, want) in enumerate(_FAKES):
                paths = []
                for who, body, karg in (("veripb", vs, "sys.argv[4]"), ("cake", cs, "sys.argv[-1]")):
                    path = os.path.join(d, f"{who}{i}")
                    with open(path, "w") as f:
                        f.write(f"#!{sys.executable}\nimport os, sys, time\nK = {karg}\n{body}\n")
                    os.chmod(path, 0o755)
                    paths.append(path)
                find_veripb, find_cakepb = (lambda p=paths[0]: p), (lambda p=paths[1]: p)
                got = check_veripb_proof(cnf, proof, 5.0 if want == "checker-timeout" else 30.0)
                fine = got.startswith(want)
                bad += not fine
                print(f"{'ok  ' if fine else 'BAD '} case {i}: {got[:110]}")
            # CakePB's heap and stack reach its command line, before the two files
            paths = []
            for who, body in (("veripb", "K = sys.argv[4]\nopen(K,'w').write('k'); print('s VERIFIED UNSATISFIABLE')"),
                              ("cake", "K = sys.argv[-1]\nopen(K).read()\n"
                                       "if sys.argv[1:3] == ['--CML_HEAP_SIZE=123', '--CML_STACK_SIZE=45']: print('s VERIFIED UNSAT')")):
                path = os.path.join(d, f"{who}-sizes")
                with open(path, "w") as f:
                    f.write(f"#!{sys.executable}\nimport os, sys, time\n{body}\n")
                os.chmod(path, 0o755)
                paths.append(path)
            find_veripb, find_cakepb = (lambda p=paths[0]: p), (lambda p=paths[1]: p)
            for i, (heap, stack, want) in enumerate([(123, 45, "ok"), (None, None, "FAIL:CakePB rejected")]):
                got = check_veripb_proof(cnf, proof, 30.0, None, heap, stack)
                fine = got.startswith(want)
                bad += not fine
                print(f"{'ok  ' if fine else 'BAD '} sizes {i}: {got[:110]}")
            os.environ["SAT_CAKEPB_HEAP_MB"] = "12x"
            got = check_unsat(cnf, proof, 30.0)
            del os.environ["SAT_CAKEPB_HEAP_MB"]
            fine = got.startswith("checker-error:SAT_CAKEPB_HEAP_MB must be")
            bad += not fine
            print(f"{'ok  ' if fine else 'BAD '} sizes 2: {got[:110]}")
        finally:
            find_veripb, find_cakepb = saved
    print("selftest:", "passed" if bad == 0 else f"{bad} case(s) wrong")
    return 0 if bad == 0 else 1


def main(argv) -> int:
    if argv == ["--selftest"]:
        return selftest()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cnf")
    ap.add_argument("proof")
    ap.add_argument("--timeout", type=float, default=3600.0)
    ap.add_argument("--units", default=None, metavar="LITS",
                    help="an answer under assumptions: the failed core's literals, space-separated "
                         "(an empty string for an empty core)")
    ap.add_argument("--proof-bytes", type=int, default=None,
                    help="with --units: use only this many bytes of the DRAT file")
    ap.add_argument("--cakepb-heap", type=int, default=None, metavar="MB",
                    help="CakePB's heap for a VeriPB proof (--CML_HEAP_SIZE; default CakePB's own, 4 GB)")
    ap.add_argument("--cakepb-stack", type=int, default=None, metavar="MB",
                    help="CakePB's stack for a VeriPB proof (--CML_STACK_SIZE; default CakePB's own, 4 GB)")
    args = ap.parse_args(argv)
    units = None if args.units is None else [int(t) for t in args.units.split()]
    if units is not None and 0 in units:
        ap.error("--units takes literals, not 0")
    r = check_unsat(args.cnf, args.proof, args.timeout, units=units, proof_bytes=args.proof_bytes,
                    cakepb_heap=args.cakepb_heap, cakepb_stack=args.cakepb_stack)
    print(r)
    return 0 if r == "ok" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
