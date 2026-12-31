#!/usr/bin/env python3
"""core_measure.py: how much of a formula does a checked refutation use?
(bead SAT-playground-d96.45; plan/core-measure.md)

An unsatisfiable core is a subset of a formula's clauses that is
unsatisfiable by itself. The proof checker drat-trim checks a proof
backwards from the empty clause, marks the clauses each step needs, and
prints the marked clauses of the formula (-c). For each formula of the
sample this tool

  1. solves the formula at seed 0 with a proof, runs the proof gate with the
     core asked for, and maps the core back to the formula's own clause
     lines (core 1);
  2. solves core 1 alone the same way and takes its core (core 2), and core
     2's (core 3): a first core is not minimal;
  3. writes the formula restricted to the core's variables: every input
     clause over variables of core 1 only, together with core 1;
  4. solves the formula, core 1 and the restricted formula at seeds 0, 1
     and 2 under one work limit.

Every UNSATISFIABLE answer goes through the proof gate before its proof is
removed, and the gate's verdict is recorded with the run. An answer
SATISFIABLE, a rejected or missing proof, or a run that stops without an
answer before its limit is a correctness failure: the formula's folder gets
an ERROR file, and `run` and `report` end with a failure.

Where the solver's structure stage derives clauses before the search, the
DRAT proof is a proof of the input plus those clauses, and so is the core.
A derived clause in a core is kept in the core's file and counted apart.

    python3 tools/core_measure.py selftest
    python3 tools/core_measure.py select
    python3 tools/core_measure.py run --jobs 30 [--resume] [--only PREFIX ...] [--skip PREFIX ...]
    python3 tools/core_measure.py report

`run` can be stopped and started again with --resume: a finished step is not
repeated. Without --resume a formula that another start has claimed is left
alone. The solver is the frozen copy log/core-2026-12-17/sat-solver.
Training formulas of 2025 only; benchmarks/sat-comp-2026 is never read.
"""
from __future__ import annotations

import argparse
import array
import collections
import csv
import hashlib
import json
import math
import multiprocessing
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import live_set       # noqa: E402
import proof_gate     # noqa: E402

SUITE = ROOT / 'benchmarks/sat-comp-2025'
STRUCTURE = ROOT / 'benchmarks/rl/structure_2025.tsv'
PRIOR = ROOT / 'log/abtest-readers14-2025-2026-12-15-15-13-10/default/results.tsv'
SAMPLE = ROOT / 'benchmarks/rl/core_sample_2026-12-17.tsv'
TABLE = ROOT / 'benchmarks/rl/core_measure_2026-12-17.tsv'
RUNS = ROOT / 'benchmarks/rl/core_runs_2026-12-17.tsv'
LOG = ROOT / 'log/core-2026-12-17'

MIN_SECONDS = 120            # the sample: refuted in at least this long on 2026-12-15
PRIMARY_SECONDS = 300        # the set named to the owner; the rest is marked "added"
SEEDS = (0, 1, 2)
ARMS = ('full', 'core1', 'ind')
PREFIX = 12                  # characters of a formula's hash that name its folder
FREE_GB = 60                 # a step does not start with less disk than this
STOP_SIGNALS = (signal.SIGTERM, signal.SIGINT)
MEMORY_DEATH = re.compile(r'memory allocation of .* failed|out[ -]of[ -]memory', re.I)    # the harness's rule
RETRY_JOBS = 4               # runs that are having their second try with more memory, at one time
CAMPAIGN_PROGRAMS = ('sat-solver', 'drat-trim', 'veripb')


class CorrectnessError(Exception):
    """A wrong or unchecked answer: never a measurement."""


class CheckerMemory(Exception):
    """A checker ran out of memory: the check is not finished."""


class Settings:
    """What a run of the pipeline is given. The self-test uses small limits
    and the live build; the measurement the frozen copy."""

    def __init__(self, log=LOG, solver=None, limit=80_000_000_000, wall=3 * 3600,
                 check_wall=7200, compare_wall=3600, solver_mem_mb=16000, retry_mem_mb=30000,
                 check_mem_mb=32000):
        self.log = Path(log)
        self.solver = Path(solver) if solver else self.log / 'sat-solver'
        self.limit = limit                    # work, in ticks, for every solver run
        self.wall = wall                      # a safety net; the work limit comes first
        self.check_wall = check_wall          # a proof check that a core is taken from
        self.compare_wall = compare_wall      # a proof check of a comparison run
        self.solver_mem_mb = solver_mem_mb
        self.retry_mem_mb = retry_mem_mb      # one more try for a run that died on memory (the owner, 2026-11-27)
        self.retry_slots = None               # a semaphore shared by the workers: at most RETRY_JOBS such tries
        self.check_mem_mb = check_mem_mb      # each checker process: VeriPB and drat-trim


# ---------------------------------------------------------------- formulas

def clause_lines(path):
    """The clause lines of a file written by this tool, by the proof gate or
    by drat-trim: one clause a line, the closing zero included."""
    with open(path, 'rb') as f:
        for line in f:
            if line[:1] in (b'p', b'c'):
                continue
            if line.strip():
                yield line


def literals(line):
    tokens = line.split()
    if not tokens or tokens[-1] != b'0':
        raise ValueError(f'not one clause a line: {line[:60]!r}')
    return [int(t) for t in tokens[:-1]]


def key(line):
    """A clause as a set: drat-trim may reorder a clause's literals and drop
    a repeated one."""
    return tuple(sorted(set(literals(line))))


def header_vars(path):
    with open(path, 'rb') as f:
        first = f.readline().split()
    if first[:2] != [b'p', b'cnf']:
        raise ValueError(f'no header in {path}')
    return int(first[2])


def write_cnf(path, nvars, lines):
    """Clause lines under a header that counts them."""
    body = Path(str(path) + '.body')
    n = 0
    with open(body, 'wb') as f:
        for line in lines:
            f.write(line if line.endswith(b'\n') else line + b'\n')
            n += 1
    with open(path, 'wb') as out, open(body, 'rb') as src:
        out.write(f'p cnf {nvars} {n}\n'.encode())
        shutil.copyfileobj(src, out, 1 << 22)
    body.unlink()
    return n


def normalise(source, dest):
    """The input as the solver reads it (proof_gate.iter_clauses has the
    rules), one clause a line, in the file's order. Returns the header's
    variable count and the number of clauses."""
    gen = proof_gate.iter_clauses(source)
    box = {'top': 0}

    def lines():
        while True:
            try:
                clause = next(gen)
            except StopIteration as stop:
                box['vars'] = stop.value or 0
                return
            for lit in clause:
                if abs(lit) > box['top']:
                    box['top'] = abs(lit)
            yield (' '.join(map(str, clause)) + ' 0\n').encode()

    body = Path(str(dest) + '.body')
    n = 0
    with open(body, 'wb') as f:
        for line in lines():
            f.write(line)
            n += 1
    nvars = max(box['vars'], box['top'])
    with open(dest, 'wb') as out, open(body, 'rb') as src:
        out.write(f'p cnf {nvars} {n}\n'.encode())
        shutil.copyfileobj(src, out, 1 << 22)
    body.unlink()
    return nvars, n


def map_core(formula, core):
    """The line numbers (from 0) of the formula's clauses that make up the
    core. Clauses are compared as sets; of two equal clauses the earlier
    ones are taken. Every core clause has to be found."""
    need = collections.Counter(key(line) for line in clause_lines(core))
    total = sum(need.values())
    found = array.array('q')
    for i, line in enumerate(clause_lines(formula)):
        if not need:
            break
        k = key(line)
        c = need.get(k)
        if c:
            found.append(i)
            if c == 1:
                del need[k]
            else:
                need[k] = c - 1
    if need:
        raise ValueError(f'{sum(need.values())} of {total} core clauses are not in the formula')
    return found


def variables_of(path, nvars):
    """A flag for each variable that occurs in the file, and how many do."""
    flags = bytearray(nvars + 1)
    for line in clause_lines(path):
        for t in line.split()[:-1]:
            flags[abs(int(t))] = 1
    return flags, sum(flags)


def load(path):
    """A record, or None when there is none or it was cut off while being
    written: the step is then not finished."""
    try:
        return json.loads(Path(path).read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return None


def save(path, value):
    """A record appears whole or not at all."""
    tmp = path.with_name(path.name + '.tmp')
    tmp.write_text(json.dumps(value))
    os.replace(tmp, path)


def load_origin(path):
    a = array.array('q')
    with open(path, 'rb') as f:
        a.frombytes(f.read())
    return a


def save_origin(path, a):
    with open(path, 'wb') as f:
        a.tofile(f)


# ------------------------------------------------------------ solver, gate

PENDING_STOP = []


def on_stop(signum, frame):
    """A worker's stop handler. live_set.stop_all takes the launcher's lock;
    a worker has one thread, so when the lock is held the signal came in the
    middle of live_set.Proc registering or releasing a process. The stop is
    then made by `launch` as soon as that is done."""
    if live_set.ACTIVE_LOCK.locked():
        PENDING_STOP.append(signum)
        return
    live_set.stop_all(signum, frame)


def launch(cmd, out, mem_mb, wall, env=None):
    """One command in a process group of its own under a memory limit:
    (exit code, seconds, timed out)."""
    proc = live_set.Proc(cmd, out, mem_mb, env)
    if PENDING_STOP:
        live_set.stop_all(PENDING_STOP[0], None)
    result = proc.wait(wall)
    if PENDING_STOP:
        live_set.stop_all(PENDING_STOP[0], None)
    return result


def classify(printed, code, timed_out, memory, work, limit):
    """A run's status from the answer lines it printed and the way it ended.
    What a run printed is judged first, whatever the run did after it: the
    solver stopped by a signal prints its work and no answer line, so only a
    run without an answer line can be a plain WALL or MEMORY.

    SATISFIABLE    a contradiction on these formulas
    UNSATISFIABLE  the answer and the solver's own end; the gate checks it
    LIMIT          UNKNOWN at or past the work limit
    WALL, MEMORY   the safety net or the memory limit ended the run; an answer
                   UNSATISFIABLE it had printed is still checked
    ERROR          two answer lines, an unknown word, UNKNOWN with work left,
                   or an end that is none of the solver's own"""
    if 'SATISFIABLE' in printed:
        return 'SATISFIABLE'
    if len(printed) > 1 or (printed and printed[0] not in ('UNSATISFIABLE', 'UNKNOWN')):
        return 'ERROR'
    answer = printed[0] if printed else None
    if answer == 'UNKNOWN' and (work is None or work < limit):
        return 'ERROR'
    if timed_out:
        return 'WALL'
    if memory:
        return 'MEMORY'
    if answer is None or live_set.EXIT_OF[answer] != code or work is None:
        return 'ERROR'
    return 'LIMIT' if answer == 'UNKNOWN' else answer


def premature(row):
    """The run said UNKNOWN before its work limit: it gave up with budget left."""
    return row.get('answer') == 'UNKNOWN' and (row.get('work') is None or row['work'] < row['limit'])


def wrong(row):
    """A run's record is a correctness failure. It is asked of every record,
    one read back from an earlier start too: that start may have judged its
    run by an older rule, but it wrote down what the run printed."""
    return (row['status'] in ('SATISFIABLE', 'ERROR') or row.get('answer') == 'SATISFIABLE'
            or 'SATISFIABLE' in row.get('printed', ()) or premature(row))


def died_on_memory(text, code, timed_out):
    """The harness's rule (tools/feature_ablation.py): the allocator's line
    in the output and an end that is none of the solver's own."""
    return not timed_out and code not in live_set.EXIT_OF.values() and bool(MEMORY_DEATH.search(text))


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def free_gb(path):
    s = os.statvfs(path)
    return s.f_bavail * s.f_frsize / 1e9


def solve(directory, cnf, seed, cfg):
    """One solver run with its proof files in `directory`. The proof of an
    UNSATISFIABLE answer stays until the gate has seen it. A finished run is
    read back, not repeated, as long as it was a run on this very file; a
    run whose answer was never checked and whose proof is gone is made
    again. A run that is made again loses the verdict and the core of the
    run before it: a verdict belongs to one proof."""
    record = directory / 'run.json'
    proof = directory / 'proof'
    sides = (proof, Path(str(proof) + '.pbp'), Path(str(proof) + '.derived.cnf'))
    earlier = load(record)
    read = digest(cnf)
    if (earlier and earlier.get('input', read) == read       # a record of the first start names no file
            and earlier['status'] != 'ERROR'                 # a run that broke is made again, never read back
            and (earlier.get('answer') != 'UNSATISFIABLE' or proof.is_file() or load(directory / 'gate.json'))):
        return earlier
    directory.mkdir(parents=True, exist_ok=True)
    if free_gb(directory) < FREE_GB:
        raise RuntimeError(f'less than {FREE_GB} GB of disk left')
    for p in (*sides, directory / 'out', record, directory / 'gate.json', directory / 'core.origin', directory / 'core.cnf'):
        p.unlink(missing_ok=True)
    env = live_set.child_env()
    env['SAT_LIMIT_TICKS'] = str(cfg.limit)
    cmd = [cfg.solver, f'--seed={seed}', cnf, proof]
    mem_mb, first = cfg.solver_mem_mb, None
    code, seconds, timed_out = launch(cmd, str(directory / 'out'), mem_mb, cfg.wall, env)
    text = (directory / 'out').read_text(errors='replace')
    if died_on_memory(text, code, timed_out) and cfg.retry_mem_mb > mem_mb and not live_set.STATUS.findall(text):
        # the standing rule: a run that dies on memory is run once more with 30 GB.
        # Not when it had printed an answer line: what a run printed is judged as
        # it stands (a second try would put new output in the place of it)
        first = dict(mem_mb=mem_mb, exit=code, seconds=round(seconds, 3))
        for p in (*sides, directory / 'out'):
            p.unlink(missing_ok=True)
        mem_mb = cfg.retry_mem_mb
        if cfg.retry_slots:
            cfg.retry_slots.acquire()
        try:
            code, seconds, timed_out = launch(cmd, str(directory / 'out'), mem_mb, cfg.wall, env)
        finally:
            if cfg.retry_slots:
                cfg.retry_slots.release()
        text = (directory / 'out').read_text(errors='replace')
    said = live_set.read_solver_output(text)
    printed = live_set.STATUS.findall(text)
    answer = printed[0] if len(printed) == 1 else None
    row = dict(seed=seed, seconds=round(seconds, 3), exit=code, answer=answer, printed=printed, work=said.get('work'),
               conflicts=said.get('conflicts'), stage_clauses=said.get('stage_clauses'),
               split=said.get('split'), limit=cfg.limit, input=read, mem_mb=mem_mb)
    if first:
        row['first_try'] = first
    row['status'] = classify(printed, code, timed_out, died_on_memory(text, code, timed_out), row['work'], cfg.limit)
    if earlier and earlier.get('input', read) == read and (earlier['status'], earlier['work']) != (row['status'], row['work']):
        row['earlier'] = [earlier['status'], earlier['work']]       # the same run twice should be the same run
    if answer != 'UNSATISFIABLE' or row['status'] == 'ERROR':
        for p in sides:                       # an answer UNSATISFIABLE keeps its proof for the gate, at a limit too
            p.unlink(missing_ok=True)
    save(record, row)
    return row


DRAT_CORE = ('clauses in core', 'lemmas in core')


def limited_veripb(cfg, work):
    """VeriPB as the gate's stage calls it, in a process group of its own and
    under the checker's memory limit."""
    def run(veripb, args, timeout):
        out = work / 'veripb.out'
        code, _, timed_out = launch([veripb, *args], str(out), cfg.check_mem_mb, timeout)
        if timed_out:
            raise subprocess.TimeoutExpired(veripb, timeout)
        text = out.read_text(errors='replace')
        if code != 0 and MEMORY_DEATH.search(text):
            raise CheckerMemory('VeriPB')
        lines = [l.strip() for l in text.splitlines()]
        tail = [l for l in lines if l]
        # the gate's runner returns a fourth value since n7e: the
        # checker-error reason when VeriPB died instead of answering
        died = '' if (code == 0 and any(l.startswith('s VERIFIED') for l in lines)) \
            else proof_gate.checker_died('VeriPB', code, text)
        return code, lines, (tail[-1] if tail else ''), died
    return run


def gate_core(directory, parent, parent_origin, out, cfg, wall, keep_cnf=True):
    """The proof gate on the run in `directory`, with the core asked for.

    `parent` is the plain file the solver read. With a structure proof the
    gate's first stage (VeriPB) checks the derived clauses and hands back the
    extended formula: the parent's lines, then the derived clauses. drat-trim
    then checks the DRAT proof against that formula and prints its core. The
    core goes to `out`.cnf (the parent's lines in their order, then the
    derived clauses used; removed again without `keep_cnf`) with `out`.origin
    beside it: for each line the number of the input clause it is, or -1 for
    a derived clause. `parent_origin` is the parent's own such file, None for
    the input.

    Returns the gate's record; the proof files are removed."""
    record = directory / 'gate.json'
    proof = directory / 'proof'
    pbp = Path(str(proof) + '.pbp')
    derived = Path(str(proof) + '.derived.cnf')
    row = load(record)
    if row is not None:                       # the verdict on this run's proof (solve removes it with the run)
        for p in (proof, pbp, derived):
            p.unlink(missing_ok=True)
        return row
    work = directory / 'gate'
    if work.exists():
        shutil.rmtree(work)
    work.mkdir()
    row = {}
    try:
        row.update(check(proof, pbp, derived, parent, work, cfg, wall))
        if row['verdict'] == 'ok':
            n_parent = sum(1 for _ in clause_lines(parent))
            formula = Path(row.pop('formula'))
            found = map_core(formula, work / 'core.cnf')
            origin_in = load_origin(parent_origin) if parent_origin else None
            origin = array.array('q')
            chosen = set(found)

            def lines():
                for i, line in enumerate(clause_lines(formula)):
                    if i in chosen:
                        origin.append(-1 if i >= n_parent else (origin_in[i] if origin_in is not None else i))
                        yield line

            nvars = header_vars(formula)
            core_cnf = Path(str(out) + '.cnf')
            n = write_cnf(core_cnf, nvars, lines())
            save_origin(Path(str(out) + '.origin'), origin)
            _, used = variables_of(core_cnf, nvars)
            if not keep_cnf:
                core_cnf.unlink()
            row.update(parent_clauses=n_parent, formula_clauses=n_parent + row['derived'], core_clauses=n,
                       core_input=sum(1 for o in origin if o >= 0), core_derived=sum(1 for o in origin if o < 0),
                       core_vars=used, nvars=nvars)
    except subprocess.TimeoutExpired:
        row['verdict'] = 'checker-timeout'
    except CheckerMemory:
        row['verdict'] = 'checker-memory'
    finally:
        shutil.rmtree(work, ignore_errors=True)
    row.pop('formula', None)
    row['wall'] = wall
    save(record, row)                         # the verdict first: a stop here leaves a checked run, not an unchecked one
    for p in (proof, pbp, derived):
        p.unlink(missing_ok=True)
    return row


def check(proof, pbp, derived, parent, work, cfg, wall):
    """Both stages of the gate. Returns the verdict, the number of derived
    clauses, the checked formula's path and drat-trim's own counts."""
    drat, veripb = proof_gate.find_drat_trim(), proof_gate.find_veripb()
    if not drat or not veripb:
        return dict(verdict='no-checker')
    if not proof.is_file():
        return dict(verdict='no-proof')
    n_derived = 0
    formula = parent
    if pbp.is_file():
        if not derived.is_file():
            return dict(verdict='FAIL:VeriPB proof without the derived clauses')
        # this worker runs one check at a time, so the stage's runner can be
        # replaced for the whole process
        proof_gate.run_veripb = limited_veripb(cfg, work)
        verdict, extended = proof_gate.veripb_stage(parent, pbp, derived, veripb, wall, str(work))
        if verdict == 'ok':
            return dict(verdict='pass-refuted')        # the stage refuted the input: checked, and no core
        if verdict:
            return dict(verdict=verdict)
        formula = Path(extended)
        n_derived = len(proof_gate.read_derived(derived)[1])
    elif derived.is_file():
        return dict(verdict='FAIL:derived clauses without a VeriPB proof')
    core = work / 'core.cnf'
    cmd = [drat, formula, proof, '-t', str(int(wall) + 60), '-c', core]
    code, seconds, timed_out = launch(cmd, str(work / 'drat.out'), cfg.check_mem_mb, wall)
    text = (work / 'drat.out').read_text(errors='replace')
    lines = [l.strip() for l in text.splitlines()]
    row = dict(derived=n_derived, formula=str(formula), check_seconds=round(seconds, 1))
    if timed_out or 's TIMEOUT' in lines:
        row['verdict'] = 'checker-timeout'
    elif any(l.startswith('c MEMOUT') or 'failed to reallocate' in l for l in lines):
        row['verdict'] = 'checker-memory'     # drat-trim says so and exits 0
    elif any(l in ('s VERIFIED', 's ACCEPTED') for l in lines) and core.is_file():
        row['verdict'] = 'ok'
        for l in lines:                 # "c 12 of 34 clauses in core", "c 5 of 99 lemmas in core using ..."
            parts = l.split()
            for what in DRAT_CORE:
                if what in l and len(parts) >= 5 and parts[2] == 'of':
                    name = what.split()[0]
                    row[f'drat_core_{name}'], row[f'drat_{name}'] = int(parts[1]), int(parts[3])
    else:
        row['verdict'] = f'FAIL:drat-trim did not verify the proof (exit {code})'
    return row


FIRST_WALLS = dict(core=7200, compare=3600)           # the checks' time limits in the first run of the sample
VERIFIED = ('ok', 'pass-refuted')
UNFINISHED = ('checker-timeout', 'checker-memory')     # neither confirmed nor rejected


def answered(directory, cnf, origin, seed, cfg, out=None, wall=None):
    """A run and, for an UNSATISFIABLE answer, its proof check. Every formula
    given here has no model, so an answer SATISFIABLE is a contradiction.
    Returns the run's record and the gate's (None without an answer).

    A check that ran out of time is made again when this start gives it more
    time than it had: the run is made again for its proof, and checked."""
    wall = wall or cfg.compare_wall
    old = load(directory / 'gate.json')
    if (old and old.get('verdict') == 'checker-timeout'
            and wall > old.get('wall', FIRST_WALLS['core' if out is not None else 'compare'])):
        (directory / 'gate.json').unlink()
    row = solve(directory, cnf, seed, cfg)
    if wrong(row):
        raise CorrectnessError(f'{directory.name}: {row["status"]} (answer {row["answer"]}, exit {row["exit"]})')
    if row['answer'] != 'UNSATISFIABLE':
        return row, None
    # an answer UNSATISFIABLE is checked even when the run then hung to the
    # wall limit or died: the status says whether it counts as a measurement
    if row.get('split'):
        # the control split's proofs are not checked by any run we have
        raise CorrectnessError(f'{directory.name}: an answer of the control split cannot be checked')
    gate = gate_core(directory, cnf, origin, out or directory / 'core', cfg, wall, keep_cnf=out is not None)
    if gate['verdict'] not in VERIFIED + UNFINISHED:
        raise CorrectnessError(f'{directory.name}: {gate["verdict"]}')
    return row, gate


# ---------------------------------------------------------------- pipeline

def restrict(inp, core_cnf, core_origin, dest):
    """The input restricted to the core's variables: every input clause whose
    variables all occur in the core, in the input's order, then the core's
    derived clauses. The core is a subset of it. `dest` gets its origin file
    too."""
    nvars = header_vars(core_cnf)
    flags, _ = variables_of(core_cnf, nvars)
    origin = load_origin(core_origin)
    mine = array.array('q')

    def lines():
        for i, line in enumerate(clause_lines(inp)):
            if all(flags[abs(int(t))] for t in line.split()[:-1]):
                mine.append(i)
                yield line
        for o, line in zip(origin, clause_lines(core_cnf)):
            if o < 0:
                mine.append(-1)
                yield line

    write_cnf(dest, nvars, lines())
    save_origin(dest.with_suffix('.origin'), mine)
    return dict(input=sum(1 for o in mine if o >= 0), derived=sum(1 for o in mine if o < 0))


def step(path, make):
    value = load(path)
    if value is None:
        value = make()
        save(path, value)
    return value


def measure(source, d, cfg):
    """All steps for one formula, in the folder `d`. Returns a note; raises
    CorrectnessError on a wrong or uncheckable answer."""
    d.mkdir(parents=True, exist_ok=True)
    inp = d / 'input.cnf'

    def read_input():
        nvars, n = normalise(source, inp)
        _, used = variables_of(inp, nvars)
        return dict(nvars=nvars, clauses=n, vars_used=used)

    step(d / 'input.json', read_input)
    if not inp.is_file():                       # a folder cleaned after an earlier end
        normalise(source, inp)

    # the formula at seed 0, and the core of its proof
    full, gate = answered(d / 'full-s0', inp, None, 0, cfg, out=d / 'core1', wall=cfg.check_wall)
    if full['status'] != 'UNSATISFIABLE':
        return f"no refutation at seed 0: {full['status']}"
    if gate['verdict'] != 'ok':
        return f"no core: {gate['verdict']}"
    core1 = d / 'core1.cnf'
    made = load(d / 'ind.json')
    if not (made and made.get('core') == digest(core1) and (d / 'ind.origin').is_file() and (d / 'ind.cnf').is_file()):
        save(d / 'ind.json', dict(restrict(inp, core1, d / 'core1.origin', d / 'ind.cnf'), core=digest(core1)))

    # core 1 alone, with its own core
    _, gate1 = answered(d / 'core1-s0', core1, d / 'core1.origin', 0, cfg, out=d / 'core2', wall=cfg.check_wall)

    # the three formulas side by side at every seed, each answer checked
    files = dict(full=(inp, None), core1=(core1, d / 'core1.origin'), ind=(d / 'ind.cnf', d / 'ind.origin'))
    for seed in SEEDS:
        for arm in ARMS:
            if seed == 0 and arm in ('full', 'core1'):
                continue
            cnf, origin = files[arm]
            answered(d / f'{arm}-s{seed}', cnf, origin, seed, cfg)

    # one more round of trimming
    if gate1 and gate1['verdict'] == 'ok':
        answered(d / 'core2-s0', d / 'core2.cnf', d / 'core2.origin', 0, cfg, out=d / 'core3', wall=cfg.check_wall)
    return 'ok'


def folder(stem, cfg):
    return cfg.log / stem[:PREFIX]


def sample():
    with SAMPLE.open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def worker(core, stems, cfg):
    # a stopped worker takes its solver or checker with it
    for sig in STOP_SIGNALS:
        signal.signal(sig, on_stop)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, STOP_SIGNALS)
    os.sched_setaffinity(0, {core})
    for stem in stems:
        d = folder(stem, cfg)
        d.mkdir(parents=True, exist_ok=True)
        if (d / 'DONE').is_file():
            continue
        try:
            fd = os.open(d / 'CLAIM', os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, f'{os.getpid()}\n'.encode())
            os.close(fd)
        except FileExistsError:
            continue
        try:
            note = measure(SUITE / (stem + '.cnf.xz'), d, cfg)
            (d / 'DONE').write_text(note + '\n')
            print(f'[core {core}] {stem[:PREFIX]} {note}', flush=True)
        except Exception:
            (d / 'ERROR').write_text(traceback.format_exc())
            print(f'[core {core}] {stem[:PREFIX]} ERROR', flush=True)


def busy(cfg):
    """The process numbers of other `run` commands of this tool, and of
    solvers and checkers at work in the measurement's folder (a worker that
    was killed outright can leave one behind)."""
    me, found, log = os.getpid(), [], str(cfg.log).encode()
    for p in Path('/proc').iterdir():
        if not p.name.isdigit() or int(p.name) == me:
            continue
        try:
            cmd = (p / 'cmdline').read_bytes().split(b'\0')
        except OSError:
            continue
        tool = any(c.endswith(b'core_measure.py') for c in cmd) and b'run' in cmd
        child = os.path.basename(cmd[0]).decode(errors='replace') in CAMPAIGN_PROGRAMS and any(log in c for c in cmd)
        if tool or child:
            found.append(int(p.name))
    return found


def run(jobs, cores, only, skip=(), resume=False, check_wall=None, compare_wall=None):
    """Two starts never share a formula: a formula's folder is claimed by the
    first worker that takes it, and a claim is only ever cleared by --resume,
    which is refused while another start, or a solver or checker of one, is
    alive."""
    cfg = Settings()
    cfg.check_wall, cfg.compare_wall = check_wall or cfg.check_wall, compare_wall or cfg.compare_wall
    if resume and busy(cfg):
        raise SystemExit(f'--resume while another start is at work (process {busy(cfg)[0]})')
    if not cfg.solver.is_file():
        raise SystemExit(f'no frozen solver at {cfg.solver}')
    digest = hashlib.sha256(cfg.solver.read_bytes()).hexdigest()
    print(f'solver {cfg.solver} sha256 {digest} limit {cfg.limit} ticks, checks {cfg.check_wall} s '
          f'(a core) and {cfg.compare_wall} s (a comparison run)', flush=True)
    rows = sample()
    if only:
        rows = [r for r in rows if any(r['stem'].startswith(p) for p in only)]
    rows = [r for r in rows if not any(r['stem'].startswith(p) for p in skip)]
    if not rows:
        raise SystemExit('no formula of the sample to run')
    # the longest first, so that the tail of the run is short
    rows.sort(key=lambda r: -float(r['prior_seconds']))
    stems = [r['stem'] for r in rows]
    if resume:                               # the claims, errors and verdicts of a start that has ended
        for stem in stems:
            for name in ('CLAIM', 'ERROR', 'DONE'):
                (folder(stem, cfg) / name).unlink(missing_ok=True)
    # workers are started with the stop signals held back, so that none of
    # them runs with this process's handler
    signal.pthread_sigmask(signal.SIG_BLOCK, STOP_SIGNALS)
    cfg.retry_slots = multiprocessing.BoundedSemaphore(RETRY_JOBS)
    procs = [multiprocessing.Process(target=worker, args=(core, stems, cfg)) for core in cores[:jobs]]
    for p in procs:
        p.start()

    def stop(signum, _frame):
        for p in procs:
            if p.is_alive():
                p.terminate()                # SIGTERM: the worker stops its child's group and exits
        for p in procs:
            p.join()
        sys.stdout.flush()
        os._exit(128 + signum)

    for sig in STOP_SIGNALS:
        signal.signal(sig, stop)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, STOP_SIGNALS)
    for p in procs:
        p.join()
    errors = [s[:PREFIX] for s in stems if (folder(s, cfg) / 'ERROR').is_file()]
    undone = [s[:PREFIX] for s in stems if not (folder(s, cfg) / 'DONE').is_file()]
    print(f'finished: {len(stems) - len(undone)} of {len(stems)} formulas, errors {errors}', flush=True)
    return 1 if errors or undone else 0


# ------------------------------------------------------------------ sample

def select():
    """The sample, fixed before any core is looked at: training formulas of
    2025 that the default refuted by search in MIN_SECONDS or more in the
    run of 2026-12-15 (seed 0, 1,800 s)."""
    with STRUCTURE.open() as f:
        structure = {r['stem']: r for r in csv.DictReader(f, delimiter='\t')}
    with PRIOR.open() as f:
        prior = list(csv.DictReader(f, delimiter='\t'))
    unsolved = collections.Counter(structure[r['instance']]['family'] for r in prior if r['result'] == 'TIMEOUT')
    rows = []
    for r in prior:
        s = structure[r['instance']]
        if (r['result'] != 'UNSATISFIABLE' or s['split'] != 'train' or float(r['time_s']) < MIN_SECONDS
                or int(r['conflicts']) == 0):
            continue
        rows.append(dict(stem=r['instance'], family=s['family'], vars=s['vars'], clauses=s['clauses'],
                         prior_seconds=r['time_s'], prior_conflicts=r['conflicts'], prior_work=r['work'],
                         prior_check=r['verified'],
                         group='primary' if float(r['time_s']) >= PRIMARY_SECONDS else 'added',
                         family_unsolved_2025=unsolved[s['family']]))
    rows.sort(key=lambda r: r['stem'])
    if len({r['stem'][:PREFIX] for r in rows}) != len(rows):
        raise SystemExit('two formulas share a folder name')
    with SAMPLE.open('w') as f:
        w = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    print(f'{len(rows)} formulas ({sum(r["group"] == "primary" for r in rows)} primary) -> {SAMPLE}')


# ------------------------------------------------------------------ report

def geomean(values):
    return math.exp(sum(math.log(v) for v in values) / len(values)) if values else None


def run_records(d):
    """Every run of a formula with its gate record: (arm, seed) -> (run, gate)."""
    names = [(arm, seed) for arm in ARMS for seed in SEEDS] + [('core2', 0)]
    return {(arm, seed): (load(d / f'{arm}-s{seed}/run.json'), load(d / f'{arm}-s{seed}/gate.json'))
            for arm, seed in names}


def failures(d, records):
    """What makes a formula's records a correctness failure."""
    bad = []
    if (d / 'ERROR').is_file():
        bad.append('ERROR file: ' + (d / 'ERROR').read_text().strip().splitlines()[-1][:160])
    for (arm, seed), (x, g) in records.items():
        if not x:
            continue
        if wrong(x):
            bad.append(f'{arm} seed {seed}: {x["status"]}, answer {x.get("answer")}')
        elif x.get('answer') == 'UNSATISFIABLE':
            if not g and (d / f'{arm}-s{seed}/proof').is_file():
                continue                     # the check has not been made yet: a run in progress
            if not g:
                bad.append(f'{arm} seed {seed}: UNSATISFIABLE without a gate record')
            elif g['verdict'] not in VERIFIED + UNFINISHED:
                bad.append(f'{arm} seed {seed}: {g["verdict"]}')
    return bad


def overlap(d, n_input):
    """How far the cores of the full formula at the three seeds agree, on
    input clauses: the size of their common part and of their union."""
    paths = [d / 'core1.origin'] + [d / f'full-s{seed}/core.origin' for seed in SEEDS[1:]]
    if not n_input or not all(p.is_file() for p in paths):
        return {}
    marks = bytearray(n_input)
    for bit, p in enumerate(paths):
        for o in load_origin(p):
            if o >= 0:
                marks[o] |= 1 << bit
    hist = collections.Counter(marks)
    every = (1 << len(paths)) - 1
    return dict(cores_common=hist[every], cores_union=n_input - hist[0])


def ratio(records, arm, verified):
    """The arm's work over the full formula's, seed by seed, as a geometric
    mean over the seeds where both runs answered (with `verified`: where both
    answers passed their check), and the number of those seeds."""
    pairs = []
    for seed in SEEDS:
        (a, ga), (b, gb) = records[arm, seed], records['full', seed]
        if not (a and b and a['status'] == b['status'] == 'UNSATISFIABLE'):
            continue
        if verified and not (ga and gb and ga['verdict'] in VERIFIED and gb['verdict'] in VERIFIED):
            continue
        pairs.append(a['work'] / b['work'])
    return geomean(pairs), len(pairs)


def share(part, whole):
    return f'{100 * part / whole:.1f}' if isinstance(part, int) and whole else ''


def formula_row(r, cfg):
    d = folder(r['stem'], cfg)
    records = run_records(d)
    row = dict(formula=r['stem'], family=r['family'], group=r['group'],
               family_unsolved_2025=r['family_unsolved_2025'],
               note=(d / 'DONE').read_text().strip() if (d / 'DONE').is_file() else 'not finished')
    inp = load(d / 'input.json') or {}
    row.update(input_clauses=inp.get('clauses'), input_vars=inp.get('vars_used'))
    gates = {1: records['full', 0][1], 2: records['core1', 0][1], 3: records['core2', 0][1]}
    for k, g in gates.items():
        ok = g and g.get('verdict') == 'ok'
        row[f'core{k}_input'] = g['core_input'] if ok else ''
        row[f'core{k}_derived'] = g['core_derived'] if ok else ''
        row[f'core{k}_vars'] = g['core_vars'] if ok else ''
    g = gates[1] if gates[1] and gates[1].get('verdict') == 'ok' else {}
    # the time limit of the check the core came from: 7,200 s in the first run, more in a later one
    row['core_check_limit'] = (gates[1] or {}).get('wall', FIRST_WALLS['core']) if gates[1] else ''
    row['derived'] = g.get('derived', '')
    row['lemmas'] = g.get('drat_lemmas', '')
    row['core_lemmas'] = g.get('drat_core_lemmas', '')
    row['restricted_input'] = (load(d / 'ind.json') or {}).get('input', '')
    row.update(overlap(d, inp.get('clauses')) or dict(cores_common='', cores_union=''))
    row['core1_share'] = share(row['core1_input'], row['input_clauses'])
    row['core2_share'] = share(row['core2_input'], row['input_clauses'])
    row['core3_share'] = share(row['core3_input'], row['input_clauses'])
    row['core1_var_share'] = share(row['core1_vars'], row['input_vars'])
    row['restricted_share'] = share(row['restricted_input'], row['input_clauses'])
    row['core_lemma_share'] = share(row['core_lemmas'], row['lemmas'])
    row['cores_common_share'] = share(row['cores_common'], row['input_clauses'])
    row['cores_union_share'] = share(row['cores_union'], row['input_clauses'])
    for arm in ('core1', 'ind'):
        for verified in (False, True):
            value, n = ratio(records, arm, verified)
            name = f'{arm}_work_ratio' + ('_checked' if verified else '')
            row[name] = f'{value:.3f}' if value else ''
            row[name + '_seeds'] = n
    return row, records, failures(d, records)


def report():
    cfg = Settings()
    rows, runs_out, bad = [], [], []
    for r in sample():
        row, records, wrong = formula_row(r, cfg)
        rows.append(row)
        bad += [(r['stem'][:PREFIX], w) for w in wrong]
        for (arm, seed), (x, g) in records.items():
            if x:
                runs_out.append(dict(formula=r['stem'], family=r['family'], arm=arm, seed=seed, status=x['status'],
                                     check=g['verdict'] if g else ('pending' if x.get('answer') == 'UNSATISFIABLE' else ''),
                                     work=x['work'], conflicts=x.get('conflicts'),
                                     seconds=x['seconds'], check_seconds=g.get('check_seconds', '') if g else '',
                                     stage_clauses=x.get('stage_clauses'),
                                     core_input=g.get('core_input', '') if g else '',
                                     second_try_mb=x.get('mem_mb', '') if x.get('first_try') else '',
                                     differs_from_first_run='yes' if x.get('earlier') else ''))
    at_work = busy(cfg)
    if at_work:
        # a start is rewriting records: what is read now is a state in between
        print(f'a start of this tool is at work (process {at_work[0]}): the tables are not written')
    for path, data in ((TABLE, rows), (RUNS, runs_out)):
        if data and not at_work:
            with path.open('w') as f:
                w = csv.DictWriter(f, fieldnames=data[0].keys(), delimiter='\t', lineterminator='\n')
                w.writeheader()
                w.writerows(data)
    done = [r for r in rows if r['core1_share']]
    print(f'{len(rows)} formulas in the sample, a core for {len(done)}')
    print(f"{'formula':34} {'family':18} {'clauses':>9} {'core1%':>6} {'core3%':>6} {'vars%':>6} {'restr%':>6} "
          f"{'lemma%':>6} {'common%':>7} {'core/full':>10} {'restr/full':>10}")
    for r in sorted(done, key=lambda r: float(r['core1_share'])):
        print(f"{r['formula'][33:33 + 34]:34} {r['family'][:18]:18} {r['input_clauses']:>9} {r['core1_share']:>6} "
              f"{r['core3_share']:>6} {r['core1_var_share']:>6} {r['restricted_share']:>6} {r['core_lemma_share']:>6} "
              f"{r['cores_common_share']:>7} {r['core1_work_ratio']:>7}({r['core1_work_ratio_seeds']}) "
              f"{r['ind_work_ratio']:>7}({r['ind_work_ratio_seeds']})")
    for r in rows:
        if not r['core1_share']:
            print(f"{r['formula'][33:33 + 34]:34} {r['family'][:18]:18} {r['note']}")
    answers = [x for x in runs_out if x['status'] == 'UNSATISFIABLE']
    print(f"runs {len(runs_out)}: answers UNSATISFIABLE {len(answers)}, "
          f"checks passed {sum(x['check'] in VERIFIED for x in answers)}, "
          f"checks not finished {sum(x['check'] in UNFINISHED for x in answers)}, "
          f"checks not made yet {sum(x['check'] == 'pending' for x in answers)}, "
          f"at the work limit {sum(x['status'] == 'LIMIT' for x in runs_out)}, "
          f"at the wall limit {sum(x['status'] == 'WALL' for x in runs_out)}, "
          f"died on memory in both tries {sum(x['status'] == 'MEMORY' for x in runs_out)}, "
          f"answered in a second try with more memory {sum(bool(x['second_try_mb']) for x in runs_out)}, "
          f"a second run that differs from the first {sum(bool(x['differs_from_first_run']) for x in runs_out)}")
    print(f'correctness failures: {len(bad)}')
    for name, what in bad:
        print(f'  {name} {what}')
    return 1 if bad else 0


# ---------------------------------------------------------------- selftest

TOY = [[1, 2], [1, -2], [-1, 3], [-1, -3], [-3, 4], [-4, 5], [-5, 6]]


def selftest():
    live = ROOT / 'solver/13-kissat-rs/target/release/sat-solver'
    with tempfile.TemporaryDirectory(prefix='core-selftest-') as tmp:
        tmp = Path(tmp)

        # 1. reading: clauses over several lines, a comment, a repeated literal
        raw = tmp / 'raw.cnf'
        raw.write_text('c a comment\np cnf 9 3\n1 2\n 0 -3 3 4 0\nc another\n5 5 -6 0\n')
        nvars, n = normalise(raw, tmp / 'plain.cnf')
        assert (nvars, n) == (9, 3), (nvars, n)
        assert (tmp / 'plain.cnf').read_text() == 'p cnf 9 3\n1 2 0\n-3 3 4 0\n5 5 -6 0\n'
        assert key(b'5 5 -6 0\n') == (-6, 5)

        # 2. mapping: literal order, a repeated literal, equal clauses, a missing clause
        (tmp / 'f.cnf').write_text('p cnf 4 5\n1 2 0\n2 1 0\n3 -4 0\n-4 3 3 0\n4 0\n')
        (tmp / 'c.cnf').write_text('p cnf 4 3\n2 1 0\n-4 3 0\n3 -4 0\n')
        assert list(map_core(tmp / 'f.cnf', tmp / 'c.cnf')) == [0, 2, 3]
        (tmp / 'bad.cnf').write_text('p cnf 4 1\n1 -2 0\n')
        try:
            map_core(tmp / 'f.cnf', tmp / 'bad.cnf')
            raise AssertionError('a clause outside the formula was accepted')
        except ValueError:
            pass

        # 3. the toy of the report with a proof written by hand: learn (1),
        # then the empty clause. The core is the first four clauses.
        cfg = Settings(log=tmp, solver=live, limit=2_000_000_000, wall=300, check_wall=300, compare_wall=300)
        toy = tmp / 'toy'
        (toy / 'run').mkdir(parents=True)
        write_cnf(toy / 'input.cnf', 6, [(' '.join(map(str, c)) + ' 0\n').encode() for c in TOY])
        (toy / 'run/proof').write_text('1 0\n0\n')
        g = gate_core(toy / 'run', toy / 'input.cnf', None, toy / 'core1', cfg, 300)
        assert g['verdict'] == 'ok' and g['core_input'] == 4 and g['core_derived'] == 0, g
        assert list(load_origin(toy / 'core1.origin')) == [0, 1, 2, 3]
        assert (toy / 'core1.cnf').read_text() == 'p cnf 6 4\n1 2 0\n1 -2 0\n-1 3 0\n-1 -3 0\n'
        assert g['core_vars'] == 3
        counts = restrict(toy / 'input.cnf', toy / 'core1.cnf', toy / 'core1.origin', toy / 'ind.cnf')
        assert counts == dict(input=4, derived=0), counts      # clause 5 holds variable 4, outside the core
        assert list(load_origin(toy / 'ind.origin')) == [0, 1, 2, 3]
        # without keep_cnf only the origin stays
        (toy / 'again').mkdir()
        (toy / 'again/proof').write_text('1 0\n0\n')
        g = gate_core(toy / 'again', toy / 'input.cnf', None, toy / 'again/core', cfg, 300, keep_cnf=False)
        assert g['verdict'] == 'ok' and not (toy / 'again/core.cnf').exists()
        assert list(load_origin(toy / 'again/core.origin')) == [0, 1, 2, 3]

        # 3a. a proof that does not refute, a missing proof, an answer
        # SATISFIABLE, an early stop and a wrong exit code are failures, not
        # measurements
        def stub(name, answer, code, proof=None):
            where = toy / name
            where.mkdir()
            script = tmp / f'{name}.sh'
            lines = ['#!/bin/sh']
            if proof is not None:
                lines.append(f"printf '{proof}' > \"$3\"")
            lines += [f'echo "s {answer}"', 'echo "c conflicts: 1"',
                      'echo "c workclock ticks=5 work=5"', f'exit {code}']
            script.write_text('\n'.join(lines) + '\n')
            script.chmod(0o755)
            return where, Settings(log=tmp, solver=script, limit=10, wall=60, check_wall=60, compare_wall=60)

        for name, answer, code, proof in (('rejected', 'UNSATISFIABLE', 20, '4 0\\n0\\n'),
                                          ('noproof', 'UNSATISFIABLE', 20, None),
                                          ('model', 'SATISFIABLE', 10, None),
                                          ('early', 'UNKNOWN', 0, None),
                                          ('badexit', 'UNSATISFIABLE', 10, '1 0\\n0\\n')):
            where, fake = stub(name, answer, code, proof)
            try:
                answered(where, toy / 'input.cnf', None, 0, fake)
                raise AssertionError(f'{name}: accepted')
            except CorrectnessError:
                pass
            assert not (where / 'core.origin').exists()
        # an answer SATISFIABLE from a run that then hangs to the wall limit
        where, fake = stub('hangs', 'SATISFIABLE', 10)
        script = tmp / 'hangs.sh'
        script.write_text(script.read_text().replace('exit 10', 'sleep 30'))
        fake.wall = 1
        try:
            answered(where, toy / 'input.cnf', None, 0, fake)
            raise AssertionError('hangs: accepted')
        except CorrectnessError:
            pass
        assert load(where / 'run.json')['status'] == 'SATISFIABLE'
        cut = dict(load(where / 'run.json'), status='WALL')
        assert failures(toy, {('full', 0): (cut, None)}), 'a record at the wall limit hid its answer'
        where, fake = stub('good', 'UNSATISFIABLE', 20, '1 0\\n0\\n')
        row, g = answered(where, toy / 'input.cnf', None, 0, fake)
        assert row['status'] == 'UNSATISFIABLE' and g['verdict'] == 'ok' and not (where / 'proof').exists()
        assert row['input'] == digest(toy / 'input.cnf')
        stamp = (where / 'run.json').stat().st_mtime_ns
        assert answered(where, toy / 'input.cnf', None, 0, fake)[0] == row and (where / 'run.json').stat().st_mtime_ns == stamp
        # a check that ran out of time is made again only when it gets more time
        longer = toy / 'longer'
        shutil.copytree(where, longer)
        save(longer / 'gate.json', dict(verdict='checker-timeout'))        # a record of the first run: 7,200 s
        stamp = (longer / 'run.json').stat().st_mtime_ns
        _, g = answered(longer, toy / 'input.cnf', None, 0, fake, out=longer / 'c', wall=7200)
        assert g['verdict'] == 'checker-timeout' and (longer / 'run.json').stat().st_mtime_ns == stamp
        row3, g = answered(longer, toy / 'input.cnf', None, 0, fake, out=longer / 'c', wall=7201)
        assert g['verdict'] == 'ok' and g['wall'] == 7201 and 'earlier' not in row3, (row3, g)
        assert (longer / 'run.json').stat().st_mtime_ns != stamp and (longer / 'c.cnf').is_file()
        # the verdict belongs to one proof: when the run's record is lost and
        # the run is made again, the old verdict does not cover the new proof
        kept = toy / 'kept'
        shutil.copytree(where, kept)
        (kept / 'run.json').unlink()
        _, liar = stub('liar', 'UNSATISFIABLE', 20, '4 0\\n0\\n')
        try:
            answered(kept, toy / 'input.cnf', None, 0, liar)
            raise AssertionError('a verdict of an earlier run was taken for a new proof')
        except CorrectnessError:
            pass
        assert load(kept / 'gate.json')['verdict'].startswith('FAIL') and not (kept / 'core.origin').exists()
        # a run belongs to one file: after the file changes the run is made again
        other = toy / 'other.cnf'
        write_cnf(other, 6, [(' '.join(map(str, c)) + ' 0\n').encode() for c in TOY + [[4, 5]]])
        row2, g2 = answered(where, other, None, 0, fake)
        assert row2['input'] == digest(other) != row['input'] and g2['verdict'] == 'ok' and 'earlier' not in row2
        # every printed answer by every end of a run (limit 10)
        ends = dict(own=None, other=3, wall='wall', memory='memory')
        expect = {
            (): dict(own='ERROR', other='ERROR', wall='WALL', memory='MEMORY'),
            ('SATISFIABLE',): dict.fromkeys(ends, 'SATISFIABLE'),
            ('UNSATISFIABLE',): dict(own='UNSATISFIABLE', other='ERROR', wall='WALL', memory='MEMORY'),
            ('UNKNOWN', 5): dict.fromkeys(ends, 'ERROR'),
            ('UNKNOWN', 10): dict(own='LIMIT', other='ERROR', wall='WALL', memory='MEMORY'),
            ('UNSATISFIABLE', 'SATISFIABLE'): dict.fromkeys(ends, 'SATISFIABLE'),
            ('UNSATISFIABLE', 'UNSATISFIABLE'): dict.fromkeys(ends, 'ERROR'),
            ('MAYBE',): dict.fromkeys(ends, 'ERROR'),
        }
        for case, row_ in expect.items():
            printed = [w for w in case if isinstance(w, str)]
            work = next((w for w in case if isinstance(w, int)), 7)
            for end, want in row_.items():
                code = live_set.EXIT_OF.get(printed[0], 0) if printed and end == 'own' else (0 if end == 'own' else 134)
                got = classify(printed, code, end == 'wall', end == 'memory', work, 10)
                assert got == want, (case, end, got, want)
        assert classify(['UNSATISFIABLE'], 20, False, False, None, 10) == 'ERROR'      # no work line
        # UNKNOWN before the work limit from a run that then hangs: it gave up early
        where, fake = stub('gaveup', 'UNKNOWN', 0)
        (tmp / 'gaveup.sh').write_text((tmp / 'gaveup.sh').read_text().replace('exit 0', 'sleep 30'))
        fake.wall = 1
        try:
            answered(where, toy / 'input.cnf', None, 0, fake)
            raise AssertionError('gaveup: accepted')
        except CorrectnessError:
            pass
        legacy = dict(load(where / 'run.json'), status='WALL')
        assert failures(toy, {('full', 0): (legacy, None)}), 'an early UNKNOWN hid behind the wall limit'
        # a record of an earlier start that judged such a run a WALL fails when it is read back
        for name, answer in (('gaveup', 'UNKNOWN'), ('hangs', 'SATISFIABLE')):
            old = dict(load(toy / name / 'run.json'), status='WALL', answer=answer)
            old.pop('printed', None)
            save(toy / name / 'run.json', old)
            _, fake = stub(f'{name}-again', answer, 0)
            try:
                answered(toy / name, toy / 'input.cnf', None, 0, fake)
                raise AssertionError(f'{name}: a record read back was not judged again')
            except CorrectnessError:
                pass
            assert load(toy / name / 'run.json') == old          # read back, not made again
        honest = dict(legacy, answer=None)       # stopped at the wall limit: its work, no answer line
        assert not failures(toy, {('full', 0): (honest, None)})
        # an answer UNSATISFIABLE from a run that then hangs is checked all the same
        for name, proof, fails in (('hangs-good', '1 0\\n0\\n', False), ('hangs-bad', '4 0\\n0\\n', True)):
            where, fake = stub(name, 'UNSATISFIABLE', 20, proof)
            (tmp / f'{name}.sh').write_text((tmp / f'{name}.sh').read_text().replace('exit 20', 'sleep 30'))
            fake.wall = 1
            try:
                row, g = answered(where, toy / 'input.cnf', None, 0, fake)
                assert not fails and row['status'] == 'WALL' and g['verdict'] == 'ok', (name, row, g)
                assert not failures(toy, {('full', 0): (row, g)})
                assert ratio({('core1', sd): (row, g) for sd in SEEDS} | {('full', sd): (row, g) for sd in SEEDS},
                             'core1', False)[1] == 0          # not a measurement
            except CorrectnessError:
                assert fails, name
        unchecked = dict(load(toy / 'hangs-bad/run.json'))
        assert failures(toy, {('full', 0): (unchecked, None)}), 'an answer at the wall limit went unchecked'
        # a run that dies on memory gets one more try with more; one that dies
        # twice is a limit reached, not an error; a record with an error is not read back
        def hungry(name, enough_kb):
            where, fake = stub(name, 'UNSATISFIABLE', 20, '1 0\\n0\\n')
            script = tmp / f'{name}.sh'
            script.write_text(script.read_text().replace('#!/bin/sh\n', '#!/bin/sh\n'
                              f'if [ "$(ulimit -v)" != unlimited ] && [ "$(ulimit -v)" -lt {enough_kb} ]; then\n'
                              "  echo 'memory allocation of 1 bytes failed' >&2; exit 134\nfi\n"))
            fake.solver_mem_mb, fake.retry_mem_mb = 1000, 3000
            return where, fake

        where, fake = hungry('second', 2_000_000)
        row, g = answered(where, toy / 'input.cnf', None, 0, fake)
        assert row['status'] == 'UNSATISFIABLE' and row['mem_mb'] == 3000 and row['first_try']['exit'] == 134, row
        assert g['verdict'] == 'ok'
        where, fake = hungry('never', 9_000_000)
        row, g = answered(where, toy / 'input.cnf', None, 0, fake)
        assert row['status'] == 'MEMORY' and g is None and not failures(toy, {('full', 0): (row, None)}), row
        # UNKNOWN with work left from a run that then died on memory: no second try, a failure
        where, fake = hungry('memunknown', 2_000_000)
        script = tmp / 'memunknown.sh'
        script.write_text(script.read_text().replace(
            "  echo 'memory allocation", "  echo 's UNKNOWN'\n  echo 'c workclock ticks=5 work=5'\n  echo 'memory allocation"))
        try:
            answered(where, toy / 'input.cnf', None, 0, fake)
            raise AssertionError('a second try hid an early UNKNOWN')
        except CorrectnessError:
            pass
        x = load(where / 'run.json')
        assert x['status'] == 'ERROR' and x['mem_mb'] == 1000 and 'first_try' not in x, x
        assert failures(toy, {('full', 0): (dict(x, status='MEMORY'), None)})
        # an answer SATISFIABLE in a first try that then died on memory stands
        where, fake = hungry('memsat', 2_000_000)
        script = tmp / 'memsat.sh'
        script.write_text(script.read_text().replace("  echo 'memory allocation", "  echo 's SATISFIABLE'\n  echo 'memory allocation"))
        try:
            answered(where, toy / 'input.cnf', None, 0, fake)
            raise AssertionError('a second try hid the answer of the first')
        except CorrectnessError:
            pass
        assert load(where / 'run.json')['status'] == 'SATISFIABLE'
        # an answer UNSATISFIABLE in a first try that then died on memory is
        # checked as it is: a second try must not put a good proof in the place of a bad one
        for name, proof, fails in (('memunsat-bad', '4 0\\n0\\n', True), ('memunsat-good', '1 0\\n0\\n', False)):
            where, fake = hungry(name, 2_000_000)
            script = tmp / f'{name}.sh'
            script.write_text(script.read_text().replace(
                "  echo 'memory allocation",
                f"  printf '{proof}' > \"$3\"\n  echo 's UNSATISFIABLE'\n  echo 'c workclock ticks=5 work=5'\n  echo 'memory allocation"))
            if fails:                         # the proof a second try would write is a good one
                script.write_text(script.read_text().replace("printf '4 0\\n0\\n' > \"$3\"\necho", "printf '1 0\\n0\\n' > \"$3\"\necho"))
            try:
                row, g = answered(where, toy / 'input.cnf', None, 0, fake)
                assert not fails and row['status'] == 'MEMORY' and 'first_try' not in row and g['verdict'] == 'ok', (row, g)
            except CorrectnessError:
                assert fails, name
            assert load(where / 'run.json')['mem_mb'] == 1000
        where, fake = stub('broken', 'UNSATISFIABLE', 10, '1 0\\n0\\n')
        try:
            answered(where, toy / 'input.cnf', None, 0, fake)
        except CorrectnessError:
            pass
        assert load(where / 'run.json')['status'] == 'ERROR'
        (tmp / 'broken.sh').write_text((tmp / 'broken.sh').read_text().replace('exit 10', 'exit 20'))
        row, g = answered(where, toy / 'input.cnf', None, 0, fake)
        assert row['status'] == 'UNSATISFIABLE' and g['verdict'] == 'ok', row
        # a checker that runs out of memory leaves the check unfinished; one that rejects fails
        real_drat = proof_gate.find_drat_trim
        try:
            for words, verdict in (('c MEMOUT: reallocation of proof list failed', 'checker-memory'),
                                   ('s NOT VERIFIED', 'FAIL')):
                fake_drat = tmp / f'drat-{verdict}.sh'
                fake_drat.write_text(f'#!/bin/sh\necho "{words}"\nexit 0\n')
                fake_drat.chmod(0o755)
                proof_gate.find_drat_trim = lambda path=fake_drat: str(path)
                where, fake = stub(f'check-{verdict}', 'UNSATISFIABLE', 20, '1 0\\n0\\n')
                try:
                    row, g = answered(where, toy / 'input.cnf', None, 0, fake)
                    assert verdict == 'checker-memory' and g['verdict'] == verdict, g
                    assert not failures(toy, {('full', 0): (row, g)})
                except CorrectnessError:
                    assert verdict == 'FAIL'
        finally:
            proof_gate.find_drat_trim = real_drat
        # and they fail a report: the stubs' records, read as one formula's runs
        records_dir = tmp / 'records'
        for arm, src in (('full-s0', 'good'), ('core1-s0', 'model'), ('ind-s1', 'noproof'), ('core2-s0', 'model')):
            shutil.copytree(toy / src, records_dir / arm)
        wrong = failures(records_dir, run_records(records_dir))
        assert len(wrong) == 3 and any('core2' in w for w in wrong) and any('no-proof' in w for w in wrong), wrong

        # 3b. VeriPB runs under the checker's memory limit
        probe = tmp / 'limit.sh'
        probe.write_text('#!/bin/sh\nulimit -v\n')
        probe.chmod(0o755)
        small = Settings(log=tmp, solver=live, check_mem_mb=64)
        (tmp / 'vwork').mkdir()
        code, lines, last, died = limited_veripb(small, tmp / 'vwork')(str(probe), [], 30)
        assert code == 0 and last == str(64 * 1024) and died == '', (code, lines, died)
        # a VeriPB that panics is a checker error, as in the gate (n7e)
        panic = tmp / 'panic.sh'
        panic.write_text("#!/bin/sh\necho \"thread 'main' panicked at src/main.rs:1:1:\"\nexit 101\n")
        panic.chmod(0o755)
        code, lines, last, died = limited_veripb(small, tmp / 'vwork')(str(panic), [], 30)
        assert code == 101 and died.startswith('checker-error:VeriPB died'), (code, lines, died)

        # 4. the whole pipeline with the solver: a random 3-CNF without a
        # model, and beside it a chain of implications on other variables.
        rng = random.Random(20261217)
        hard = [[v * rng.choice((1, -1)) for v in rng.sample(range(1, 61), 3)] for _ in range(420)]
        chain = [[-v, v + 1] for v in range(61, 80)]
        src = tmp / 'mix.cnf'
        clauses = hard[:200] + chain + hard[200:]
        src.write_text(f'p cnf 80 {len(clauses)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
        d = tmp / 'mix'
        note = measure(src, d, cfg)
        if note == 'no core: pass-refuted':
            raise AssertionError('the self-test formula was refuted before the search: pick another')
        assert note == 'ok', note
        g1, g2 = load(d / 'full-s0/gate.json'), load(d / 'core1-s0/gate.json')
        assert g1['verdict'] == g2['verdict'] == 'ok', (g1, g2)
        origin1 = list(load_origin(d / 'core1.origin'))
        inside = [o for o in origin1 if o >= 0]
        assert inside == sorted(set(inside)), 'the core repeats or reorders input clauses'
        assert not any(200 <= o < 219 for o in inside), 'a clause of the chain is in the core'
        text = [l for l in clause_lines(d / 'input.cnf')]
        for o, line in zip(origin1, clause_lines(d / 'core1.cnf')):
            assert o < 0 or text[o] == line, 'a core line is not the input clause it names'
        origin2 = [o for o in load_origin(d / 'core2.origin') if o >= 0]
        assert set(origin2) <= set(inside), 'core 2 is not inside core 1'
        ind = load(d / 'ind.json')
        assert len(inside) <= ind['input'] <= 420, ind
        records = run_records(d)
        for arm in ARMS:
            for seed in SEEDS:
                x, g = records[arm, seed]
                assert x['status'] == 'UNSATISFIABLE' and g['verdict'] in VERIFIED, (arm, seed, x, g)
                assert not (d / f'{arm}-s{seed}/proof').exists()
        assert not failures(d, records)
        both = overlap(d, 439)
        assert 0 < both['cores_common'] <= len(inside) <= both['cores_union'] <= 420, both
        assert ratio(records, 'core1', True)[1] == 3 and ratio(records, 'core1', True)[0] < 1
        # a second call repeats nothing
        stamp = (d / 'full-s1/run.json').stat().st_mtime_ns
        assert measure(src, d, cfg) == 'ok' and (d / 'full-s1/run.json').stat().st_mtime_ns == stamp
        # records cut off while they were written are steps not made yet
        whole = load(d / 'core1-s2/run.json')
        (d / 'core1-s2/run.json').write_text('{"seed": 2, "sec')
        (d / 'ind-s1/gate.json').write_text('')
        (d / 'ind.json').write_text('{')
        assert load(d / 'ind.json') is None
        lost = failures(d, run_records(d))       # an answer whose check record is gone counts as unchecked
        assert len(lost) == 1 and 'ind seed 1' in lost[0], lost
        assert measure(src, d, cfg) == 'ok' and not failures(d, run_records(d))
        again, g = run_records(d)['core1', 2]
        assert (again['status'], again['work']) == (whole['status'], whole['work']) and g['verdict'] in VERIFIED
        assert run_records(d)['ind', 1][1]['verdict'] in VERIFIED and load(d / 'ind.json') == ind
        assert not list(d.rglob('*.tmp'))
        # a run of this tool's first version (answered, never checked, proof gone) is made again
        (d / 'ind-s2/gate.json').unlink()
        (d / 'ind-s2/core.origin').unlink()
        assert measure(src, d, cfg) == 'ok'
        x, g = run_records(d)['ind', 2]
        assert g['verdict'] in VERIFIED and 'earlier' not in x, (x, g)

        # 5. a formula the stage before the search refutes has no core
        toy2 = tmp / 'toy2'
        toy2.mkdir()
        write_cnf(tmp / 'toy2.cnf', 6, [(' '.join(map(str, c)) + ' 0\n').encode() for c in TOY])
        note = measure(tmp / 'toy2.cnf', toy2, cfg)
        assert note in ('no core: pass-refuted', 'ok'), note

        # 6. a stopped worker takes its child with it
        slow = tmp / 'slow.sh'
        slow.write_text('#!/bin/sh\nsleep 600\n')
        slow.chmod(0o755)
        mark = tmp / 'child.pid'

        def lone(early):
            for sig in STOP_SIGNALS:
                signal.signal(sig, on_stop)
            real = live_set.subprocess.Popen

            def popen(*args, **kwargs):
                child = real(*args, **kwargs)
                mark.write_text(str(child.pid))
                if early:                    # the signal arrives while the launcher holds its lock
                    os.kill(os.getpid(), signal.SIGTERM)
                return child

            live_set.subprocess.Popen = popen
            launch([slow], str(tmp / 'slow.out'), 0, 600)

        def gone(group):
            for _ in range(200):
                try:
                    os.killpg(group, 0)
                except ProcessLookupError:
                    return True
                time.sleep(0.05)
            return False

        w = multiprocessing.Process(target=lone, args=(True,))
        w.start()
        w.join(30)
        assert not w.is_alive(), 'a stop signal during the start of a process left the worker waiting on its own lock'
        assert w.exitcode == 128 + signal.SIGTERM and gone(int(mark.read_text())), w.exitcode
        mark.unlink()

        w = multiprocessing.Process(target=lone, args=(False,))
        w.start()
        for _ in range(200):
            if mark.is_file() and mark.read_text():
                break
            time.sleep(0.05)
        child = int(mark.read_text())
        time.sleep(0.2)                      # the worker is waiting on its child now
        w.terminate()
        w.join(30)
        assert not w.is_alive() and gone(child), 'the child of a stopped worker is still alive'
    print('OK: reading, mapping, the hand-written proof, rejected, missing and contradicting answers, '
          'the checker limit, the pipeline with the solver, its repeat, and a stopped worker')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='command', required=True)
    sub.add_parser('selftest')
    sub.add_parser('select')
    r = sub.add_parser('run')
    r.add_argument('--jobs', type=int, default=30)
    r.add_argument('--cores', default='0-14,18-32')
    r.add_argument('--only', nargs='*', default=[])
    r.add_argument('--resume', action='store_true',
                   help='clear the claims, errors and verdicts an earlier start left; refused while another start is at work')
    r.add_argument('--skip', nargs='*', default=[],
                   help='formulas another start of the tool is working on: two starts must not share a formula')
    r.add_argument('--check-wall', type=int, help='seconds for a proof check that a core is taken from (7200); '
                   'with --resume, a check that ran out of a shorter time is made again')
    r.add_argument('--compare-wall', type=int, help='seconds for the proof check of a comparison run (3600)')
    sub.add_parser('report')
    a = ap.parse_args()
    if a.command == 'selftest':
        selftest()
    elif a.command == 'select':
        select()
    elif a.command == 'run':
        sys.exit(run(a.jobs, live_set.parse_cores(a.cores), a.only, a.skip, a.resume, a.check_wall, a.compare_wall))
    elif a.command == 'report':
        sys.exit(report())


if __name__ == '__main__':
    main()
