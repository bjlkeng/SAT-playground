#!/usr/bin/env bash
# run_kissat_full.sh — parallel kissat-latest sweep over an arbitrary suite,
# generalized from run_kissat_medium.sh with a core-offset so it can share the
# host with a concurrent feature_ablation run on disjoint physical cores.
# No proof emission (reference arm). Produces results.csv in the schema of
# log/kissat-medium-* runs plus five work-clock columns (plan step A', CLAUDE.md
# 'Evaluation'): search_ticks, probing_ticks, eliminate_resolutions from the
# `-s` block of either binary, and ticks + work (W = ticks + k_res x
# eliminate_resolutions) from solver 13's `c workclock` exit line. The C kissat
# never prints statistics.ticks, so its arm records NA (never 0) for those two.
#
# Usage: bash tools/run_kissat_full.sh [-t timeout_s] [-m mem_mb] [-j jobs]
#                                      [-c core_offset] [-d suite_dir]
#                                      [-k solver_binary] [-n run_name]
#                                      [-M retry_mem_mb] [-R retry_jobs]
# -k runs another kissat-CLI-compatible binary (e.g. solver/13-kissat-rs's
#    sat-solver) under the identical methodology; -n names the log dir
#    (log/<run_name>-<timestamp>, default kissat-full).
# -M one more try with more memory (the owner's decision of 2026-11-27, as in
#    tools/feature_ablation.py --mem-retry-mb): a run that dies on memory
#    under -m is run once more, on the same core, under this limit (default
#    30000, the SAT Competition's; 0 turns it off). The cell's row is the
#    second run's; its last column `mem_mb` is the limit it ran under, and
#    the first run goes to retries.csv. -R: at most this many second tries
#    at the same time (default 4).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TIMEOUT=3600
MEM_MB=16000
JOBS=14
CORE_OFFSET=18
SUITE="$REPO_ROOT/benchmarks/sat-comp-2025"
KISSAT="$REPO_ROOT/benchmarks/reference-solvers/kissat-latest/build/kissat"
RUN_NAME=kissat-full
RETRY_MB=30000
RETRY_JOBS=4
SCRATCH="${SAT_KISSAT_SCRATCH:-/tmp/kissat-full-work-$$}"

while [[ $# -gt 0 ]]; do
    case "$1" in
        -t) TIMEOUT="$2"; shift 2 ;;
        -m) MEM_MB="$2"; shift 2 ;;
        -j) JOBS="$2"; shift 2 ;;
        -c) CORE_OFFSET="$2"; shift 2 ;;
        -d) SUITE="$2"; shift 2 ;;
        -k) KISSAT="$2"; shift 2 ;;
        -n) RUN_NAME="$2"; shift 2 ;;
        -M) RETRY_MB="$2"; shift 2 ;;
        -R) RETRY_JOBS="$2"; shift 2 ;;
        *) echo "unknown arg: $1" >&2; exit 1 ;;
    esac
done

[[ -x "$KISSAT" ]] || { echo "kissat binary not found/executable: $KISSAT" >&2; exit 1; }
KVER="$(cat "$REPO_ROOT/benchmarks/reference-solvers/kissat-latest/VERSION" 2>/dev/null || echo unknown)"

TS="$(date +%Y%m%d-%H%M%S)"
OUT="$REPO_ROOT/log/${RUN_NAME}-${TS}"
mkdir -p "$OUT/cells" "$SCRATCH"
MEM_KB=$((MEM_MB * 1024))
RETRY_KB=$((RETRY_MB * 1024))

echo "binary=$KISSAT sha256=$(sha256sum "$KISSAT" | cut -c1-16)" > "$OUT/meta.txt"
echo "kissat=$KVER suite=$SUITE instances=$(ls "$SUITE"/*.cnf.xz | wc -l) timeout=${TIMEOUT}s mem=${MEM_MB}MB jobs=${JOBS} core_offset=${CORE_OFFSET} retry_mem=${RETRY_MB}MB retry_jobs=${RETRY_JOBS} out=$OUT" >> "$OUT/meta.txt"
cat "$OUT/meta.txt"

# Socket-balanced core order (mirrors feature_ablation.py numa_balanced_cores
# — keep in sync): alternate sockets over PHYSICAL cpus first, then SMT
# siblings, so any JOBS-sized window splits evenly across both packages.
# CORE_OFFSET is now an index shift into this order (still gives disjoint
# cores versus a concurrent ablation using window [0, jobs)), not a raw
# first-CPU id. Falls back to identity order if lscpu parsing fails.
CORE_ORDER_STR=$(python3 - <<'PYEOF'
import subprocess
try:
    out = subprocess.run(["lscpu", "-p=CPU,CORE,SOCKET"],
                         capture_output=True, text=True, check=True).stdout
    first, rest = {}, {}
    for line in out.splitlines():
        if line.startswith('#') or not line.strip():
            continue
        cpu, core, sock = (int(x) for x in line.split(',')[:3])
        key = (sock, core)
        if key not in first:
            first[key] = cpu
        else:
            rest.setdefault(key, []).append(cpu)
    sockets = sorted({s for s, _ in first})
    phys = {s: sorted(c for (sk, _), c in first.items() if sk == s) for s in sockets}
    sibs = {s: sorted(c for (sk, _), cs in rest.items() if sk == s for c in cs)
            for s in sockets}
    order = []
    for pool in (phys, sibs):
        idx = {s: 0 for s in sockets}
        remaining = sum(len(v) for v in pool.values())
        while remaining:
            for s in sockets:
                if idx[s] < len(pool[s]):
                    order.append(pool[s][idx[s]])
                    idx[s] += 1
                    remaining -= 1
    print(' '.join(map(str, order)))
except Exception:
    print(' '.join(str(i) for i in range(72)))
PYEOF
)
echo "core_order=[$CORE_ORDER_STR]" >> "$OUT/meta.txt"

# Per-instance worker: $1 = index (for core pinning), $2 = cnf.xz path
run_one() {
    local idx="$1" cnf="$2"
    local name; name="$(basename "$cnf" .cnf.xz)"
    local -a _ord=($CORE_ORDER_STR)
    # Acquire a free pinning slot (mkdir is atomic). Pinning by idx % JOBS
    # doubled solvers up on one core whenever xargs refilled a freed slot
    # with an index congruent to a still-running one (found 2026-09-04);
    # a slot pool guarantees exactly one solver per pinned core.
    local slot="" s
    while [[ -z "$slot" ]]; do
        for ((s = 0; s < JOBS; s++)); do
            if mkdir "$SCRATCH/slot.$s" 2>/dev/null; then slot=$s; break; fi
        done
        [[ -z "$slot" ]] && sleep 0.2
    done
    local core=${_ord[$(( (CORE_OFFSET + slot) % ${#_ord[@]} ))]}
    local work="$SCRATCH/$name.cnf"
    local cell="$OUT/cells/$name.csv"

    xz -dkc "$cnf" > "$work"

    local start end elapsed exit_code=0 output="" mem_mb="$MEM_MB"
    local err="$SCRATCH/$name.err"
    start=$(date +%s.%N)
    output=$( ulimit -v "$MEM_KB" 2>/dev/null
              taskset -c "$core" timeout "$TIMEOUT" "$KISSAT" -s "$work" 2>"$err" ) || exit_code=$?
    end=$(date +%s.%N)
    elapsed=$(awk "BEGIN{printf \"%.3f\", $end-$start}")
    # One more try with more memory (-M): the run did not end as a solver
    # ends (0, 10 or 20) nor at the clock (124, 137), and its error stream
    # says an allocation failed (solver 13: "memory allocation of N bytes
    # failed"; the C kissat: "out-of-memory ..."). A status line before the
    # death does not count: the status is printed before the model, and a
    # run that dies on memory while it writes the model has not answered.
    # The second run is on the same core, and at most RETRY_JOBS of them go
    # at the same time.
    if [[ "$RETRY_KB" -gt "$MEM_KB" ]] \
        && [[ $exit_code -ne 0 && $exit_code -ne 10 && $exit_code -ne 20 && $exit_code -ne 124 && $exit_code -ne 137 ]] \
        && grep -q -i -E 'memory allocation of .* failed|out[ -]of[ -]memory' "$err" 2>/dev/null; then
        local why; why=$(grep -i -m1 -E 'memory allocation of .* failed|out[ -]of[ -]memory' "$err" | tr ',' ';' | cut -c1-120)
        local rslot="" r
        while [[ -z "$rslot" ]]; do
            for ((r = 0; r < RETRY_JOBS; r++)); do
                if mkdir "$SCRATCH/retry.$r" 2>/dev/null; then rslot=$r; break; fi
            done
            [[ -z "$rslot" ]] && sleep 0.5
        done
        printf '%s,%s,%s,%s,%s,%s\n' "$name" "$MEM_MB" "$elapsed" "$exit_code" "$RETRY_MB" "$why" >> "$OUT/retries.part.$slot"
        exit_code=0
        mem_mb="$RETRY_MB"
        start=$(date +%s.%N)
        output=$( ulimit -v "$RETRY_KB" 2>/dev/null
                  taskset -c "$core" timeout "$TIMEOUT" "$KISSAT" -s "$work" 2>/dev/null ) || exit_code=$?
        end=$(date +%s.%N)
        elapsed=$(awk "BEGIN{printf \"%.3f\", $end-$start}")
        rmdir "$SCRATCH/retry.$rslot"
    fi
    rm -f "$work" "$err"
    rmdir "$SCRATCH/slot.$slot"

    local sline result
    sline=$(printf '%s\n' "$output" | grep -m1 '^s ' || true)
    if [[ $exit_code -eq 124 || $exit_code -eq 137 ]]; then
        result=TIMEOUT
    elif [[ "$sline" == *SATISFIABLE* && "$sline" != *UNSATISFIABLE* ]]; then
        result=SAT
    elif [[ "$sline" == *UNSATISFIABLE* ]]; then
        result=UNSAT
    else
        result=UNKNOWN
    fi
    # A status line and then a death (a crash, or an allocation that failed
    # while the model was written) is no answer: a solver ends with 10, 20
    # or 0.
    if [[ "$result" == SAT || "$result" == UNSAT ]] \
        && [[ $exit_code -ne 0 && $exit_code -ne 10 && $exit_code -ne 20 ]]; then
        result=UNKNOWN
    fi
    # Work clock. Solver 13 prints one `c workclock k=v ...` line on every exit,
    # including the SIGTERM from `timeout`, so a TIMEOUT cell records the work it
    # consumed. Without that line (C kissat, or a solver killed hard) fall back to
    # the `-s` block for what it offers and leave ticks/work as NA.
    local wc search_ticks=NA probing_ticks=NA elim=NA ticks=NA work=NA
    wc=$(printf '%s\n' "$output" | grep '^c workclock ' | tail -n1 || true)
    if [[ -n "$wc" ]]; then
        search_ticks=$(wc_field "$wc" search_ticks)
        probing_ticks=$(wc_field "$wc" probing_ticks)
        elim=$(wc_field "$wc" eliminate_resolutions)
        ticks=$(wc_field "$wc" ticks)
        work=$(wc_field "$wc" work)
    else
        search_ticks=$(stat_field "$output" search_ticks)
        probing_ticks=$(stat_field "$output" probing_ticks)
        elim=$(stat_field "$output" eliminate_resolutions)
    fi
    printf '%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s\n' "$name" "$result" "$elapsed" "$TIMEOUT" "$exit_code" \
        "$search_ticks" "$probing_ticks" "$elim" "$ticks" "$work" "$mem_mb" > "$cell"
    printf '[%3d] %-55s %-8s %8ss  (exit %s)\n' "$idx" "$name" "$result" "$elapsed" "$exit_code"
}
# `key=value` from the workclock line, or NA.
wc_field() {
    local v
    v=$(printf '%s\n' "$1" | sed -n "s/.*[[:space:]]$2=\([0-9][0-9]*\).*/\1/p" | head -n1)
    printf '%s\n' "${v:-NA}"
}
# First-column value of a `c name:` row in the `-s` block, or NA.
stat_field() {
    local v
    v=$(printf '%s\n' "$1" | awk -v k="c $2:" '$1" "$2 == k {print $3; exit}')
    printf '%s\n' "${v:-NA}"
}
export -f run_one wc_field stat_field
export OUT SCRATCH KISSAT MEM_KB MEM_MB RETRY_KB RETRY_MB RETRY_JOBS TIMEOUT JOBS CORE_OFFSET CORE_ORDER_STR

# Feed instances (deterministic sorted order) to the worker pool.
i=0
for cnf in $(ls "$SUITE"/*.cnf.xz | sort); do
    printf '%s\t%s\n' "$i" "$cnf"
    i=$((i+1))
done | xargs -P "$JOBS" -I{} bash -c 'IFS=$'"'"'\t'"'"' read -r idx cnf <<< "{}"; run_one "$idx" "$cnf"'

# Aggregate cells -> results.csv (sorted for stable diff)
echo "instance,result,time_s,timeout,exit_code,search_ticks,probing_ticks,eliminate_resolutions,ticks,work,mem_mb" > "$OUT/results.csv"
cat "$OUT"/cells/*.csv | sort >> "$OUT/results.csv"
# The cells run a second time with more memory (-M): what the first run was.
if ls "$OUT"/retries.part.* >/dev/null 2>&1; then
    echo "instance,first_mem_mb,first_time_s,first_exit_code,retry_mem_mb,first_note" > "$OUT/retries.csv"
    cat "$OUT"/retries.part.* | sort >> "$OUT/retries.csv"
    rm -f "$OUT"/retries.part.*
    echo "run a second time with more memory: $(($(wc -l < "$OUT/retries.csv") - 1)) (see retries.csv; the row in results.csv is the second run's)"
fi

rm -rf "$SCRATCH"

# Summary
echo "=== kissat-full summary ($OUT) ==="
awk -F, 'NR>1{c[$2]++; tot++} END{for(k in c) printf "%-8s %d\n", k, c[k]; printf "solved   %d/%d\n", c["SAT"]+c["UNSAT"], tot}' "$OUT/results.csv"
touch "$OUT/DONE"
echo "DONE -> $OUT"
