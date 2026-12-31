#!/usr/bin/env bash
# bench.sh — Run a solver against benchmark instances with PAR-2 scoring
#
# Usage:
#   bash tools/bench.sh [OPTIONS] <solver_dir>
#
# Options:
#   -t, --timeout <seconds>   Per-instance time limit (default: 1800; profiling default: 300)
#   -m, --memory  <MB>        Per-instance memory limit in MB (default: 16384 = 16 GB)
#   -d, --benchdir <path>     Benchmark directory (default: benchmarks/sat-comp-2025)
#   -j, --jobs <N>            Parallel jobs (default: 1, sequential)
#   --log-dir <path>          Write logs to this directory instead of log/bench-<solver>-<timestamp>
#   -h, --help                Show this help
#
# SAT Competition 2025 scoring:
#   PAR-2 = sum of runtimes for solved instances
#         + 2 * timeout for each unsolved instance
#   Lower is better.

set -euo pipefail

# --- ensure cargo is in PATH ---
if [[ -f "$HOME/.cargo/env" ]]; then
    source "$HOME/.cargo/env"
fi

# --- defaults (SAT Competition 2025 Main Track, with a shorter profiling-suite default) ---
DEFAULT_TIMEOUT=1800
PROFILE_BENCH_TIMEOUT=300
TIMEOUT="$DEFAULT_TIMEOUT"
TIMEOUT_EXPLICIT=0
MEMLIMIT_MB=16384
BENCH_DIR=""
JOBS=1
SOLVER_REL=""
LOG_DIR_OVERRIDE=""

usage() {
    sed -n '2,/^$/s/^# \?//p' "$0"
    exit 0
}

# --- parse arguments ---
while [[ $# -gt 0 ]]; do
    case "$1" in
        -t|--timeout) TIMEOUT="$2"; TIMEOUT_EXPLICIT=1; shift 2 ;;
        -m|--memory)  MEMLIMIT_MB="$2"; shift 2 ;;
        -d|--benchdir) BENCH_DIR="$2"; shift 2 ;;
        -j|--jobs)    JOBS="$2"; shift 2 ;;
        --log-dir)    LOG_DIR_OVERRIDE="$2"; shift 2 ;;
        -h|--help)    usage ;;
        -*)           echo "Unknown option: $1" >&2; exit 1 ;;
        *)            SOLVER_REL="$1"; shift ;;
    esac
done

if [[ -z "$SOLVER_REL" ]]; then
    echo "ERROR: solver directory required" >&2
    echo "Usage: bash tools/bench.sh [OPTIONS] solver/NN-name" >&2
    exit 1
fi

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SOLVER_DIR="$(cd "$REPO_ROOT/$SOLVER_REL" 2>/dev/null && pwd)" || {
    echo "ERROR: solver directory not found: $SOLVER_REL" >&2
    exit 1
}
RUN_SH="$SOLVER_DIR/run.sh"

if [[ ! -f "$RUN_SH" ]]; then
    echo "ERROR: $RUN_SH not found" >&2
    exit 1
fi

# Default benchmark dir
if [[ -z "$BENCH_DIR" ]]; then
    BENCH_DIR="$REPO_ROOT/benchmarks/sat-comp-2025"
fi

if [[ ! -d "$BENCH_DIR" ]]; then
    echo "ERROR: benchmark directory not found: $BENCH_DIR" >&2
    echo "Download benchmarks first — see benchmarks/README.md or CLAUDE.md" >&2
    exit 1
fi

if [[ $TIMEOUT_EXPLICIT -eq 0 ]]; then
    BENCH_DIR_REAL="$(cd "$BENCH_DIR" && pwd -P)"
    PROFILE_BENCH_DIR_REAL=""
    if [[ -d "$REPO_ROOT/benchmarks/profiling" ]]; then
        PROFILE_BENCH_DIR_REAL="$(cd "$REPO_ROOT/benchmarks/profiling" && pwd -P)"
    fi
    if [[ -n "$PROFILE_BENCH_DIR_REAL" && "$BENCH_DIR_REAL" == "$PROFILE_BENCH_DIR_REAL" ]]; then
        TIMEOUT="$PROFILE_BENCH_TIMEOUT"
    fi
fi

# --- locate verification tools ---
VERIFY_SAT="$REPO_ROOT/tools/verify_sat.py"
DRAT_TRIM=""
if [[ -x "$REPO_ROOT/tools/checkers/drat-trim/drat-trim" ]]; then
    DRAT_TRIM="$REPO_ROOT/tools/checkers/drat-trim/drat-trim"
elif command -v drat-trim &>/dev/null; then
    DRAT_TRIM="drat-trim"
fi

# --- locate timeout command ---
TIMEOUT_CMD=""
if command -v gtimeout &>/dev/null; then
    TIMEOUT_CMD="gtimeout"
elif command -v timeout &>/dev/null; then
    TIMEOUT_CMD="timeout"
else
    echo "ERROR: neither 'timeout' nor 'gtimeout' found" >&2
    echo "Install coreutils: brew install coreutils (macOS)" >&2
    exit 1
fi

# --- set up log directory ---
TIMESTAMP=$(date +%Y-%m-%d-%H-%M-%S)
SOLVER_NAME=$(basename "$SOLVER_DIR")
REQUIRE_RESULT_JSON="${SAT_BENCH_REQUIRE_RESULT_JSON:-auto}"
if [[ "$REQUIRE_RESULT_JSON" == "auto" ]]; then
    REQUIRE_RESULT_JSON=0
    if [[ -f "$SOLVER_DIR/src/output.rs" ]] && grep -q 'RESULT_JSON' "$SOLVER_DIR/src/output.rs"; then
        REQUIRE_RESULT_JSON=1
    elif [[ -f "$SOLVER_DIR/README.md" ]] && grep -qi 'result\.json.*mandatory' "$SOLVER_DIR/README.md"; then
        REQUIRE_RESULT_JSON=1
    fi
fi
case "$REQUIRE_RESULT_JSON" in
    1|on|ON|true|TRUE|yes|YES) REQUIRE_RESULT_JSON=1 ;;
    0|off|OFF|false|FALSE|no|NO) REQUIRE_RESULT_JSON=0 ;;
    *) echo "ERROR: SAT_BENCH_REQUIRE_RESULT_JSON must be auto/on/off" >&2; exit 1 ;;
esac
if [[ -n "$LOG_DIR_OVERRIDE" ]]; then
    if [[ "$LOG_DIR_OVERRIDE" = /* ]]; then
        LOG_DIR="$LOG_DIR_OVERRIDE"
    else
        LOG_DIR="$REPO_ROOT/$LOG_DIR_OVERRIDE"
    fi
else
    LOG_DIR="$REPO_ROOT/log/bench-${SOLVER_NAME}-${TIMESTAMP}"
fi
mkdir -p "$LOG_DIR"

# --- memory limit (KB for ulimit -v) ---
MEMLIMIT_KB=$((MEMLIMIT_MB * 1024))

# --- collect benchmark instances (.cnf, .cnf.gz, or .cnf.xz) ---
mapfile -t CNF_FILES < <(find -L "$BENCH_DIR" -maxdepth 1 \( -name '*.cnf' -o -name '*.cnf.gz' -o -name '*.cnf.xz' \) -type f | sort)
TOTAL=${#CNF_FILES[@]}

if [[ $TOTAL -eq 0 ]]; then
    echo "ERROR: no .cnf, .cnf.gz, or .cnf.xz files found in $BENCH_DIR" >&2
    exit 1
fi

# --- temp dir for decompressed files and proof output ---
TEMP_DIR=$(mktemp -d)
trap 'rm -rf "$TEMP_DIR"' EXIT

# --- build solver ---
echo "=== Benchmark run: $SOLVER_NAME ==="
echo "    Date:      $(date)"
echo "    Timeout:   ${TIMEOUT}s"
echo "    Memory:    ${MEMLIMIT_MB} MB"
echo "    Instances: $TOTAL"
echo "    SAT checker: $VERIFY_SAT"
if [[ -n "$DRAT_TRIM" ]]; then
    echo "    DRAT checker: $DRAT_TRIM"
else
    echo "    DRAT checker: NONE (run tools/setup_checkers.sh)"
fi
echo "    Log:       $LOG_DIR"
echo ""

echo "Building solver..."
if ! (cd "$SOLVER_DIR" && bash build.sh) > "$LOG_DIR/build.log" 2>&1; then
    echo "ERROR: build.sh failed (see $LOG_DIR/build.log)" >&2
    exit 1
fi
echo "Build OK"
echo ""

# --- CSV header ---
RESULTS_CSV="$LOG_DIR/results.csv"
echo "instance,result,verified,time_s,timeout,exit_code" > "$RESULTS_CSV"

# --- counters ---
SOLVED=0
SAT_COUNT=0
UNSAT_COUNT=0
UNKNOWN_COUNT=0
TIMEOUT_COUNT=0
ERROR_COUNT=0
TOTAL_TIME=0

# --- error log (only errors get logged) ---
ERRORS_LOG="$LOG_DIR/errors.log"
: > "$ERRORS_LOG"
WARNINGS_LOG="$LOG_DIR/warnings.log"
: > "$WARNINGS_LOG"
STATS_JSONL="$LOG_DIR/stats.jsonl"
CAPTURE_STATS_JSON=0
case "${SAT_STATS_JSON:-}" in
    1|on|ON|true|TRUE|yes|YES) CAPTURE_STATS_JSON=1 ;;
esac
if [[ $CAPTURE_STATS_JSON -eq 1 ]]; then
    : > "$STATS_JSONL"
fi

# --- run each instance ---
run_instance() {
    local cnf="$1"
    local idx="$2"
    local name
    name=$(basename "$cnf" .cnf.xz)
    name=$(basename "$name" .cnf.gz)
    name=$(basename "$name" .cnf)

    local proof_dir="$TEMP_DIR/proof"
    rm -rf "$proof_dir"
    mkdir -p "$proof_dir"

    # Decompress compressed files to temp if needed
    local solver_input="$cnf"
    if [[ "$cnf" == *.cnf.gz ]]; then
        solver_input="$TEMP_DIR/$name.cnf"
        gzip -dkc "$cnf" > "$solver_input"
    elif [[ "$cnf" == *.cnf.xz ]]; then
        solver_input="$TEMP_DIR/$name.cnf"
        xz -dkc "$cnf" > "$solver_input"
    fi

    # Run solver with timeout and memory limit
    local start_time end_time elapsed
    local output=""
    local stderr_output=""
    local exit_code=0
    stderr_output=$(mktemp)

    start_time=$(date +%s.%N 2>/dev/null || date +%s)
    output=$(
        ulimit -v "$MEMLIMIT_KB" 2>/dev/null
        "$TIMEOUT_CMD" "$TIMEOUT" bash "$RUN_SH" "$solver_input" "$proof_dir" 2>"$stderr_output"
    ) || exit_code=$?
    end_time=$(date +%s.%N 2>/dev/null || date +%s)

    # Compute elapsed time
    if command -v bc &>/dev/null; then
        elapsed=$(echo "$end_time - $start_time" | bc)
    else
        elapsed=$(perl -e "printf '%.3f', $end_time - $start_time")
    fi

    # Extract result from the solver-owned result.json contract.
    local s_line result
    s_line=$(echo "$output" | grep '^s ' | head -1) || true
    local result_json="$proof_dir/result.json"

    # exit code 124 = timeout (coreutils timeout)
    if [[ $exit_code -eq 124 ]]; then
        result="TIMEOUT"
    elif [[ -f "$result_json" ]]; then
        local status_file=""
        local model_check_result=""
        local termination_reason=""
        local input_sha256=""
        local config_hash=""
        local output_contract_state=""
        IFS=$'\t' read -r result status_file model_check_result termination_reason input_sha256 config_hash output_contract_state < <(
            python3 -c 'import json,sys
p=json.load(open(sys.argv[1]))
def f(name):
    v=p.get(name,"")
    return "" if v is None else str(v)
print(f("status"), f("status_file"), f("model_check_result"), f("termination_reason"), f("input_sha256"), f("config_hash"), f("output_contract_state"), sep="\t")' "$result_json" 2>>"$ERRORS_LOG"
        ) || result="ERROR"
        case "$result" in
            SAT|UNSAT|UNKNOWN|PARSE_ERROR) ;;
            *) result="ERROR" ;;
        esac
        for required_field in termination_reason input_sha256 config_hash output_contract_state; do
            case "$required_field" in
                termination_reason) field_value="$termination_reason" ;;
                input_sha256) field_value="$input_sha256" ;;
                config_hash) field_value="$config_hash" ;;
                output_contract_state) field_value="$output_contract_state" ;;
            esac
            if [[ -z "$field_value" ]]; then
                echo "$name: result.json missing $required_field" >> "$WARNINGS_LOG"
            fi
        done
        if [[ "$result" != "ERROR" && ! -f "$status_file" ]]; then
            result="ERROR"
        elif [[ "$result" != "ERROR" ]]; then
            local status_file_text
            status_file_text=$(tr -d '\r\n' < "$status_file")
            if [[ "$status_file_text" != "$result" ]]; then
                result="ERROR"
            fi
        fi
        if [[ "$result" == "SAT" && "$s_line" != "s SATISFIABLE" ]]; then
            result="ERROR"
        elif [[ "$result" == "SAT" && "$model_check_result" != "pass" && "$model_check_result" != "not_checked" ]]; then
            result="ERROR"
            echo "$name: SAT result requires model_check_result=pass or not_checked, got ${model_check_result:-missing}" >> "$ERRORS_LOG"
        elif [[ "$result" == "UNSAT" && "$s_line" != "s UNSATISFIABLE" ]]; then
            result="ERROR"
        elif [[ "$result" == "UNKNOWN" && "$s_line" != "s UNKNOWN" ]]; then
            result="ERROR"
        elif [[ "$result" == "PARSE_ERROR" && "$s_line" != "s UNKNOWN" ]]; then
            result="ERROR"
        fi
    elif [[ $REQUIRE_RESULT_JSON -eq 1 ]]; then
        result="ERROR"
    else
        case "$s_line" in
            "s SATISFIABLE") result="SAT" ;;
            "s UNSATISFIABLE") result="UNSAT" ;;
            "s UNKNOWN") result="UNKNOWN" ;;
            *) result="ERROR" ;;
        esac
    fi

    # --- Verify correctness ---
    local verified="skip"

    if [[ "$result" == "SAT" ]]; then
        # Verify assignment satisfies the formula
        local stdout_file="$TEMP_DIR/stdout.tmp"
        echo "$output" > "$stdout_file"
        if python3 "$VERIFY_SAT" "$solver_input" "$stdout_file" >/dev/null 2>&1; then
            verified="ok"
        else
            verified="FAIL"
            {
                echo "--- $name: SAT verification failed ---"
                python3 "$VERIFY_SAT" "$solver_input" "$stdout_file" 2>&1 || true
                echo ""
            } >> "$ERRORS_LOG"
        fi
        rm -f "$stdout_file"
    elif [[ "$result" == "UNSAT" ]]; then
        # Verify DRAT proof
        if [[ -f "$proof_dir/proof.out" ]]; then
            # Which checker: the route is chosen first, and drat-trim is
            # needed only on the routes that run it
            local gate_route=""
            if cmp -s -n 20 "$proof_dir/proof.out" <(printf 'pseudo-Boolean proof'); then
                # one VeriPB proof (run.sh passes --veripb=1 since
                # 2026-12-30, bead SAT-playground-m6x): the gate checks it
                # as the SAT Competition does, VeriPB with --elaborate and
                # then CakePB
                gate_route="veripb"
            elif [[ -f "$proof_dir/proof.out.pbp" || -f "$proof_dir/proof.out.derived.cnf" ]]; then
                # the structure pass left its sidecars: the two-stage gate
                # (VeriPB on the pass's proof, drat-trim on the extended
                # formula; plan section 11, 2026-10-07)
                gate_route="sidecars"
            fi
            if [[ "$gate_route" == "veripb" || -n "$DRAT_TRIM" ]]; then
                local checker_output=""
                local checker_status=""
                # Checker budget: 2x the solver time limit (matches feature_ablation.py's
                # _verify_result policy; verification runs off the timed path).
                if [[ -n "$gate_route" ]]; then
                    # (the outer limit a minute above the gate's own, so that the
                    # gate can say "checker-timeout" itself)
                    checker_output=$("$TIMEOUT_CMD" $((TIMEOUT * 2 + 60)) python3 "$REPO_ROOT/tools/proof_gate.py" "$solver_input" "$proof_dir/proof.out" --timeout $((TIMEOUT * 2)) 2>&1) || true
                else
                    checker_output=$("$TIMEOUT_CMD" $((TIMEOUT * 2)) "$DRAT_TRIM" "$solver_input" "$proof_dir/proof.out" 2>&1) || true
                fi
                checker_status=$(printf '%s\n' "$checker_output" | tr -d '\r')
                if [[ -z "$gate_route" ]] && echo "$checker_status" | grep -qx "s VERIFIED"; then
                    verified="ok"
                elif [[ -z "$gate_route" ]] && echo "$checker_status" | grep -qx "s ACCEPTED"; then
                    verified="ok"
                elif [[ -n "$gate_route" ]] && echo "$checker_status" | grep -qx "ok"; then
                    verified="ok"
                elif [[ -n "$gate_route" ]] && echo "$checker_status" | grep -qx "no-checker"; then
                    # the gate found no VeriPB or CakePB (tools/setup_checkers.sh installs no CakePB)
                    verified="no-checker"
                elif [[ -n "$gate_route" ]] && echo "$checker_status" | grep -qx "checker-timeout"; then
                    # the gate ran out of its time: no verdict, not a rejection
                    verified="checker-timeout"
                elif [[ -n "$gate_route" ]] && echo "$checker_status" | grep -q "^checker-error"; then
                    # a checker died (CakePB out of its heap, for one): no verdict
                    verified="checker-error"
                else
                    verified="FAIL"
                    {
                        echo "--- $name: DRAT proof rejected ---"
                        echo "$checker_output" | tail -5
                        echo ""
                    } >> "$ERRORS_LOG"
                fi
            else
                verified="no-checker"
            fi
        else
            verified="no-proof"
            {
                echo "--- $name: UNSAT but no proof.out ---"
                echo ""
            } >> "$ERRORS_LOG"
        fi
    fi

    # Clean up decompressed file and proof output
    [[ "$cnf" == *.cnf.gz || "$cnf" == *.cnf.xz ]] && rm -f "$solver_input"
    rm -rf "$proof_dir"

    # Log errors
    if [[ "$result" == "ERROR" ]]; then
        {
            echo "--- $name (exit=$exit_code) ---"
            if [[ ! -f "$result_json" ]]; then
                echo "missing solver result contract: $result_json"
            fi
            if [[ -n "$s_line" ]]; then
                echo "stdout s-line: $s_line"
            fi
            cat "$stderr_output"
            echo ""
        } >> "$ERRORS_LOG"
    fi

    # Clamp elapsed to timeout if it somehow ran over
    local clamped_time
    clamped_time=$(perl -e "printf '%.3f', ($elapsed > $TIMEOUT) ? $TIMEOUT : $elapsed")

    if [[ $CAPTURE_STATS_JSON -eq 1 ]]; then
        local stats_line=""
        stats_line=$(grep '^c JSON_STATS ' "$stderr_output" | tail -1 || true)
        if [[ -n "$stats_line" ]]; then
            python3 -c 'import json,sys
instance, result, verified, time_s, timeout_s, exit_code, payload = sys.argv[1:]
record = json.loads(payload)
record["instance"] = instance
record["bench_result"] = result
record["bench_verified"] = verified
record["bench_time_s"] = float(time_s)
record["bench_timeout_s"] = float(timeout_s)
record["bench_exit_code"] = int(exit_code)
print(json.dumps(record, sort_keys=True, separators=(",", ":")))' \
                "$name" "$result" "$verified" "$clamped_time" "$TIMEOUT" "$exit_code" \
                "${stats_line#c JSON_STATS }" >> "$STATS_JSONL" 2>>"$WARNINGS_LOG" || {
                echo "$name: failed to parse SAT_STATS_JSON payload" >> "$WARNINGS_LOG"
            }
        elif [[ "$result" != "TIMEOUT" ]]; then
            echo "$name: SAT_STATS_JSON=on but no JSON_STATS line was captured" >> "$WARNINGS_LOG"
        fi
    fi
    rm -f "$stderr_output"

    # Write CSV row
    echo "$name,$result,$verified,$clamped_time,$TIMEOUT,$exit_code" >> "$RESULTS_CSV"

    # Status line
    local status_icon verified_icon
    case "$result" in
        SAT)     status_icon="SAT    " ;;
        UNSAT)   status_icon="UNSAT  " ;;
        UNKNOWN) status_icon="UNKNOWN" ;;
        PARSE_ERROR) status_icon="PARSE " ;;
        TIMEOUT) status_icon="TIMEOUT" ;;
        ERROR)   status_icon="ERROR  " ;;
    esac
    case "$verified" in
        ok)         verified_icon="" ;;
        skip)       verified_icon="" ;;
        FAIL)       verified_icon=" [VERIFY FAIL]" ;;
        no-checker) verified_icon=" [no checker]" ;;
        no-proof)   verified_icon=" [no proof]" ;;
        checker-timeout) verified_icon=" [checker timeout]" ;;
        checker-error)   verified_icon=" [checker error]" ;;
    esac
    printf "[%3d/%d] %s %8.2fs  %s%s\n" "$idx" "$TOTAL" "$status_icon" "$clamped_time" "$name" "$verified_icon"
}

# Run all instances sequentially
for i in "${!CNF_FILES[@]}"; do
    run_instance "${CNF_FILES[$i]}" "$((i + 1))"
done

echo ""

# --- compute PAR-2 score ---
echo "=== Computing PAR-2 score ==="

# Read results CSV and compute
{
    read -r _header  # skip header
    while IFS=',' read -r name result verified time_s timeout_val exit_code; do
        case "$result" in
            SAT)
                SAT_COUNT=$((SAT_COUNT + 1))
                SOLVED=$((SOLVED + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + $time_s")
                ;;
            UNSAT)
                UNSAT_COUNT=$((UNSAT_COUNT + 1))
                SOLVED=$((SOLVED + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + $time_s")
                ;;
            UNKNOWN)
                UNKNOWN_COUNT=$((UNKNOWN_COUNT + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + 2 * $timeout_val")
                ;;
            TIMEOUT)
                TIMEOUT_COUNT=$((TIMEOUT_COUNT + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + 2 * $timeout_val")
                ;;
            ERROR)
                ERROR_COUNT=$((ERROR_COUNT + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + 2 * $timeout_val")
                ;;
            PARSE_ERROR)
                ERROR_COUNT=$((ERROR_COUNT + 1))
                TOTAL_TIME=$(perl -e "printf '%.3f', $TOTAL_TIME + 2 * $timeout_val")
                ;;
        esac
    done
} < "$RESULTS_CSV"

UNSOLVED=$((TOTAL - SOLVED))
PAR2="$TOTAL_TIME"

# --- summary ---
SUMMARY="$LOG_DIR/summary.log"
{
    echo "=== Benchmark Results: $SOLVER_NAME ==="
    echo "    Date:      $(date)"
    echo "    Timeout:   ${TIMEOUT}s"
    echo "    Memory:    ${MEMLIMIT_MB} MB"
    echo ""
    echo "    Instances: $TOTAL"
    echo "    Solved:    $SOLVED ($SAT_COUNT SAT + $UNSAT_COUNT UNSAT)"
    echo "    Unsolved:  $UNSOLVED ($TIMEOUT_COUNT timeout + $UNKNOWN_COUNT unknown + $ERROR_COUNT error)"
    echo ""
    echo "    PAR-2:     $PAR2"
    echo ""
    echo "    Results:   $RESULTS_CSV"
    if [[ -s "$STATS_JSONL" ]]; then
        echo "    Stats:     $STATS_JSONL"
    fi
    if [[ -s "$ERRORS_LOG" ]]; then
        echo "    Errors:    $ERRORS_LOG"
    fi
    if [[ -s "$WARNINGS_LOG" ]]; then
        echo "    Warnings:  $WARNINGS_LOG"
    fi
} | tee "$SUMMARY"

echo ""
echo "Done."
