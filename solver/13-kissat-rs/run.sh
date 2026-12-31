#!/usr/bin/env bash
# run.sh <cnf_path> <output_dir> — SAT Competition interface (CLAUDE.md contract)
# plus the repo result.json/status.txt output contract expected by
# tools/smoke_test.sh. The binary itself is a faithful kissat CLI port; this
# wrapper maps the competition interface onto it.
set -uo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
CNF="$1"
OUTDIR="${2:-}"
# SAT_EXTRA_ARGS: extra kissat options for the binary, word-split (e.g.
# SAT_EXTRA_ARGS='--eliminateint=1000'); every interval and effort knob is a
# kissat option, so this is the whole constant-knob experiment (RL plan section
# 7 item 5b). Unset or empty expands to no words, so the command is unchanged.
# The parity oracle (tools/parity.py) calls the binary directly and is unaffected.
EXTRA_ARGS=${SAT_EXTRA_ARGS:-}

if [[ -z "$OUTDIR" ]]; then
  # shellcheck disable=SC2086  # word-splitting is the point
  exec "$SCRIPT_DIR/target/release/sat-solver" $EXTRA_ARGS "$CNF"
fi

# The count of decisions by role (--rolecount=1 with SAT_ROLE_FILE,
# src/roles.rs) is a measuring tool for direct runs of the binary.  Its role
# file is an input, and this wrapper cannot tell reliably whether that input
# is one of the files it writes, truncates or removes below.  So with an
# output directory and a role file named, nothing is run and no file is
# touched.
if [[ -n "${SAT_ROLE_FILE:-}" ]]; then
  echo "run.sh: SAT_ROLE_FILE is set: the count of decisions by role is for runs of the binary itself, not for a run with an output directory; nothing was run or written" >&2
  exit 1
fi
mkdir -p "$OUTDIR"
STDOUT_TMP="$OUTDIR/solver_stdout.tmp"
# The proof is one VeriPB proof (bead SAT-playground-m6x, the owner's choice of
# 2026-12-30, "Go with B"): the SAT Competition checks proof.out alone, with
# the one checker a team registers, and a refutation by a step of ours rests
# on clauses that only a VeriPB proof derives.  So the wrapper passes
# --veripb=1, and the binary's own default stays 0 (DRAT).  It comes before
# SAT_EXTRA_ARGS, so that --veripb=0 there gives the DRAT proof back (the
# later option wins).  While the binary runs, the DRAT lines go to
# proof.out.drat and a step's VeriPB proof and derived clauses to
# proof.out.pbp and proof.out.derived.cnf; at an UNSAT answer the binary
# writes proof.out and removes the three, and at any other end of its own it
# removes the DRAT part.  The wrapper removes none of them: which files are
# the binary's own only the binary knows (a binary stopped by a signal
# leaves its DRAT part).
#
# The files this wrapper writes, and the files behind its own stdout and
# stderr (a caller's `> out.txt`), which the binary cannot see behind the
# pipe to tee, go to the binary in SAT_POLICY_LOG_RESERVED (one path per
# line).  The binary refuses them, with the same normalization and alias
# rules as every other path (a wrapper-side re-implementation of those rules
# is how review rounds found trimming and hard-link gaps), as the RL log
# (SAT_POLICY_LOG, plan step A.5) and as the proof's parts and the stage's
# sidecars, which it would otherwise remove or write over.  So the list is
# passed whether a log is asked for or not (Codex review of route B, round
# 2: a stdout redirected to proof.out.drat was removed).  A list the caller
# set is kept, after the wrapper's own lines (round 3: replacing it removed
# a part the caller had reserved).
RESERVED=("$STDOUT_TMP" "$OUTDIR/proof.out" "$OUTDIR/model.txt" "$OUTDIR/status.txt" "$OUTDIR/result.json")
for fd in 1 2; do
  target=$(readlink -f "/proc/$$/fd/$fd" 2>/dev/null || true)
  if [[ -n "$target" && -f "$target" ]]; then RESERVED+=("$target"); fi
done
INHERITED_RESERVED=${SAT_POLICY_LOG_RESERVED:-}
SAT_POLICY_LOG_RESERVED=$(printf '%s\n' "${RESERVED[@]}")
if [[ -n "$INHERITED_RESERVED" ]]; then
  SAT_POLICY_LOG_RESERVED+=$'\n'"$INHERITED_RESERVED"
fi
export SAT_POLICY_LOG_RESERVED
# shellcheck disable=SC2086  # word-splitting is the point
"$SCRIPT_DIR/target/release/sat-solver" --veripb=1 $EXTRA_ARGS "$CNF" "$OUTDIR/proof.out" | tee "$STDOUT_TMP"
EXIT_CODE=${PIPESTATUS[0]}

SLINE=$(grep -m1 '^s ' "$STDOUT_TMP" || true)
case "$SLINE" in
  "s SATISFIABLE") STATUS=SAT ;;
  "s UNSATISFIABLE") STATUS=UNSAT ;;
  *) STATUS=UNKNOWN ;;
esac
# proof.out is only meaningful for UNSAT; drop it otherwise so validators
# never see a partial proof next to a SAT/UNKNOWN answer.
if [[ "$STATUS" != "UNSAT" ]]; then rm -f "$OUTDIR/proof.out"; fi
# model.txt: the v-line literals, one whitespace-separated stream (repo
# output contract; the solver binary itself is a faithful kissat CLI).
if [[ "$STATUS" == "SAT" ]]; then
  grep '^v ' "$STDOUT_TMP" | sed 's/^v //' | tr '\n' ' ' | sed 's/ $/\n/' > "$OUTDIR/model.txt"
fi
rm -f "$STDOUT_TMP"

printf '%s\n' "$STATUS" > "$OUTDIR/status.txt"
PROOF_JSON=null
[[ -f "$OUTDIR/proof.out" ]] && PROOF_JSON="\"$OUTDIR/proof.out\""
cat > "$OUTDIR/result.json" <<EOF
{
  "schema_version": 1,
  "status": "$STATUS",
  "exit_code": $EXIT_CODE,
  "status_file": "$OUTDIR/status.txt",
  "proof_file": $PROOF_JSON
}
EOF
exit 0
