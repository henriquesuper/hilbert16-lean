#!/bin/bash
# Cycle-3 divDiff check from scratch (portable copy of cert/run_m5_c3d.sh, same behaviour: one `lake env lean -o`
# per module, per-module `timeout`, up to 4 attempts on timeout/kill, skip modules already logged rc=0).
# Phases: 0 library deps via lake (Order2, Pair2*, AffStep and Mathlib-based deps), A Box+Z, B K-modules (kernel
# checks, ~3.75 GB peak each on Linux), C segment theorems Pair{j}, D axiom audit.
# Usage (from anywhere):  JOBS=8 bash cert/run_c3_check.sh
# Env: JOBS (parallel lean processes, default 8), TA/TK/TC (timeouts in s for phases A/B/C, default 900/420/900),
#      LOG (default cert/c3_check.log). On macOS install coreutils (brew install coreutils) for `gtimeout`.
set -u
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
export LOG=${LOG:-$ROOT/cert/c3_check.log}; export ERRDIR=$ROOT/cert
JOBS=${JOBS:-8}; TA=${TA:-900}; TK=${TK:-420}; TC=${TC:-900}
if command -v gtimeout >/dev/null; then export TO=gtimeout; elif command -v timeout >/dev/null; then export TO=timeout
else echo "need timeout (Linux) or gtimeout (macOS: brew install coreutils)"; exit 1; fi
cd "$ROOT/lean"
echo "$(date '+%H:%M:%S') c3 check start (pid $$, JOBS=$JOBS)" >> "$LOG"
lake exe cache get >> "$LOG" 2>&1
lake build Hilbert16.Ode.Pair2Seg Hilbert16.Ode.AffStep >> "$LOG" 2>&1 || { echo "phase 0 (lake build deps) FAILED, see $LOG"; exit 1; }
mkdir -p .lake/build/lib/lean/Hilbert16/Ode
echo "$(date '+%H:%M:%S') phase 0 (library deps) done" >> "$LOG"
one() { m=$1; lim=$2
  grep -qs " $m rc=0 " "$LOG" && return 0
  for a in 1 2 3 4; do s=$(date +%s)
    $TO -k 10 $lim lake env lean -o .lake/build/lib/lean/Hilbert16/Ode/$m.olean -i .lake/build/lib/lean/Hilbert16/Ode/$m.ilean Hilbert16/Ode/$m.lean > /dev/null 2>"$ERRDIR/c3_err_$m.txt"; rc=$?
    echo "$(date '+%H:%M:%S') $m rc=$rc wall=$(( $(date +%s)-s ))s try=$a" >> "$LOG"
    [ $rc = 0 ] && { rm -f "$ERRDIR/c3_err_$m.txt"; return 0; }
    [ $rc != 124 ] && [ $rc != 137 ] && return 1
  done; }
export -f one
mods() { ls Hilbert16/Ode/ | grep -E "$1" | sed 's/\.lean$//' | sort -V; }
mods '^YuZengC3D(Box[0-9]+|Pair[0-9]+Z)\.lean$' | xargs -P"$JOBS" -I{} bash -c "one {} $TA"
echo "$(date '+%H:%M:%S') phase A (Box, Z) done" >> "$LOG"
mods '^YuZengC3DPair[0-9]+K[0-9]+\.lean$' | xargs -P"$JOBS" -I{} bash -c "one {} $TK"
echo "$(date '+%H:%M:%S') phase B (kernel checks) done" >> "$LOG"
mods '^YuZengC3DPair[0-9]+\.lean$' | xargs -P"$JOBS" -I{} bash -c "one {} $TC"
NF=$(ls "$ERRDIR"/c3_err_* 2>/dev/null | wc -l | tr -d ' ')
echo "$(date '+%H:%M:%S') phase C (segment theorems) done; failures: $NF" >> "$LOG"
[ "$NF" = 0 ] || { echo "$NF module(s) failed, see $ERRDIR/c3_err_*.txt"; exit 1; }
lake env lean Hilbert16/AxiomAuditC3.lean > "$ROOT/cert/axiom_audit_c3.txt" 2>&1; rc=$?
echo "$(date '+%H:%M:%S') phase D (axiom audit) rc=$rc -> cert/axiom_audit_c3.txt" >> "$LOG"
cat "$ROOT/cert/axiom_audit_c3.txt"
