#!/usr/bin/env bash
# Run the kernels of the Lean toolchain over one NDJSON export (lean4export 3.1.0), one at a time,
# one thread each, under GNU time, each in its own session/process group, with a timeout and a
# memory guard that only ever signal that group. One RESULT line per checker on stdout and in LOG.
#
# Usage: bash cert/m8_run_checkers.sh EXPORT.ndjson [LABEL]
# Env:
#   CHECKERS    default "leanchecker leanchecker-paranoid lean4lean nanoda con-leche con-ron"
#   LIM         timeout per checker in s (default 7200); the group gets SIGTERM, then SIGKILL after
#               KILL_GRACE s (default 10)
#   MINFREE_MB  memory guard: kill this checker's group if MemAvailable falls below it (default 1500)
#   MAXRSS_MB   memory guard: kill it if the summed RSS of its group exceeds this (default 0 = off)
#   POLL        guard polling interval in s (default 1)
#   LOG         default cert/m8_checkers.log
#   CLEAN       1 = start a fresh LOG (the old one is renamed *.stale-<time>), so no earlier record
#               counts; 0 (default) = resume: a checker is skipped only if LOG has a DONE record with
#               exactly the same key (commit, export sha256, checker, executable sha256, flags,
#               threads, LIM, script sha256)
#   COMMIT      commit of the proof being checked (default: git rev-parse HEAD of this checkout,
#               plus "+dirty-<hash>" if tracked files have uncommitted changes; logs are untracked)
#   TOOLBIN     toolchain bin/ (default from lean/lean-toolchain)
#   TEST_CMD_<checker, - as _>  testing only: replace a checker's command line (used by the controls;
#               the key and the log record it as OVERRIDE)
#
# Statuses (code in the log):  A ACCEPTED   R REJECTED   D DECLINED (refused: unsupported feature or
#   non-permitted axiom)   T TIMEOUT   M OUT-OF-MEMORY (guard kill, or SIGKILL not sent by us)
#   E ERROR (bad usage, malformed input, internal failure, unrecognised output)
# leanchecker, leanchecker-paranoid and lean4lean accept sorryAx (any declared axiom): their ACCEPTED
# counts only together with the axiom check (cert/ndjson_axioms.py, always run here; `lake check
# --from-export` is the other admissible pairing). The script runs the axiom check unconditionally.
# Exit status: 0 only if every checker is ACCEPTED (run now or resumed) and the axiom check passes;
# 1 otherwise; 2 bad usage.
set -u
[ $# -ge 1 ] && [ -f "$1" ] || { echo "usage: $0 EXPORT.ndjson [LABEL]" >&2; exit 2; }
EXP=$(readlink -f "$1"); LABEL=${2:-$(basename "$1" .ndjson)}
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
SELF="$ROOT/cert/$(basename "${BASH_SOURCE[0]}")"
if [ -z "${TOOLBIN:-}" ]; then
  TC=$(sed 's/.*://' "$ROOT/lean/lean-toolchain" 2>/dev/null) || TC=""
  TOOLBIN=$HOME/.elan/toolchains/leanprover--lean4---$TC/bin
fi
LIM=${LIM:-7200}; KILL_GRACE=${KILL_GRACE:-10}; MINFREE_MB=${MINFREE_MB:-1500}; MAXRSS_MB=${MAXRSS_MB:-0}
POLL=${POLL:-1}; LOG=${LOG:-$ROOT/cert/m8_checkers.log}; CLEAN=${CLEAN:-0}
CHECKERS=${CHECKERS:-"leanchecker leanchecker-paranoid lean4lean nanoda con-leche con-ron"}
AXIOMS_ALLOWED="propext,Classical.choice,Quot.sound"
AXIOM_BLIND="leanchecker leanchecker-paranoid lean4lean"
TIME=/usr/bin/time
[ -x "$TIME" ] || { echo "need GNU time (/usr/bin/time)" >&2; exit 2; }
command -v setsid >/dev/null || { echo "need setsid (util-linux)" >&2; exit 2; }
ts() { date '+%F %T %Z'; }
logl() { echo "$*" | tee -a "$LOG"; }

if [ -z "${COMMIT:-}" ]; then
  COMMIT=$(git -C "$ROOT" rev-parse HEAD 2>/dev/null) || COMMIT=unknown
  if [ "$COMMIT" != unknown ] && [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no 2>/dev/null)" ]; then
    COMMIT="$COMMIT+dirty-$( (git -C "$ROOT" diff HEAD; git -C "$ROOT" status --porcelain --untracked-files=no) | sha256sum | cut -c1-16)"
  fi
fi
if [ "$CLEAN" = 1 ] && [ -e "$LOG" ]; then
  STALE="$LOG.stale-$(date +%Y%m%d-%H%M%S)-$$"; mv "$LOG" "$STALE"
  echo "CLEAN=1: earlier log moved to $STALE; none of its records count" >&2
fi
: >> "$LOG"

EXP_SHA=$(sha256sum "$EXP" | cut -d' ' -f1)
SELF_SHA=$(sha256sum "$SELF" | cut -d' ' -f1)
WORK=$(mktemp -d); trap 'rm -rf "$WORK"' EXIT
cat > "$WORK/nanoda.json" <<JSON
{"export_file_path": "$EXP", "num_threads": 1, "nat_extension": true, "string_extension": true,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "print_success_message": true}
JSON

exe() {  # executable of a checker
  case "$1" in
    leanchecker|leanchecker-paranoid|lean4lean|con-leche|con-ron) echo "$TOOLBIN/$1" ;;
    nanoda) echo "$TOOLBIN/nanoda_bin" ;;
    *) echo "" ;;
  esac
}
args() {  # flags after the executable; EXP stands for the export (the key uses the literal "EXP")
  case "$1" in
    leanchecker|leanchecker-paranoid) echo "--from-export EXP" ;;   # single-threaded
    lean4lean) echo "--import EXP" ;;
    nanoda)    echo "CONFIG(num_threads=1,nat_extension,string_extension,permitted_axioms=$AXIOMS_ALLOWED,unpermitted_axiom_hard_error)" ;;
    con-leche|con-ron) echo "--verified --jobs=1 EXP" ;;   # --verified: the mode the soundness theorem covers
  esac
}
override() { local v="TEST_CMD_${1//-/_}"; echo "${!v:-}"; }
runcmd() {  # the argv, one word per line
  local o; o=$(override "$1")
  if [ -n "$o" ]; then echo "$o" | tr ' ' '\n'; return; fi
  echo "$(exe "$1")"
  case "$1" in
    nanoda) echo "$WORK/nanoda.json" ;;
    *) args "$1" | tr ' ' '\n' | sed "s|^EXP$|$EXP|" ;;
  esac
}
exe_id() {  # sha256 and version of an executable
  local x=$1 v=""
  [ -x "$x" ] || { echo "missing"; return; }
  case "$(basename "$x")" in
    nanoda_bin) v=$("$x" -h </dev/null 2>&1 | head -1) ;;
  esac
  echo "sha256=$(sha256sum "$x" | cut -d' ' -f1)${v:+ version=\"$v\"}"
}

classify() {  # checker rc outfile -> "CODE STATUS"
  local c=$1 rc=$2 out=$3
  case "$c" in
    con-leche|con-ron)
      case "$rc" in 0) grep -q 'accepted .* (--verified)' "$out" && echo "A ACCEPTED" || echo "E ERROR";;
                    1) echo "R REJECTED";; 2) echo "D DECLINED";; *) echo "E ERROR";; esac ;;
    nanoda)
      if [ "$rc" = 0 ]; then grep -q 'with no typechecker errors' "$out" && echo "A ACCEPTED" || echo "E ERROR"
      elif grep -q 'unpermitted axiom' "$out"; then echo "D DECLINED"
      elif grep -q 'panicked at src/tc.rs' "$out"; then echo "R REJECTED"   # assertion in the type checker
      else echo "E ERROR"; fi ;;
    leanchecker|leanchecker-paranoid)
      if [ "$rc" = 0 ]; then grep -q 'accepts the solution' "$out" && echo "A ACCEPTED" || echo "E ERROR"
      elif grep -qE 'uncaught exception: (Invalid JSON|Expected JSON)' "$out"; then echo "E ERROR"
      elif [ "$rc" = 1 ]; then echo "R REJECTED"; else echo "E ERROR"; fi ;;
    lean4lean)
      if [ "$rc" = 0 ]; then grep -qE '^checked [0-9]+ declarations' "$out" && echo "A ACCEPTED" || echo "E ERROR"
      elif grep -qE 'uncaught exception: (Invalid JSON|Expected JSON)' "$out"; then echo "E ERROR"
      elif [ "$rc" = 1 ]; then echo "R REJECTED"; else echo "E ERROR"; fi ;;
    *) # overridden test commands: plain convention 0/1/2, anything else ERROR
      case "$rc" in 0) echo "A ACCEPTED";; 1) echo "R REJECTED";; 2) echo "D DECLINED";; *) echo "E ERROR";; esac ;;
  esac
}

killgroup() {  # signal only this run's own group; never our own
  local pg=$1
  [ -n "$pg" ] && [ "$pg" -gt 1 ] && [ "$pg" != "$(ps -o pgid= -p $$ | tr -d ' ')" ] || return 1
  kill -TERM -- "-$pg" 2>/dev/null
  local t=0; while [ $t -lt "$KILL_GRACE" ] && pgrep -g "$pg" >/dev/null; do sleep 1; t=$((t+1)); done
  pgrep -g "$pg" >/dev/null && kill -KILL -- "-$pg" 2>/dev/null
  return 0
}
grouprss() { ps -o rss= -g "$1" 2>/dev/null | awk '{s+=$1} END {print int(s/1024)}'; }

logl "# $(ts) run pid=$$ label=$LABEL commit=$COMMIT"
logl "# export=$EXP size=$(stat -c %s "$EXP") lines=$(wc -l < "$EXP") sha256=$EXP_SHA"
logl "# script=$SELF sha256=$SELF_SHA LIM=$LIM KILL_GRACE=$KILL_GRACE MINFREE_MB=$MINFREE_MB MAXRSS_MB=$MAXRSS_MB threads=1 CLEAN=$CLEAN"
[ "$COMMIT" = unknown ] && logl "# commit unknown (not a git checkout, COMMIT not set): no record of this run can be resumed"
logl "# toolbin=$TOOLBIN lean=$("$TOOLBIN/lean" --version 2>/dev/null | head -1)"
case " $CHECKERS " in *" leanchecker "*|*" leanchecker-paranoid "*|*" lean4lean "*)
  logl "# rule M8: leanchecker, leanchecker-paranoid and lean4lean accept sorryAx; their verdict counts only paired with the axiom check below";;
esac

FAIL=0; declare -A ST
for c in $CHECKERS; do
  mapfile -t ARGV < <(runcmd "$c")
  ov=$(override "$c")
  x=${ARGV[0]}; id=$(exe_id "$x")
  logl "# tool $c exe=$x $id${ov:+ OVERRIDE}"
  cfg="commit=$COMMIT export_sha256=$EXP_SHA checker=$c exe_$id flags=$( [ -n "$ov" ] && echo "OVERRIDE:$ov" || args "$c") threads=1 LIM=$LIM script_sha256=$SELF_SHA"
  key=$(printf '%s' "$cfg" | sha256sum | cut -c1-32)
  prev=$(grep -E "^DONE key=$key " "$LOG" | tail -1)
  if [ "$CLEAN" != 1 ] && [ "$COMMIT" != unknown ] && [ -n "$prev" ]; then
    code=$(echo "$prev" | sed -E 's/.* code=([A-Z]) .*/\1/'); st=$(echo "$prev" | sed -E 's/.* status=([A-Z-]+).*/\1/')
    logl "RESULT $LABEL | $c | code=$code status=$st | resumed from DONE key=$key"
    ST[$c]=$st; [ "$st" = ACCEPTED ] || FAIL=1; continue
  fi
  if [ "$id" = missing ]; then
    logl "RESULT $LABEL | $c | code=E status=ERROR | executable missing: $x"; ST[$c]=ERROR; FAIL=1; continue
  fi
  out="$WORK/$c.out"; pgf="$WORK/$c.pgid"; rm -f "$pgf"
  s0=$(date +%s)
  LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 setsid -w bash -c 'echo $$ > "$0"; exec "$@"' "$pgf" \
    "$TIME" -v "${ARGV[@]}" > "$out" 2>&1 </dev/null &
  pid=$!
  for _ in $(seq 50); do [ -s "$pgf" ] && break; sleep 0.1; done
  pg=$(cat "$pgf" 2>/dev/null)
  guard=""; kind=""; peak=0
  while kill -0 "$pid" 2>/dev/null; do
    now=$(date +%s)
    avail=$(awk '/MemAvailable/ {print int($2/1024)}' /proc/meminfo)
    g=$(grouprss "$pg"); [ "${g:-0}" -gt "$peak" ] && peak=$g
    if [ $((now - s0)) -ge "$LIM" ]; then kind=T; guard="timeout after ${LIM}s: group $pg terminated"
    elif [ "$avail" -lt "$MINFREE_MB" ]; then kind=M; guard="memory guard: MemAvailable=${avail}MB < ${MINFREE_MB}MB: group $pg killed"
    elif [ "$MAXRSS_MB" -gt 0 ] && [ "${g:-0}" -gt "$MAXRSS_MB" ]; then kind=M; guard="memory guard: group RSS=${g}MB > ${MAXRSS_MB}MB: group $pg killed"
    fi
    if [ -n "$kind" ]; then killgroup "$pg" || guard="$guard (REFUSED: bad pgid '$pg')"; break; fi
    sleep "$POLL"
  done
  wait "$pid"; rc=$?
  wall=$(( $(date +%s) - s0 ))
  rss=$(awk -F: '/Maximum resident set size/ {gsub(/ /,"",$2); print int($2/1024)}' "$out")
  if [ -n "$kind" ]; then
    [ $kind = T ] && cs="T TIMEOUT" || cs="M OUT-OF-MEMORY"
  elif [ "$rc" = 137 ] || grep -q 'Command terminated by signal 9' "$out"; then
    cs="M OUT-OF-MEMORY"; guard="SIGKILL not sent by this script (kernel OOM killer?)"
  else
    cs=$(classify "$( [ -n "$ov" ] && echo override || echo "$c")" "$rc" "$out")   # GNU time exits with the child's rc
  fi
  code=${cs%% *}; st=${cs#* }
  msg=$(grep -vE '^\s|Command (being timed|exited)|^con-(leche|ron): stats' "$out" | grep -v '^$' | tail -2 | tr '\n' ' ' | cut -c1-300)
  logl "RESULT $LABEL | $c | code=$code status=$st | rc=$rc | wall=${wall}s | maxRSS=${rss:-${peak}}MB | ${guard:-$msg}"
  case "$COMMIT:$st" in unknown:*) ;; *:ACCEPTED|*:REJECTED|*:DECLINED) echo "DONE key=$key code=$code status=$st label=$LABEL checker=$c $cfg" >> "$LOG";; esac
  cp "$out" "${LOG%.log}_${LABEL}_$c.out" 2>/dev/null
  ST[$c]=$st; [ "$st" = ACCEPTED ] || FAIL=1
done

# axiom check (always; it is what makes the axiom-blind verdicts meaningful)
ax=$(python3 "$ROOT/cert/ndjson_axioms.py" "$EXP" --allow "$AXIOMS_ALLOWED" 2>&1); arc=$?
printf '%s\n' "$ax" | sed "s/^/$LABEL | ndjson_axioms | /" | tee -a "$LOG"
case $arc in 0) ast=ACCEPTED; acode=A;; 1) ast=DECLINED; acode=D;; *) ast=ERROR; acode=E;; esac
logl "RESULT $LABEL | ndjson_axioms | code=$acode status=$ast | rc=$arc | allowed=$AXIOMS_ALLOWED"
[ $arc = 0 ] || FAIL=1
blind=""; for c in $AXIOM_BLIND; do [ "${ST[$c]:-}" = ACCEPTED ] && blind+="$c "; done
[ -n "$blind" ] && logl "# pairing: ${blind}accepted; axiom check $( [ $arc = 0 ] && echo 'passed: pairing satisfied' || echo 'FAILED: their acceptance does not count')"
logl "FINAL $LABEL | $( [ $FAIL = 0 ] && echo 'OK: all accepted, axioms permitted' || echo 'FAIL') | exit=$FAIL | $(for c in $CHECKERS; do printf '%s=%s ' "$c" "${ST[$c]:-?}"; done)ndjson_axioms=$ast"
exit $FAIL
