#!/bin/bash
# Kernel-check the cycle-1/2 divDiff modules (M5: YuZengC{1,2}DBox*, DPair*, DDivDiff; 90 files in
# 3 import layers: 44 Box, 44 Pair, 2 DivDiff) on the Mac, JOBS at a time.
#
# MODE=lake (default): `lake build` of JOBS modules of one layer per batch. Lake writes the .trace
#   files, so a later `lake build Hilbert16` does not recompile these modules. (The .trace log
#   blow-up is gone since `allowNonModules = true`, a private commit.)
# MODE=lean: one `lake env lean -o` per module, as in run_c3_check_nophase0.sh. No .trace is written,
#   so a later `lake build` WILL recompile all these modules.
#
# Every unit runs under gtimeout, with up to 4 tries on timeout/kill (rc 124/137). Wall time and
# peak RSS (largest single process, from /usr/bin/time -l) are logged; MODE=lake also logs lake's
# per-module "Built … (time)" lines. Modules already logged as done are skipped on a re-run.
# SET=c3: the 250 cycle-3 modules of a private branch instead, in the layers of run_c3_check.sh:
#   A = YuZengC3DBox{j} + YuZengC3DPair{j}Z (timeout 900 s), B = YuZengC3DPair{j}K{g} (420 s),
#   C = YuZengC3DPair{j} (900 s). The order-2 library (Order2, Pair2*) must be built first.
# SET=c4slice: the cycle-4 slice modules of legs 2 and 3 (lean/Hilbert16/Ode/C4Slice/C4L{2,3}*,
#   from a private branch) in their 5 import layers: QB, then Box/EpLo/EpHi/Pair0Z, then Pair0K{g},
#   Pair0, Leg.
# SET=all: the M8 reference build. Every module of the Hilbert16 library (root and audits included;
#   the earlier Shi route is not in this release),
#   layer by layer in import order (cert/m8_layers.py), JOBS at a time, MODE=lake only. Optional
#   EXCLUDE=REGEX skips matching modules and their importers (e.g. provisional data).
# Usage: JOBS=5 [SET=c3|c4slice|all] bash cert/run_m5_c12_mac.sh
# Env: JOBS (5), MODE (lake), SET (c12), LIM (timeout s per unit; default 1800, per layer for c3/c4slice)
set -u
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
SET=${SET:-c12}
SUB=""; [ "$SET" = c4slice ] && SUB=C4Slice
DIR=Hilbert16/Ode${SUB:+/$SUB}; MP=Hilbert16.Ode${SUB:+.$SUB}
[ "$SET" = all ] && MP=""   # SET=all passes full module names
LOG=${LOG:-$ROOT/cert/m5_${SET}_build.log}; JOBS=${JOBS:-5}; MODE=${MODE:-lake}; LIM0=${LIM:-}
[ "$SET" = all ] && [ "$MODE" != lake ] && { echo "SET=all needs MODE=lake"; exit 1; }
TO=$(command -v gtimeout || command -v timeout) || { echo "need gtimeout (brew install coreutils)"; exit 1; }
cd "$ROOT/lean"
O=.lake/build/lib/lean/$DIR
mkdir -p "$O"   # lake env lean -o does not create it
layer() { ls "$DIR"/ | grep -E "$1" | sed 's/\.lean$//' | sort -V; }

# MODE=lake: one batch of modules (all from the same layer)
batch() {
  local todo=() m
  for m in "$@"; do grep -qs "^    DONE $m$" "$LOG" || todo+=("$m"); done
  [ ${#todo[@]} = 0 ] && return 0
  for a in 1 2 3 4; do
    local s=$(date +%s) out=$(mktemp)
    $TO -k 10 "$LIM" /usr/bin/time -l lake build $(for m in "${todo[@]}"; do printf '%s ' "${MP:+$MP.}$m"; done) > "$out" 2>&1
    local rc=$? rss=$(awk '/maximum resident set size/ {print $1}' "$out")
    echo "$(date '+%H:%M:%S') batch [${todo[*]}] rc=$rc wall=$(( $(date +%s) - s ))s maxRSS=$(( ${rss:-0} / 1048576 ))MB try=$a" >> "$LOG"
    grep -oE "Built Hilbert16[A-Za-z0-9_.]* \([0-9.]+m?s\)" "$out" | sed 's/^/    /' >> "$LOG"
    if [ $rc = 0 ]; then rm -f "$out"; for m in "${todo[@]}"; do echo "    DONE $m" >> "$LOG"; done; return 0; fi
    grep -B2 -A8 "error" "$out" | head -60 >> "$LOG"; rm -f "$out"
    [ $rc != 124 ] && [ $rc != 137 ] && return 1
  done
  return 1
}

# MODE=lean: one module with lake env lean -o
one() {
  local m=$1
  grep -qs "^    DONE $m$" "$LOG" && return 0
  for a in 1 2 3 4; do
    local s=$(date +%s) out=$(mktemp)
    $TO -k 10 "$LIM" /usr/bin/time -l lake env lean -o $O/$m.olean -i $O/$m.ilean $DIR/$m.lean > "$out" 2>&1
    local rc=$? rss=$(awk '/maximum resident set size/ {print $1}' "$out")
    echo "$(date '+%H:%M:%S') $m rc=$rc wall=$(( $(date +%s) - s ))s maxRSS=$(( ${rss:-0} / 1048576 ))MB try=$a" >> "$LOG"
    if [ $rc = 0 ]; then rm -f "$out"; echo "    DONE $m" >> "$LOG"; return 0; fi
    grep -B2 -A8 "error" "$out" | head -40 >> "$LOG"; rm -f "$out"
    [ $rc != 124 ] && [ $rc != 137 ] && return 1
  done
  return 1
}
export -f one batch; export LOG LIM TO O DIR MP

run_layer() {  # $1 = name, $2 = regex, $3 = default timeout (s)
  local mods; mods=$(layer "$2")
  export LIM=${LIM0:-$3}
  echo "$(date '+%H:%M:%S') layer $1: $(echo "$mods" | wc -l | tr -d ' ') modules, MODE=$MODE JOBS=$JOBS LIM=$LIM" >> "$LOG"
  if [ "$MODE" = lake ]; then
    echo "$mods" | xargs -n "$JOBS" bash -c 'batch "$@"' _ || return 1
  else
    echo "$mods" | xargs -P "$JOBS" -I{} bash -c 'one {}' || return 1
  fi
}

echo "$(date '+%H:%M:%S') M5 $SET build start (pid $$)" >> "$LOG"
case "$SET" in
  c12) run_layer Box '^YuZengC[12]DBox[0-9]+\.lean$' 1800 &&
       run_layer Pair '^YuZengC[12]DPair[0-9]+\.lean$' 1800 &&
       run_layer DivDiff '^YuZengC[12]DDivDiff\.lean$' 1800 ;;
  c3)  run_layer A '^YuZengC3D(Box[0-9]+|Pair[0-9]+Z)\.lean$' 900 &&
       run_layer B '^YuZengC3DPair[0-9]+K[0-9]+\.lean$' 420 &&
       run_layer C '^YuZengC3DPair[0-9]+\.lean$' 900 ;;
  c4slice)
       run_layer QB '^C4L[23]QB\.lean$' 600 &&
       run_layer A '^C4L[23](Box|EpLo|EpHi|Pair0Z)\.lean$' 900 &&
       run_layer K '^C4L[23]Pair0K[0-9]+\.lean$' 420 &&
       run_layer Pair '^C4L[23]Pair0\.lean$' 900 &&
       run_layer Leg '^C4L[23]Leg\.lean$' 600 ;;
  all)
       export LIM=${LIM0:-1800}
       LAYERS=$(python3 -I "$ROOT/cert/m8_layers.py" ${EXCLUDE:+--exclude "$EXCLUDE"}) || exit 1
       echo "$(date '+%H:%M:%S') $(python3 -I "$ROOT/cert/m8_layers.py" --summary ${EXCLUDE:+--exclude "$EXCLUDE"})" >> "$LOG"
       ok=0
       while read -r tag rest; do
         echo "$(date '+%H:%M:%S') layer $tag: $(echo $rest | wc -w | tr -d ' ') modules, JOBS=$JOBS LIM=$LIM" >> "$LOG"
         echo $rest | tr ' ' '\n' | xargs -n "$JOBS" bash -c 'batch "$@"' _ || { ok=1; break; }
       done <<< "$LAYERS"
       [ $ok = 0 ] ;;
  *)   echo "unknown SET=$SET"; false ;;
esac
rc=$?
echo "$(date '+%H:%M:%S') M5 $SET build end rc=$rc" >> "$LOG"
exit $rc
