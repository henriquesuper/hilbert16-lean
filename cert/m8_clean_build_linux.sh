#!/usr/bin/env bash
# M8 reproduction build on Linux (adapted from the SET=all mode of cert/run_m5_c12_mac.sh).
#
# Builds every module of the Hilbert16 library from scratch, layer by layer in import order
# (cert/m8_layers.py), JOBS modules per `lake build` batch, so at most JOBS `lean` processes run
# at once (this Lake has no -j). Then runs the final checks. Mathlib comes from the cache
# (`lake exe cache get`); no .olean of the project is reused.
#
# Linux differences from the Mac script: GNU `timeout` instead of gtimeout, GNU `/usr/bin/time -v`
# (Debian package `time`) instead of `time -l` (RSS in kB, not bytes), JOBS chosen from MemAvailable
# when not given, platform data recorded in the log.
#
# Usage (from anywhere; paths are relative to the repository root):
#   bash cert/m8_clean_build_linux.sh            # PHASE=all: cache, clean, build, checks
#   PHASE=build|check bash cert/m8_clean_build_linux.sh
#   DRYRUN=1 bash cert/m8_clean_build_linux.sh   # print the plan (layers, JOBS), build nothing
# Env:
#   JOBS     modules per batch (default: min(nproc, MemAvailable_GB / GB_PER_JOB), at least 1)
#   GB_PER_JOB  memory budget per lean process in GB (default 4; the order-2 K files peak ~3.6 GB)
#   LIM      timeout per batch in s (default 1800); a batch is retried up to 4 times on rc 124/137
#   EXCLUDE  regex: skip matching modules and their importers (only for provisional files)
#   ONLY     a module name: build only its import closure (pilot runs, not the build of record)
#   CLEAN    1 (default with PHASE=all) removes the project's build output before building and
#            starts a fresh LOG (the old one is renamed *.stale-<time>), so no earlier DONE counts
#   LOG      log file (default cert/m8_clean_build_linux.log)
# Resume: a module is skipped only if LOG has "DONE <module> key=<KEY>" with this run's KEY, a hash of
# the commit (git HEAD, plus a hash of uncommitted changes to tracked files, if any), lean-toolchain, lake-manifest.json
# and this script. Outside a git checkout the KEY is unique to the run, so nothing is resumed.
# Exit status: 0 only if every requested phase succeeded; any failed batch, audit or check -> 1.
set -u
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
PHASE=${PHASE:-all}; LIM=${LIM:-1800}; GB_PER_JOB=${GB_PER_JOB:-4}
LOG=${LOG:-$ROOT/cert/m8_clean_build_linux.log}
DRYRUN=${DRYRUN:-0}
[ "$PHASE" = all ] && CLEAN=${CLEAN:-1} || CLEAN=${CLEAN:-0}
if [ -z "${JOBS:-}" ]; then
  avail=$(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo)
  JOBS=$(( avail / GB_PER_JOB )); n=$(nproc); [ "$JOBS" -gt "$n" ] && JOBS=$n; [ "$JOBS" -lt 1 ] && JOBS=1
fi
TIME=/usr/bin/time
[ -x "$TIME" ] || { echo "need GNU time: sudo apt-get install time"; exit 1; }
command -v timeout >/dev/null || { echo "need GNU coreutils timeout"; exit 1; }
command -v lake >/dev/null || export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "need elan/lake on PATH"; exit 1; }
cd "$ROOT/lean"
if [ "$CLEAN" = 1 ] && [ "$DRYRUN" != 1 ] && [ -e "$LOG" ]; then
  STALE="$LOG.stale-$(date +%Y%m%d-%H%M%S)-$$"; mv "$LOG" "$STALE"
  echo "CLEAN=1: earlier log moved to $STALE; none of its DONE records count"
fi
COMMIT=$(git -C "$ROOT" rev-parse HEAD 2>/dev/null) || COMMIT="unknown-$$-$(date +%s%N)"
case "$COMMIT" in unknown-*) ;; *)
  [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no 2>/dev/null)" ] && \
    COMMIT="$COMMIT+dirty-$( (git -C "$ROOT" diff HEAD; git -C "$ROOT" status --porcelain --untracked-files=no) | sha256sum | cut -c1-16)" ;;
esac
KEY=$(printf 'commit=%s toolchain=%s manifest=%s script=%s' "$COMMIT" "$(cat lean-toolchain)" \
  "$(sha256sum lake-manifest.json 2>/dev/null | cut -d' ' -f1)" "$(sha256sum "$ROOT/cert/m8_clean_build_linux.sh" | cut -d' ' -f1)" \
  | sha256sum | cut -c1-32)
log() { echo "$(date '+%Y-%m-%d %H:%M:%S %Z') $*" | tee -a "$LOG"; }

platform() {
  log "platform: $(uname -srm); $(. /etc/os-release 2>/dev/null; echo "${PRETTY_NAME:-?}")"
  log "cpu: $(lscpu 2>/dev/null | awk -F: '/Model name/ {gsub(/^ +/,"",$2); print $2; exit}') x $(nproc)"
  log "memory: $(awk '/MemTotal/ {printf "%.1f GB total", $2/1048576} /MemAvailable/ {printf ", %.1f GB available", $2/1048576}' /proc/meminfo)"
  log "toolchain: $(cat lean-toolchain); $(lean --version 2>&1 | head -1)"
  log "repo: $(git -C "$ROOT" rev-parse HEAD 2>/dev/null || echo 'not a git checkout') $(git -C "$ROOT" status --porcelain 2>/dev/null | wc -l | tr -d ' ') uncommitted paths"
  log "resume key: $KEY (commit=$COMMIT CLEAN=$CLEAN)"
  local pre; pre=$(lean --print-prefix 2>/dev/null)
  log "toolchain bin: $pre/bin; sha256 lean=$(sha256sum "$pre/bin/lean" 2>/dev/null | cut -c1-64) lake=$(sha256sum "$pre/bin/lake" 2>/dev/null | cut -c1-64)"
  log "JOBS=$JOBS LIM=$LIM GB_PER_JOB=$GB_PER_JOB EXCLUDE=${EXCLUDE:-} ONLY=${ONLY:-}"
}

# one batch of modules from the same layer
batch() {
  local todo=() m
  for m in "$@"; do grep -qsFx "    DONE $m key=$KEY" "$LOG" || todo+=("$m"); done
  [ ${#todo[@]} = 0 ] && return 0
  for a in 1 2 3 4; do
    local s=$(date +%s) out=$(mktemp)
    timeout -k 10 "$LIM" "$TIME" -v lake build "${todo[@]}" > "$out" 2>&1
    local rc=$? rss=$(awk -F: '/Maximum resident set size/ {gsub(/ /,"",$2); print $2}' "$out")
    echo "$(date '+%H:%M:%S') batch [${todo[*]}] rc=$rc wall=$(( $(date +%s) - s ))s maxRSS=$(( ${rss:-0} / 1024 ))MB try=$a" >> "$LOG"
    grep -oE "Built Hilbert16[A-Za-z0-9_.]* \([0-9.]+m?s\)" "$out" | sed 's/^/    /' >> "$LOG"
    if [ $rc = 0 ]; then rm -f "$out"; for m in "${todo[@]}"; do echo "    DONE $m key=$KEY" >> "$LOG"; done; return 0; fi
    grep -B2 -A8 "error" "$out" | head -60 >> "$LOG"; rm -f "$out"
    [ $rc != 124 ] && [ $rc != 137 ] && return 1
  done
  return 1
}
export -f batch; export LOG LIM TIME KEY

layers() {  # layer lines "L<k> mod mod ...", optionally restricted to the closure of $ONLY
  local L; L=$(python3 -I "$ROOT/cert/m8_layers.py" ${EXCLUDE:+--exclude "$EXCLUDE"}) || return 1
  if [ -n "${ONLY:-}" ]; then
    printf '%s\n' "$L" | python3 -I -c '
import os, re, sys
lean, only = sys.argv[1], sys.argv[2]
def imps(m):
    p = os.path.join(lean, *m.split(".")) + ".lean"
    return [x for l in open(p, encoding="utf8") for mm in [re.match(r"\s*import\s+(.+)", l)] if mm
            for x in mm.group(1).split() if x.startswith("Hilbert16")]
seen, todo = set(), [only]
while todo:
    m = todo.pop()
    if m not in seen: seen.add(m); todo += imps(m)
for line in sys.stdin:
    tag, *ms = line.split()
    ms = [m for m in ms if m in seen]
    if ms: print(tag, *ms)' "$ROOT/lean" "$ONLY"
  else
    printf '%s\n' "$L"
  fi
}

do_build() {
  local LAYERS; LAYERS=$(layers) || { log "m8_layers.py failed"; return 1; }
  log "plan: $(printf '%s\n' "$LAYERS" | awk '{n+=NF-1} END {print n}') modules in $(printf '%s\n' "$LAYERS" | grep -c .) layers"
  if [ "$DRYRUN" = 1 ]; then printf '%s\n' "$LAYERS" | awk '{print $1, NF-1, "modules"}'; return 0; fi
  if [ "$CLEAN" = 1 ]; then
    log "removing the project's build output (Mathlib stays)"
    rm -rf .lake/build/lib/lean/Hilbert16 .lake/build/lib/lean/Hilbert16.* .lake/build/ir/Hilbert16*
  fi
  local s0=$(date +%s)
  while read -r tag rest; do
    [ -z "$tag" ] && continue
    echo "$(date '+%H:%M:%S') layer $tag: $(echo $rest | wc -w) modules, JOBS=$JOBS LIM=$LIM" >> "$LOG"
    echo $rest | tr ' ' '\n' | xargs -n "$JOBS" bash -c 'batch "$@"' _ || { log "layer $tag FAILED"; return 1; }
  done <<< "$LAYERS"
  log "build done: wall $(( $(date +%s) - s0 ))s; largest batch RSS $(grep -oE 'maxRSS=[0-9]+MB' "$LOG" | tr -dc '0-9\n' | sort -n | tail -1) MB"
  if [ -z "${ONLY:-}" ]; then
    lake build --no-build Hilbert16 >> "$LOG" 2>&1 && log "lake build --no-build Hilbert16: up to date" \
      || { log "lake build --no-build Hilbert16: NOT up to date"; return 1; }
  fi
}

do_check() {
  local rc=0 s out
  s=$(date +%s); out=$(mktemp)
  "$TIME" -v python3 "$ROOT/cert/check_no_sorry.py" --lean --tests > "$out" 2>&1 || rc=1
  grep -E 'lexical|NO-SORRY|non-standard|^    ' "$out" | tee -a "$LOG"
  log "check_no_sorry --lean --tests: rc=$rc wall=$(( $(date +%s) - s ))s maxRSS=$(( $(awk -F: '/Maximum resident/ {gsub(/ /,"",$2); print $2}' "$out") / 1024 ))MB"
  rm -f "$out"
  # every AxiomAudit*.lean: rc must be 0; theorems that use sorryAx are listed (none should; an
  # earlier route that used sorryAx is not in this release)
  for f in Hilbert16/AxiomAudit*.lean; do
    s=$(date +%s); out=$(mktemp)
    "$TIME" -v lake env lean "$f" > "$out" 2>&1; local r=$?
    local nth; nth=$(grep -c "depends on axioms" "$out")
    local sor; sor=$(grep "depends on axioms" "$out" | grep -E "sorryAx|ofReduceBool" | grep -oE "^'[^']+'" | tr '\n' ' ')
    log "audit $f: rc=$r wall=$(( $(date +%s) - s ))s, $nth theorems${sor:+; using sorryAx/ofReduceBool: $sor}"
    [ "$r" = 0 ] || rc=1
    grep -E "depends on axioms|does not depend on any axioms" "$out" >> "$LOG"
    rm -f "$out"
  done
  # the three final theorems, explicitly (unconditional names, once cycle 4 is closed)
  printf 'import Hilbert16\n#print axioms yuZeng_four_distinct_limitCycles\n#print axioms yuZeng_numLimitCycles_ge_four\n#print axioms four_le_hilbertNumber_two\n' > .lake/m8_final_audit.lean
  out=$(mktemp); lake env lean .lake/m8_final_audit.lean > "$out" 2>&1; local r=$?
  cat "$out" >> "$LOG"
  if [ $r = 0 ] && [ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$out")" = 3 ]; then
    log "final theorems: all three depend only on propext, Classical.choice, Quot.sound"
  else
    log "final theorems: NOT OK (missing, or other axioms; see log)"; rc=1
  fi
  rm -f "$out"
  return $rc
}

log "M8 clean build (Linux) PHASE=$PHASE start (pid $$)"
platform
rc=0
if [ "$PHASE" = all ] && [ "$DRYRUN" != 1 ]; then
  s=$(date +%s); lake exe cache get >> "$LOG" 2>&1 || { log "lake exe cache get FAILED"; exit 1; }
  log "lake exe cache get: $(( $(date +%s) - s ))s"
fi
case "$PHASE" in
  all)   do_build && { [ "$DRYRUN" = 1 ] || [ -n "${ONLY:-}" ] || do_check; } || rc=1 ;;
  build) do_build || rc=1 ;;
  check) do_check || rc=1 ;;
  *) echo "unknown PHASE=$PHASE"; exit 2 ;;
esac
log "M8 clean build (Linux) PHASE=$PHASE end rc=$rc"
exit $rc
