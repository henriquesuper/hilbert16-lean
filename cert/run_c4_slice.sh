#!/bin/bash
# Build PROVISIONAL C4Slice modules one by one (only the ones using existing checkers), timing wall + max RSS.
# usage: run_c4_slice.sh MODULE...   (module names without .lean, in C4Slice/). Log: cert/c4_slice_build.log
# Portable: paths relative to this script. On macOS, `timeout` comes from `brew install coreutils` (gtimeout).
CERT=$(cd "$(dirname "$0")" && pwd)
cd "$CERT/../lean" || exit 1
LOG="$CERT/c4_slice_build.log"
TIMEOUT=$(command -v timeout || command -v gtimeout)
mkdir -p .lake/build/lib/lean/Hilbert16/Ode/C4Slice
for m in "$@"; do
  s=$(date +%s.%N)
  python3 "$CERT/timerss.py" /tmp/c4t_$m $TIMEOUT -k 10 1200 lake env lean -o .lake/build/lib/lean/Hilbert16/Ode/C4Slice/$m.olean \
     -i .lake/build/lib/lean/Hilbert16/Ode/C4Slice/$m.ilean Hilbert16/Ode/C4Slice/$m.lean > /tmp/c4err_$m.txt 2>&1; rc=$?
  read wall rss < <(tail -1 /tmp/c4t_$m)
  echo "$(date '+%H:%M:%S') $m rc=$rc wall=${wall}s maxrss=$((rss/1024))MB" >> $LOG
  [ $rc = 0 ] && rm -f /tmp/c4err_$m.txt
done
