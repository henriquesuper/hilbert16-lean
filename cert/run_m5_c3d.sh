#!/bin/bash
# M5 round 3b: resume cycle-3 split batch with a watchdog. Some lean processes run 3-19x slower for their whole
# life (whole trios at once; same content re-run alone is normal speed). Each module now gets `timeout` (K: 420 s,
# segment: 600 s) and up to 4 attempts. Skips modules already logged rc=0. Log: cert/m5_c3_build.log.
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd); export ROOT
LOG=$ROOT/cert/m5_c3_build.log
echo "$(date '+%H:%M:%S') round-3b watchdog batch start (pid $$)" >> $LOG
cd "$ROOT/lean"
one() { m=$1; lim=$2
  grep -q " $m rc=0 " $ROOT/cert/m5_c3_build.log && return 0
  for a in 1 2 3 4; do s=$(date +%s)
    timeout -k 10 $lim lake env lean -o .lake/build/lib/lean/Hilbert16/Ode/$m.olean -i .lake/build/lib/lean/Hilbert16/Ode/$m.ilean Hilbert16/Ode/$m.lean > /dev/null 2>$ROOT/cert/m5_c3_err_$m.txt; rc=$?
    echo "$(date '+%H:%M:%S') $m rc=$rc wall=$(( $(date +%s)-s ))s try=$a" >> $ROOT/cert/m5_c3_build.log
    [ $rc = 0 ] && { rm -f $ROOT/cert/m5_c3_err_$m.txt; return 0; }
    [ $rc != 124 ] && [ $rc != 137 ] && return 1
  done; }
export -f one
ls Hilbert16/Ode/ | grep -E '^YuZengC3DPair[0-9]+K[0-9]+\.lean$' | sed 's/\.lean$//' | sort -V | xargs -P3 -I{} bash -c 'one {} 420'
echo "$(date '+%H:%M:%S') phase B (kernel checks) done" >> $LOG
ls Hilbert16/Ode/ | grep -E '^YuZengC3DPair[0-9]+\.lean$' | sed 's/\.lean$//' | sort -V | xargs -P3 -I{} bash -c 'one {} 900'
echo "$(date '+%H:%M:%S') phase C (segment theorems) done; failures: $(ls $ROOT/cert/m5_c3_err_* 2>/dev/null | wc -l)" >> $LOG
