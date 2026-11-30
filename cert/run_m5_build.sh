#!/bin/bash
# Kernel-check the M5 segment certificates in batches of 3 (OOM guard). Logs to cert/m5_build.log
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT/lean"
LOG=$ROOT/cert/m5_build.log
while pgrep -f "lake build Hilbert16.Ode.YuZengC" >/dev/null; do sleep 5; done
echo "--- restart (batches of 3)" >> $LOG
T=()
for j in $(seq 0 33); do T+=(Hilbert16.Ode.YuZengC1DPair$j); done
for j in $(seq 0 9); do T+=(Hilbert16.Ode.YuZengC2DPair$j); done
for ((i=0; i<${#T[@]}; i+=3)); do
  B=("${T[@]:i:3}")
  s=$(date +%s)
  echo "$(date '+%H:%M:%S') batch ${B[*]}" >> $LOG
  lake build "${B[@]}" > /tmp/m5b_$i.log 2>&1
  rc=$?
  mx=NA
  echo "  rc=$rc wall=$(( $(date +%s) - s ))s errors=$(grep -c 'error:' /tmp/m5b_$i.log)" >> $LOG
  [ $rc -ne 0 ] && grep -A5 "error:" /tmp/m5b_$i.log | head -30 >> $LOG
done
echo "$(date '+%H:%M:%S') done" >> $LOG
