#!/bin/bash
# t553u: build GL modules; args = groups, "A+B" = two parallel jobs (max 2). Fail fast on rc!=0, a declaration > 60 s, or the run budget.
# RUN_T0 = epoch start of the run (160 min budget). Log: rpoly/run_gl.log (module rc, wall, RssAnon, per-batch kernel ms).
cd "$(dirname "$0")/.."
T0=${RUN_T0:-$(date +%s)}
for pair in "$@"; do
  if [ $(( $(date +%s) - T0 )) -gt 9600 ]; then echo "STOP budget 160 min $(date +%H:%M:%S)" >> rpoly/run_gl.log; exit 3; fi
  OUTDIR=$PWD/rpoly ./build.sh "$pair" > /dev/null 2>&1
  for m in ${pair//+/ }; do
    l=$(grep "^$m rc=" rpoly/build.log | tail -1)
    kt=$(grep -o "type checking took [0-9.]*m\?s" rpoly/$m.out | awk '{v=$4; if (v ~ /ms$/) {sub(/ms/,"",v); v/=1000} else sub(/s/,"",v); if (v>mx) mx=v} END{printf "maxTC=%.2fs", mx}')
    echo "$(date +%H:%M:%S) $l $kt" >> rpoly/run_gl.log
    case "$l" in *"rc=0 "*) ;; *) echo "STOP rc $m" >> rpoly/run_gl.log; exit 1;; esac
    awk '/^T [0-9.]+ start/{s[$2]=$4} /^T [0-9.]+ end/{d=$4-s[$2]; print "  decl", $2, d, "ms", $6, "products"; if (d>60000) bad=1} END{exit bad}' rpoly/$m.out >> rpoly/run_gl.log || { echo "STOP slow decl in $m" >> rpoly/run_gl.log; exit 2; }
  done
done
echo "GROUPDONE $(date +%H:%M:%S)" >> rpoly/run_gl.log
