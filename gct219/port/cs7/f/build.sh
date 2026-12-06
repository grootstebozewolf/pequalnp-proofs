#!/bin/bash
# deterministic module build: chain, then cores two at a time
cd /workspace/pequalnp/pequalnp-proofs/lean
A=/workspace/pequalnp/gct219/port/cs7/f/olean
WD=/workspace/pequalnp/gct219/port/rsswd.sh
one() { rm -f $A/peak_$1.txt; s=$(date +%s); timeout --foreground -k 5 770 $WD $A/peak_$1.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$A exec lean -R $A -o $A/$1.olean $A/$1.lean" > $A/$1.out 2>&1; echo "$1 rc=$? $(( $(date +%s)-s ))s $(tail -1 $A/peak_$1.txt) errors=$(grep -c 'error' $A/$1.out)" >> $A/build.log; }
for m in "$@"; do
  if [[ $m == *+* ]]; then IFS=+ read a b <<< "$m"; one $a & one $b & wait; else one $m; fi
done
echo DONE >> $A/build.log
