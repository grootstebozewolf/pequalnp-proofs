#!/bin/bash
# deterministic module build for k1 (pairs a+b run in parallel; never more than 2 lean jobs)
P=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)   # .../gct219/port
R=$(cd "$P/../.." && pwd)
LEANPROJ=${LEANPROJ:-$( [ -d "$R/pequalnp-proofs/lean" ] && echo "$R/pequalnp-proofs/lean" || echo "$R/../pequalnp-proofs/lean" )}
cd "$LEANPROJ" || exit 2
source "$P/mathlib_guard.sh" "$LEANPROJ" || exit 3
A=$P/k1/olean
AK=$P/ak7/olean
WD=$P/rsswd.sh
one() { rm -f $A/peak_$1.txt; s=$(date +%s); timeout --foreground -k 5 770 $WD $A/peak_$1.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$AK:$A exec lean -R $A -o $A/$1.olean $A/$1.lean" > $A/$1.out 2>&1; echo "$1 rc=$? $(( $(date +%s)-s ))s $(tail -1 $A/peak_$1.txt) errors=$(grep -c 'error' $A/$1.out)" >> $A/build.log; }
for m in "$@"; do
  if [[ $m == *+* ]]; then IFS=+ read a b <<< "$m"; one $a & one $b & wait; else one $m; fi
done
echo DONE >> $A/build.log
