#!/bin/bash
# build split modules (sequential chain) and optionally a main file: ./build_m7.sh P7mS1 P7mS2 ... [main:<file>]
P=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)   # .../gct219/port, repo-relative
R=$(cd "$P/../.." && pwd)                                # checkout root (scratch: /…/pequalnp, worktree: wt-*)
# Lean project (pequalnp-proofs/lean, outside this repo): $LEANPROJ, else sibling of the checkout root
LEANPROJ=${LEANPROJ:-$( [ -d "$R/pequalnp-proofs/lean" ] && echo "$R/pequalnp-proofs/lean" || echo "$R/../pequalnp-proofs/lean" )}
cd "$LEANPROJ" || exit 2
source "$P/mathlib_guard.sh" "$LEANPROJ" || exit 3   # restore scripts/bench/build, fail on any other mathlib diff
A=${OUTDIR:-$P/m7/olean}
LP=$P/m7/olean:$P/ak7/olean:$P/cs7/f/olean:$P/k1/olean:$P/l482/olean:$A${EXTRA_LP:+:$EXTRA_LP}   # t551u: EXTRA_LP (e.g. rpoly) for the leaf proof modules
WD=$P/rsswd.sh
one() { rm -f $A/peak_$1.txt; s=$(date +%s); timeout --foreground -k 5 770 $WD $A/peak_$1.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP exec lean -R $A -o $A/$1.olean $A/$1.lean" > $A/$1.out 2>&1; echo "$1 rc=$? $(( $(date +%s)-s ))s $(tail -1 $A/peak_$1.txt) errors=$(grep -cE '^.*: error' $A/$1.out)" >> $A/build.log; }
mainf() { f=$1; b=$(basename $f .lean); rm -f $A/peak_$b.txt; s=$(date +%s); timeout --foreground -k 5 770 $WD $A/peak_$b.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP exec lean $P/m7/$f" > $A/$b.out 2>&1; echo "$b rc=$? $(( $(date +%s)-s ))s $(tail -1 $A/peak_$b.txt) errors=$(grep -cE '^.*: error' $A/$b.out)" >> $A/build.log; }
# t509u: DegenCase also emits $A/DegenCase.olean so L482Param can `import DegenCase`.
degen() { d=$P/l482/degen; b=DegenCase; rm -f $d/peak_$b.txt; s=$(date +%s); timeout --foreground -k 5 770 $WD $d/peak_$b.txt lake env bash -c "exec lean -R $d -o $A/$b.olean $d/$b.lean" > $d/$b.out 2>&1; echo "$b rc=$? $(( $(date +%s)-s ))s $(tail -1 $d/peak_$b.txt) errors=$(grep -cE '^.*: error' $d/$b.out)" >> $A/build.log; }
for m in "$@"; do
  if [[ $m == main:* ]]; then mainf ${m#main:}; elif [[ $m == DegenCase ]]; then degen; elif [[ $m == *+* ]]; then IFS=+ read a b <<< "$m"; one $a & one $b & wait; else one $m; fi
done
echo DONE >> $A/build.log
