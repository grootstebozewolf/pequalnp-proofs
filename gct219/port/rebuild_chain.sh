#!/bin/bash
# Clean rebuild of the prerequisite Lean chain (ak7, cs7/f, k1 modules) on the restored Mathlib pin, in import order, at most 2 lean jobs.
# usage: ./rebuild_chain.sh   -> port/chain_rebuild.log (one line per module: rc, time, peaks, errors = '^.*: error' count, 'local changes' count)
P=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); R=$(cd "$P/../.." && pwd)
LEANPROJ=${LEANPROJ:-$( [ -d "$R/pequalnp-proofs/lean" ] && echo "$R/pequalnp-proofs/lean" || echo "$R/../pequalnp-proofs/lean" )}
cd "$LEANPROJ" || exit 2
source "$P/mathlib_guard.sh" "$LEANPROJ" || exit 3
LOG=$P/chain_rebuild.log; : > $LOG
DIRS=$P/ak7/olean:$P/cs7/f/olean:$P/k1/olean
# topological levels by `import` lines (non-Mathlib, non-PEqualNP imports resolved among our modules)
LEVELS=$(python3 - "$P" <<'PY'
import re, glob, os, sys
P = sys.argv[1]; mods = {}
for d in ('ak7/olean', 'cs7/f/olean', 'k1/olean'):
    for f in sorted(glob.glob(f'{P}/{d}/*.lean')):
        n = os.path.basename(f)[:-5]
        if os.path.exists(f[:-5] + '.olean'): mods[n] = (d, [x for x in re.findall(r'^import\s+(\S+)', open(f).read(), re.M)])
lvl = {}
def L(n):
    if n not in lvl: lvl[n] = 1 + max([L(x) for x in mods[n][1] if x in mods] or [-1])
    return lvl[n]
for n in mods: L(n)
for k in sorted(set(lvl.values())):
    print(' '.join(f'{mods[n][0]}/{n}' for n in sorted(n for n in mods if lvl[n] == k)))
PY
)
one() { d=${1%/*}; m=${1##*/}; A=$P/$d; rm -f $A/peak_$m.txt; s=$(date +%s)
  timeout --foreground -k 5 770 $P/rsswd.sh $A/peak_$m.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$DIRS exec lean -R $A -o $A/$m.olean $A/$m.lean" > $A/$m.out 2>&1; rc=$?
  echo "$d/$m rc=$rc $(( $(date +%s)-s ))s $(tail -1 $A/peak_$m.txt | cut -d';' -f2) errors=$(grep -cE '^.*: error' $A/$m.out) localchanges=$(grep -c 'local changes' $A/$m.out)" >> $LOG; }
while read -r line; do
  set -- $line; i=0
  while [ $i -lt $# ]; do a=${@:$((i+1)):1}; b=${@:$((i+2)):1}; if [ -n "$b" ]; then one $a & one $b & wait; else one $a; fi; i=$((i+2)); done
done <<< "$LEVELS"
echo DONE >> $LOG
