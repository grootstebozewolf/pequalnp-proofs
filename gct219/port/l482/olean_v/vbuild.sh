#!/bin/bash
# t553u V check: rebuild the L482 chain with leaf S482_00_11_03_13__12_24 proved by GLL.leaf, into olean_v (shadowing l482/olean), then SorryDeps.
# Sources: olean_v/L482Stubs.lean (= olean/L482Stubs.lean + `import GLL` + leaf := GLL.leaf); the other chain modules come from olean/ (Port7m_r from m7/); SorryDeps.lean stays here; no copies.
P=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)   # .../gct219/port, repo-relative
R=$(cd "$P/../.." && pwd)                                # checkout root
# Lean project (pequalnp-proofs/lean, outside this repo): $LEANPROJ, else sibling of the checkout root (as l482/build.sh)
LEANPROJ=${LEANPROJ:-$( [ -d "$R/pequalnp-proofs/lean" ] && echo "$R/pequalnp-proofs/lean" || echo "$R/../pequalnp-proofs/lean" )}
V=$P/l482/olean_v; WD=$P/rsswd.sh
LP=$V:$P/l482/rpoly:$P/m7/olean:$P/ak7/olean:$P/cs7/f/olean:$P/k1/olean:$P/l482/olean
cd "$LEANPROJ" || exit 2
source "$P/mathlib_guard.sh" "$LEANPROJ" || exit 3   # restore scripts/bench/build, fail on any other mathlib diff
for m in "$@"; do
  s=$(date +%s); rm -f $V/peak_$m.txt
  case $m in L482Stubs|SorryDeps) D=$V;; Port7m_r) D=$P/m7;; *) D=$P/l482/olean;; esac
  if [ "$m" = SorryDeps ]; then o=""; else o="-o $V/$m.olean"; fi
  timeout --foreground -k 5 770 $WD $V/peak_$m.txt lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP exec lean -R $D $o $D/$m.lean" > $V/$m.out 2>&1
  rc=$?; echo "$(date +%H:%M:%S) $m rc=$rc $(( $(date +%s)-s ))s $(tail -1 $V/peak_$m.txt) errors=$(grep -cE ': error' $V/$m.out)" >> $V/vbuild.log
  [ $rc -eq 0 ] || exit 1
done
