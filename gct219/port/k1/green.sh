#!/bin/bash
# build k1 modules from mods.json: X (point lemmas) pairs, then C (cores) pairs, then K1Cores. Skips nothing; deterministic order.
cd /workspace/pequalnp/gct219/port/k1
SKIP="${SKIP:-}"
pairs() { local a=(); for m in "$@"; do [[ " $SKIP " == *" $m "* ]] && continue; a+=($m); done; local i; for ((i=0;i<${#a[@]};i+=2)); do if [ -n "${a[i+1]}" ]; then echo "${a[i]}+${a[i+1]}"; else echo "${a[i]}"; fi; done; }
X=$(python3 -c "import json;print(' '.join(json.load(open('olean/mods.json'))['X']))")
C=$(python3 -c "import json;print(' '.join(json.load(open('olean/mods.json'))['C']))")
./build.sh $(pairs $X) $(pairs $C) K1Cores
