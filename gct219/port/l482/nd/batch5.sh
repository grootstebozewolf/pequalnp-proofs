#!/bin/bash
# usage: batch5.sh chart...   (4 lift subsets each, cap 120 s, 1 GiB)
cd /workspace/pequalnp/gct219/port/l482
for c in "$@"; do for z in m2,n1,n2 m2,n2 m2 n2; do
  timeout -k 5 --foreground 200 ../rsswd1g.sh nd/peak5_${c}_${z//,/}.txt ../venv/bin/python nd/nd5.py $c $z 300 1 100 2>&1 | grep -E "^chart|Error|Traceback" ; done; done
