#!/bin/bash
# usage: rsswd.sh <peaklog> <cmd...>
# Kills the process group if the largest single-process RssAnon in the tree >= 4 GiB (4,194,304 kB).
# Total VmRSS is logged too, but not used for killing: Lean's file-backed .olean mappings alone are ~6.4 GB.
peaklog=$1; shift
setsid "$@" &
pg=$!
pr=0; pa=0; pf=0
while kill -0 $pg 2>/dev/null; do
  for p in $(pgrep -g $pg); do
    read r a f < <(awk '/^VmRSS/{r=$2}/^RssAnon/{a=$2}/^RssFile/{f=$2}END{print r+0, a+0, f+0}' /proc/$p/status 2>/dev/null)
    [ ${r:-0} -gt $pr ] && pr=$r
    [ ${a:-0} -gt $pa ] && pa=$a
    [ ${f:-0} -gt $pf ] && pf=$f
    if [ ${a:-0} -ge 4194304 ]; then
      echo "WATCHDOG KILL: pid $p RssAnon ${a} kB >= 4 GiB" >> $peaklog; kill -9 -- -$pg; break 2
    fi
  done
  sleep 0.5
done
wait $pg; rc=$?
echo "peak single-proc VmRSS ${pr} kB; peak RssAnon ${pa} kB; peak RssFile ${pf} kB; exit $rc" >> $peaklog
exit $rc
