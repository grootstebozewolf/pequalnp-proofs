#!/bin/bash
# usage: source mathlib_guard.sh <LEANPROJ>   (called by l482/build.sh and m7/build_m7.sh)
# Mathlib lives in <LEANPROJ>/.lake/packages (outside this repo). The box wipes folders named `build`, which deletes the tracked
# files scripts/bench/build/* and makes every Lean run print "mathlib: repository has local changes". Guard: restore exactly that
# folder with git checkout, then require a clean tree at the manifest pin; fail loudly (exit 3) on anything else.
_ML="$1/.lake/packages/mathlib"
if git -C "$_ML" rev-parse --git-dir >/dev/null 2>&1; then
  if git -C "$_ML" status --porcelain | grep -q '^ D scripts/bench/build/'; then
    echo "mathlib_guard: restoring scripts/bench/build (wiped)" >&2; git -C "$_ML" checkout -- scripts/bench/build
  fi
  _dirty=$(git -C "$_ML" status --porcelain)
  if [ -n "$_dirty" ]; then echo "mathlib_guard: FAIL mathlib has other local changes:" >&2; echo "$_dirty" >&2; exit 3; fi
  _want=$(python3 -c "import json,sys;print([p['rev'] for p in json.load(open(sys.argv[1]+'/lake-manifest.json'))['packages'] if p['name']=='mathlib'][0])" "$1")
  _have=$(git -C "$_ML" rev-parse HEAD)
  if [ "$_want" != "$_have" ]; then echo "mathlib_guard: FAIL mathlib HEAD $_have != manifest pin $_want" >&2; exit 3; fi
else
  echo "mathlib_guard: FAIL $_ML is not a git checkout" >&2; exit 3
fi
