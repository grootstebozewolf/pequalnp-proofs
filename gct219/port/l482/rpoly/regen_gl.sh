#!/bin/bash
# t559u: regenerate the GL*.lean modules + GL_plan.json of leaf S482_00_11_03_13__12_24 from the committed inputs and compare with
# the committed manifest (rpoly/GL_manifest.sha256, sha256 of every generated file; these are the files that built, see STATE_lean_checker.txt).
#   ./regen_gl.sh            regenerate into a scratch dir, compare with the manifest (exit 1 on any difference)
#   ./regen_gl.sh --install  same, and on a match copy the generated files into rpoly/ (needed before building GL*; build.sh / run_gl.sh)
#   ./regen_gl.sh --update   (maintainers) rewrite the manifest from the fresh output
# Inputs (all in the repo): rpoly/cert_S482_00_11_03_13__12_24.json, mac4/S482_00_11_03_13__12_24.json[.gz], rpoly/bridge_map_*.json,
# olean/L482Extract*.lean, olean/L482Chunk*.lean (read by gen/bridgecore.py). Python: needs sympy 1.14 (set PY=..., default: python3,
# or <repo>/gct219/sympyvenv/bin/python if present). Arguments are those of the t557u run: leaf GL leaf 0 0 4 (4 bridge generators/module).
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)            # .../gct219/port/l482/rpoly
L=$(cd "$H/.." && pwd); LEAF=S482_00_11_03_13__12_24; MODE=${1:-check}
PY=${PY:-$( [ -x "$H/../../../sympyvenv/bin/python" ] && echo "$H/../../../sympyvenv/bin/python" || echo python3 )}
W=$(mktemp -d "${TMPDIR:-/tmp}/regen_gl.XXXXXX"); trap 'rm -rf "$W"' EXIT
mkdir "$W/rpoly" "$W/mac4"
ln -s "$H/cert_$LEAF.json" "$H/bridge_map_$LEAF.json" "$W/rpoly/"
if [ -f "$L/mac4/$LEAF.json" ]; then ln -s "$L/mac4/$LEAF.json" "$W/mac4/"; else gzip -dc "$L/mac4/$LEAF.json.gz" > "$W/mac4/$LEAF.json" || exit 2; fi
(cd "$W/rpoly" && "$PY" "$H/gen/mkgleaf.py" $LEAF GL leaf 0 0 4 > "$W/gen.out" 2>&1) || { cat "$W/gen.out"; echo "regen failed" >&2; exit 2; }
(cd "$W/rpoly" && LC_ALL=C sha256sum GL*.lean GL_plan.json | sort -k2) > "$W/new.sha256"
n=$(wc -l < "$W/new.sha256")
case $MODE in
  --update) cp "$W/new.sha256" "$H/GL_manifest.sha256"; echo "manifest updated: $n files"; exit 0;;
esac
if diff -q "$H/GL_manifest.sha256" "$W/new.sha256" > /dev/null; then echo "regen OK: $n files byte-identical to the manifest"
else echo "regen MISMATCH:" >&2; diff "$H/GL_manifest.sha256" "$W/new.sha256" | head -20 >&2; exit 1; fi
if [ "$MODE" = --install ]; then for f in $(cut -c67- "$W/new.sha256"); do cmp -s "$W/rpoly/$f" "$H/$f" || cp "$W/rpoly/$f" "$H/$f"; done; echo "installed into $H"; fi
