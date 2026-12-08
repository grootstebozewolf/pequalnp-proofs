#!/usr/bin/env python3
"""t557u: per-fact-module distribution from run_gl.log (last rc=0 entry per module): wall, RssAnon, per-decl kernel ms."""
import json, re, statistics as S
P = json.load(open('GL_plan.json')); mods = {m for v in P['facts'].values() for m in (v if isinstance(v, list) else [v])}
L = open('run_gl.log').read().splitlines(); rec = {}
for i, l in enumerate(L):
    m = re.match(r'^\S+ (\S+) rc=0 (\d+)s .*peak RssAnon (\d+) kB', l)
    if m and m.group(1) in mods:
        d = []
        for l2 in L[i + 1:]:
            mm = re.match(r'^  decl (\S+) (\d+) ms (\d+) products', l2)
            if not mm: break
            d.append((int(mm.group(2)), int(mm.group(3))))
        rec[m.group(1)] = (int(m.group(2)), int(m.group(3)) / 1048576, d)
print('fact modules with rc=0 entry', len(rec), 'of', len(mods), 'missing', sorted(mods - set(rec)))
w = sorted(r[0] for r in rec.values()); a = sorted(r[1] for r in rec.values()); ds = sorted(x[0] / 1000 for r in rec.values() for x in r[2])
f = lambda v: '%.2f/%.2f/%.2f' % (v[0], S.median(v), v[-1])
print('module wall s min/median/max', f(w)); print('module RssAnon GB min/median/max', f(a)); print('decls', len(ds), 'kernel s min/median/max', f(ds))
print('ms/product median %.2f' % S.median(x[0] / x[1] for r in rec.values() for x in r[2] if x[1]))
