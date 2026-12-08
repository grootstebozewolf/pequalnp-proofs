#!/usr/bin/env python3
"""t551u: match every original generator of LEAF (mac4 json) to the Lean coefficient equation it comes from
(explicit pQ/R1u defs, generic Y1C/pRC/yWC chunk forms), via exact proportionality after the pivot + linear
substitution. Writes bridge_map_LEAF.json {gen index: [lean name, lambda]}. Deterministic. Usage: leafmatch.py LEAF"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bridgecore as B, bridgematch as BM
import sympy as sp
leaf = sys.argv[1]
d = json.load(open(f'../mac4/{leaf}.json'))
X = BM.X
Ls = {n: BM.tosym(B.toP(e)[1]) for n, e in BM.lin_polys().items()}
sol = sp.solve(list(Ls.values()), X[26:], dict=True); assert len(sol) == 1; sol = sol[0]
cands = {}
for n in ['pQc%d' % i for i in range(1, 11)] + [f'R1u{u}c{c}' for u in range(3) for c in range(1, 8)]:
    cands[n] = B.parse_explicit(B.defbody(n))
for i in range(3):
    for mo in B.MONOS: cands[f'Y1C{mo}_u{i}'] = B.fam_ast(f'Y1C{mo}_u{i}')
for mo in B.MONOS_PR: cands[f'pRC{mo}'] = B.fam_ast(f'pRC{mo}')
for mo in B.MONOS_YW: cands[f'yWC{mo}'] = B.fam_ast(f'yWC{mo}')
red = {}
for n, e in cands.items():
    r = sp.Poly(sp.expand(BM.tosym(B.toP(e)[1]).subs(sol)), *X[:26])
    if not r.is_zero: red[n] = r
out = {}
for gi, g in enumerate(d['gens']):
    if g['src'][0] in ('NA', 'NB'): out[gi] = [g['src'][0], '1']; continue
    G = sp.Poly(sum(a * sp.Mul(*[sp.Symbol(v) ** e for v, e in zip(d['vars'], m)]) for m, a in g['terms']), *X[:26])
    hits = []
    for n, r in red.items():
        if r.monoms() != G.monoms(): continue
        lam = sp.Rational(r.coeffs()[0]) / sp.Rational(G.coeffs()[0])
        if (r - G * lam).is_zero: hits.append((n, str(lam)))
    pref = {'pQ': 'pQc', 'R1u': 'R1u', 'Y1u': 'Y1C', 'pR': 'pRC', 'yW': 'yWC'}[g['src'][0]]
    hits = [h for h in hits if h[0].startswith(pref)]
    assert len(hits) == 1, (gi, g['src'], hits)
    out[gi] = list(hits[0])
json.dump(out, open(f'bridge_map_{leaf}.json', 'w'), indent=0, sort_keys=True)
print(len(out), 'matched')
