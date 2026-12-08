#!/usr/bin/env python3
"""t501u R2/R3: independent sympy check (does NOT use crossl482.py or csL's model) that the generic extracted coefficient
equations of mkcoef.py / mkextract.py, after the chart's hp substitution, span exactly the CAS spans in csLBc_eqs<k>.json:
  hB: 144 = 69 m-monomial (cW 4, pQ 10, pR 20, yW 35) + 75 uB (Q1 6, R1 21, Y1 48)  vs  csLBc cW+pQ+pR+yW (144 entries)
  hA: 72 LA coefficients                                                             vs  csLBc A (72 entries)
Ranks over QQ by exact Fraction echelon. Chart reps: recomputed here with the csL orbit rule (row perm x P-col perm x Q swap,
unordered pivot pairs, first in itertools.combinations order) — combinatorial data only.
Usage: python3 span_check.py [charts]   (default all 18). Writes span_check.out next to this file."""
import os, sys, json, itertools
from fractions import Fraction
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); L482 = os.path.join(HERE, '..')
sys.path.insert(0, HERE)
import mkcoef as M

Ppos = [(r, j) for r in range(3) for j in range(3)]; Qpos = [(r, j) for r in range(3) for j in (3, 4)]
Gs = [(rp, cp, qp) for rp in itertools.permutations(range(3)) for cp in itertools.permutations(range(3)) for qp in ({3: 3, 4: 4}, {3: 4, 4: 3})]
act = lambda g, p: (g[0][p[0]], g[1][p[1]] if p[1] < 3 else g[2][p[1]])
seen, reps = set(), []
for pa, pb in itertools.combinations(Ppos, 2):
    for qa, qb in itertools.combinations(Qpos, 2):
        key = (frozenset([pa, pb]), frozenset([qa, qb]))
        if key in seen: continue
        reps.append((pa, pb, qa, qb))
        for g in Gs: seen.add((frozenset([act(g, pa), act(g, pb)]), frozenset([act(g, qa), act(g, qb)])))
assert len(reps) == 18, len(reps)

def rename(nm):
    a, *ix = nm.split('_')
    if a == 'A1': return f'a_{ix[0]}{ix[1]}'
    if a == 'A2': return f'b_{ix[0]}{ix[1]}'
    if a == 'B1': return f'c_{ix[0]}{int(ix[1]) + 3}'
    if a == 'B2': return f'd_{ix[0]}{int(ix[1]) + 3}'
    if a == 'l': return f'lam{ix[0]}'
    return f'{a}{ix[0]}'
SYM = {nm: sp.Symbol(rename(nm)) for nm in M.dn}

def coeff_polys(builders):
    """generic coefficient polynomials (as sympy exprs in csLBc names) of each builder, grouped."""
    out = []
    for f in builders:
        P = f()
        for mo, terms in sorted(M.split(P).items()):
            e = sp.Add(*[sp.Rational(int(c.numerator), int(c.denominator)) * sp.Mul(*[SYM[n] ** k for n, k in zip(M.dn, mon) if k]) for mon, c in terms])
            out.append(e)
    return out
GEN = {}
def generic():
    if GEN: return GEN
    hb = [('cW', [lambda: sum((M.t[i][j] for i in M.R4 for j in M.R5), M.Z0)]), ('pQ', [M.pQ]), ('pR', [M.pR]), ('yW', [M.yW]),
          ('Q1u', [lambda i=i: M.Q1(M.uB[i]) for i in range(3)]), ('R1u', [lambda i=i: M.R1(M.uB[i]) for i in range(3)]),
          ('Y1u', [lambda i=i: M.Y1(M.uB[i]) for i in range(3)])]
    for k, bs in hb: GEN[k] = coeff_polys(bs)
    GEN['A'] = coeff_polys([c[2] for c in M.comps_ha()])
    return GEN

def hp_subs(ch):
    pa, pb, qa, qb = ch; s = {}
    for nm, piv, one in (('a', (pa, pb), pa), ('b', (pa, pb), pb)):
        for p in piv: s[sp.Symbol(f'{nm}_{p[0]}{p[1]}')] = 1 if p == one else 0
    for nm, piv, one in (('c', (qa, qb), qa), ('d', (qa, qb), qb)):
        for p in piv: s[sp.Symbol(f'{nm}_{p[0]}{p[1]}')] = 1 if p == one else 0
    return s

class Ech:
    def __init__(s): s.rows = {}
    def add(s, v):
        v = dict(v)
        while v:
            k = max(v)
            if k in s.rows:
                f = v[k]
                for kk, c in s.rows[k].items():
                    nv = v.get(kk, 0) - f * c
                    if nv: v[kk] = nv
                    else: v.pop(kk, None)
            else:
                f = v[k]; s.rows[k] = {kk: c / f for kk, c in v.items()}; return True
        return False
def vecs(exprs, gens):
    out = []
    for e in exprs:
        e = sp.expand(e)
        if e == 0: continue
        P = sp.Poly(e, *gens)
        out.append({mon: Fraction(int(sp.fraction(c)[0]), int(sp.fraction(c)[1])) for mon, c in zip(P.monoms(), P.coeffs())})
    return out
def rank(vs):
    E = Ech(); return sum(E.add(v) for v in vs)

def main(charts):
    G0 = generic()
    lines = []
    for ci in charts:
        ch = reps[ci]; s = hp_subs(ch)
        raw = json.load(open(os.path.join(L482, f'csLBc_eqs{ci}.json')))
        cas = {k: [sp.sympify(x) for x in v] for k, v in raw['eqs'].items()}
        XB = [e.subs(s) for k in ('cW', 'pQ', 'pR', 'yW', 'Q1u', 'R1u', 'Y1u') for e in G0[k]]
        YB = [e for k in ('cW', 'pQ', 'pR', 'yW') for e in cas[k]]
        XA = [e.subs(s) for e in G0['A']]; YA = cas['A']
        res = []
        for nm, X, Y in (('B', XB, YB), ('A', XA, YA)):
            gens = sorted({x for e in X + Y for x in sp.expand(e).free_symbols}, key=str)
            vx, vy = vecs(X, gens), vecs(Y, gens)
            rx, ry, rxy = rank(vx), rank(vy), rank(vx + vy)
            res.append((nm, len(X), rx, ry, rxy, rx == ry == rxy))
        ok = all(r[-1] for r in res)
        line = f'chart {ci} {ch} ' + ' '.join(f'{nm}: n={n} rank(extracted)={rx} rank(CAS)={ry} rank(union)={rxy}' for nm, n, rx, ry, rxy, _ in res) + (' MATCH' if ok else ' MISMATCH')
        print(line, flush=True); lines.append(line)
    counts = {k: len(v) for k, v in G0.items()}
    lines.append(f'generic counts: {counts}')
    print(lines[-1])
    with open(os.path.join(HERE, 'span_check.out'), 'w') as fh: fh.write('\n'.join(lines) + '\n')
if __name__ == '__main__':
    main([int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else range(18))
