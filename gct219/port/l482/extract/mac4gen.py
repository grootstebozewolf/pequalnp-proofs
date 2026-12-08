#!/usr/bin/env python3
"""t528u route A, step 1: per-leaf polynomial systems for the degree-4 Macaulay solve (Lean-form generators).
Generators = the 144 hB coefficient equations exactly as extracted in Lean (mkcoef/span_check generic model:
cW, pQ, pR, yW, Q1u, R1u, Y1u), hp-substituted at the leaf's pivots (parsed from L482Stubs.lean), plus for the S482
sub-chart leaves the Rabinowitsch pair z1*NA-1, z2*NB-1 (NA = 1-A1 r c-A2 r c, NB likewise, from the leaf's hNA/hNB).
Plain C482 leaves: no ND pair (mode noND). Then iterated linear elimination (any generator of total degree 1:
x := affine expression, x = the smallest variable with a constant coefficient), recorded in order.
Output: ../mac4/<leaf>.json  {vars, gens:[[ [exp..], num, den ]..] (eliminated system, primitive integer),
 elims:[[var, expr_str, gen_index_in_original]], orig_index:[..]}.  Deterministic.
Usage: [MAC4_HA=1] mac4gen.py [leafname ...]   (default: all sorry leaves; MAC4_HA=1 adds the 72 hA equations, file LEAF.hA.json)"""
import os, sys, re, json
import sympy as sp
from sympy import QQ
from sympy.polys.rings import ring
HERE = os.path.dirname(os.path.abspath(__file__)); L482 = os.path.join(HERE, '..')
sys.path.insert(0, HERE)
import span_check as S
OUT = os.path.join(L482, 'mac4')

def leaves():
    txt = open(os.path.join(L482, 'olean', 'L482Stubs.lean')).read()
    out = []
    for m in re.finditer(r'^lemma ((?:C|S)482_\w+) ((?:(?!\nlemma ).)*?) : False := by\n  (\w+)', txt, re.S | re.M):
        nm, body, first = m.group(1), m.group(2), m.group(3)
        if first != 'sorry': continue
        hp = re.search(r'\(hp : (.*?)\)\n', body).group(1)
        piv = [(a, int(r), int(c), int(v)) for a, r, c, v in re.findall(r'(A1|A2|B1|B2) (\d) (\d) = (\d)', hp)]
        na = re.search(r'\(hNA : 1 - A1 (\d) (\d) - A2 \d \d ≠ 0\)', body)
        nb = re.search(r'\(hNB : 1 - B1 (\d) (\d) - B2 \d \d ≠ 0\)', body)
        nd = ((int(na.group(1)), int(na.group(2))), (int(nb.group(1)), int(nb.group(2)))) if na else None
        assert (na is None) == (nb is None) == nm.startswith('C482'), nm
        out.append((nm, piv, nd))
    return out

def tdeg(p):
    return max((sum(m) for m in p.monoms()), default=-1)

def vname(a, r, c):
    return {'A1': f'a_{r}{c}', 'A2': f'b_{r}{c}', 'B1': f'c_{r}{c + 3}', 'B2': f'd_{r}{c + 3}'}[a]

KS = ('cW', 'pQ', 'pR', 'yW', 'Q1u', 'R1u', 'Y1u') + (('A',) if os.environ.get('MAC4_HA') else ())
TAG = '.hA' if os.environ.get('MAC4_HA') else ''
def build(nm, piv, nd, G0):
    s = {sp.Symbol(vname(a, r, c)): v for a, r, c, v in piv}
    gens = [sp.expand(e.subs(s)) for k in KS for e in G0[k]]
    src = [(k, i) for k in KS for i in range(len(G0[k]))]
    z1, z2 = sp.symbols('z1 z2')
    if nd:
        (ra, ca), (rb, cb) = nd
        gens.append(sp.expand(z1 * (1 - sp.Symbol(f'a_{ra}{ca}') - sp.Symbol(f'b_{ra}{ca}')) - 1)); src.append(('NA', 0))
        gens.append(sp.expand(z2 * (1 - sp.Symbol(f'c_{rb}{cb + 3}') - sp.Symbol(f'd_{rb}{cb + 3}')) - 1)); src.append(('NB', 0))
    keep = [i for i, g in enumerate(gens) if g != 0]
    vs = sorted({x for i in keep for x in gens[i].free_symbols}, key=str)
    R, *X = ring([str(v) for v in vs], QQ)
    P = [R(gens[i]) for i in keep]
    elims = []
    while True:
        lin = [(j, p) for j, p in enumerate(P) if p != 0 and tdeg(p) == 1]
        cand = None
        for j, p in lin:
            for k, x in enumerate(X):
                if p.degree(x) == 1:
                    cand = (j, k); break
            if cand: break
        if not cand: break
        j, k = cand; x = X[k]; p = P[j]
        # coefficient of x in the affine p
        cx = QQ(dict(p.terms())[tuple(1 if t == k else 0 for t in range(len(X)))])
        e = -(p - cx * x) * QQ(1) / cx
        elims.append((str(x), str(e.as_expr()), keep[j]))
        P = [q.compose(x, e) for q in P]
    vs2 = sorted({str(v) for q in P if q != 0 for v in q.as_expr().free_symbols})
    idx = {str(v): i for i, v in enumerate(vs)}
    out = []
    for j, q in enumerate(P):
        if q == 0: continue
        den = 1
        for _, cf in q.terms(): den = sp.ilcm(den, int(cf.denominator))
        terms = [([mo[idx[v]] for v in vs2], int(cf * den)) for mo, cf in q.terms()]
        g = 0
        for _, a in terms: g = sp.igcd(g, a)
        out.append({'i': keep[j], 'src': src[keep[j]], 'scale': [den, g], 'deg': tdeg(q),
                    'terms': [[mo, a // g] for mo, a in terms]})
    return {'leaf': nm, 'piv': piv, 'nd': nd, 'vars': vs2, 'elims': elims, 'gens': out,
            'n_orig': len(gens), 'n_nonzero': len(keep)}

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    G0 = S.generic()
    L = leaves(); want = set(sys.argv[1:])
    for nm, piv, nd in L:
        if want and nm not in want: continue
        d = build(nm, piv, nd, G0)
        json.dump(d, open(os.path.join(OUT, nm + TAG + '.json'), 'w'), sort_keys=True)
        degs = {}
        for g in d['gens']: degs[g['deg']] = degs.get(g['deg'], 0) + 1
        print(nm + TAG, 'vars', len(d['vars']), 'gens', len(d['gens']), 'elims', len(d['elims']), 'degs', sorted(degs.items()), flush=True)
