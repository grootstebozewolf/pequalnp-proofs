import sys, json; sys.path.insert(0, 'gen')
import bridgecore as B
import sympy as sp
X = [sp.Symbol(v) for v in B.VARS]
def tosym(p):
    e = 0
    for k, v in p.items():
        mon = 1
        for i in range(B.NV):
            ex = (k >> (8 * i)) & 255
            if ex: mon *= X[i] ** ex
        e += v * mon
    return sp.expand(e)
PIV = [('A1',0,0,1),('A1',1,1,0),('A2',0,0,0),('A2',1,1,1),('B1',0,0,1),('B1',1,0,0),('B2',0,0,0),('B2',1,0,1)]
LIN = ['cWc1','cWc2','cWc3','cWc4','Q1u0c1','Q1u0c2','Q1u1c1','Q1u1c2','Q1u2c1','Q1u2c2']
def lin_polys():
    L = {}
    for a, r, c, v in PIV: L[f'piv_{a}{r}{c}'] = ('sub', B.atom(a, r, c), ('c', v))
    for n in LIN: L[n] = B.parse_explicit(B.defbody(n))
    return L
if __name__ == '__main__':
    d = json.load(open('../mac4/S482_00_11_03_13__12_24.json'))
    L = lin_polys()
    Ls = {n: tosym(B.toP(e)[1]) for n, e in L.items()}
    elim = X[26:]
    sol = sp.solve(list(Ls.values()), elim, dict=True); assert len(sol) == 1; sol = sol[0]
    assert set(sol) == set(elim), set(elim) - set(sol)
    cands = {}
    for n in ['pQc%d' % i for i in range(1, 11)] + [f'R1u{u}c{c}' for u in range(3) for c in range(1, 8)]:
        cands[n] = B.parse_explicit(B.defbody(n))
    for i in range(3):
        for mo in B.MONOS: cands[f'Y1C{mo}_u{i}'] = B.Y1C_ast(i, mo)
    red = {}
    for n, e in cands.items():
        r = sp.Poly(sp.expand(tosym(B.toP(e)[1]).subs(sol)), *X[:26])
        if not r.is_zero: red[n] = r
    for gi in [0, 1, 2, 71, 72, 73, 106, 107, 108, 109]:
        g = d['gens'][gi]; vs = d['vars']
        G = sp.Poly(sum(a * sp.Mul(*[sp.Symbol(v) ** e for v, e in zip(vs, m)]) for m, a in g['terms']), *X[:26])
        hits = []
        for n, r in red.items():
            if r.monoms() != G.monoms(): continue
            lam = sp.Rational(r.coeffs()[0]) / sp.Rational(G.coeffs()[0])
            if (r - G * lam).is_zero: hits.append((n, lam))
        print(gi, g['src'], hits)
