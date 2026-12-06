"""P7aCs gap configuration, layer A (U-conditions on W only).  eta classes P={0,1,2}, Q={3,4}.
W = <1> + W0, W0 = W cap {aV . 0 = 0}.  On W0 (F): aA v r j = [1, c_j, -1-c_j]_r x_j for j in P.
Gap case: dim K = 2, dim E = 1:  W0 = <e, vs, g1, g2>,
  e : cols 3,4 of aA zero, x(e) != 0 (chart: x(e)_k = 1);   vs: cols 3,4 of aA all ones (so (2/3)*1 + vs in K, K not in W0);
  g1, g2: cols 3,4 = h1, h2 with {J, h1, h2} independent (chart on coordinates (c, a, b): h1 = e_a, h2 = e_b on {a,b},
  h1(c) = h2(c) = 0 after adding multiples of vs; gauge x(vs)_k = x(g1)_k = x(g2)_k = 0 via e).
U-conditions for all v = lam*1 + v0: aV and q equal on Q; G (via aEm: S1, Q2, G3 of v0) equal on P and on Q."""
import sympy as sp, pickle, itertools, sys
w = sp.Symbol('w'); A4 = sp.symbols('A0:4')
coords = [(r, col) for col in (3, 4) for r in range(3)]       # 6 coordinates of cols 3,4
def build(cpat, k, ca, cb, cc):
    xs = {}
    def xv(name):
        v = [sp.Symbol(f'{name}x{j}') for j in range(3)]
        if name == 'e': v[k] = sp.Integer(1)
        else: v[k] = sp.Integer(0)
        return v
    def hv(name, piv):
        h = {}
        for (r, col) in coords:
            if (r, col) == cc: h[(r, col)] = sp.Integer(0)
            elif (r, col) in (ca, cb): h[(r, col)] = sp.Integer(1 if (r, col) == piv else 0)
            else: h[(r, col)] = sp.Symbol(f'{name}h{r}{col}')
        return h
    vecs = {'e': (xv('e'), {cd: sp.Integer(0) for cd in coords}),
            's': (xv('s'), {cd: sp.Integer(1) for cd in coords}),
            'g': (xv('g'), hv('g', ca)), 'f': (xv('f'), hv('f', cb))}
    names = ['e', 's', 'g', 'f']
    X = [sum(A4[i]*vecs[n][0][j] for i, n in enumerate(names)) for j in range(3)]
    H = {cd: sum(A4[i]*vecs[n][1][cd] for i, n in enumerate(names)) for cd in coords}
    cj = [w if cpat[j] == 'w' else -1-w for j in range(3)]
    A = [[None]*5 for _ in range(3)]
    for j in range(3):
        f3 = [1, cj[j], -1-cj[j]]
        for r in range(3): A[r][j] = f3[r]*X[j]
    for (r, col) in coords: A[r][col] = H[(r, col)]
    Z = [[A[r][j] - sum(A[r])/3 for j in range(5)] for r in range(3)]
    return A, Z
def forms(Z, j):
    x, yy, zz = Z; tot = lambda v: sum(v)
    X, Y, ZZ = tot(x)-x[j], tot(yy)-yy[j], tot(zz)-zz[j]
    S1 = X + Y + ZZ
    XY = tot([x[l]*yy[l] for l in range(5)]) - x[j]*yy[j]
    XZ = tot([x[l]*zz[l] for l in range(5)]) - x[j]*zz[j]
    YZ = tot([yy[l]*zz[l] for l in range(5)]) - yy[j]*zz[j]
    Q2 = X*Y + X*ZZ + Y*ZZ - (XY + XZ + YZ)
    G3 = sum(x[l]*yy[m]*zz[n] for l in range(5) for m in range(5) for n in range(5) if len({j,l,m,n}) == 4)
    return [S1, Q2, G3]
def system(cpat, k, ca, cb, cc, tagged=False):
    A, Z = build(cpat, k, ca, cb, cc)
    aV = lambda j: A[0][j] + A[1][j] + A[2][j]
    q = lambda j: 2*(A[0][j]*A[1][j] + A[0][j]*A[2][j] + A[1][j]*A[2][j])
    diffs = [('aVQ', aV(4) - aV(3)), ('qQ', q(4) - q(3))]
    F = {j: forms(Z, j) for j in range(5)}
    for i, nm in enumerate(('S1', 'Q2', 'G3')):
        diffs += [(f'{nm}P1', F[1][i] - F[0][i]), (f'{nm}P2', F[2][i] - F[0][i]), (f'{nm}Q', F[4][i] - F[3][i])]
    eqs = []
    for tag, d in diffs:
        d = sp.expand(d)
        if d == 0: continue
        for c in sp.Poly(d, *A4).coeffs():
            c = sp.expand(sp.rem(sp.Poly(c, w), sp.Poly(w**2+w+1, w)).as_expr())
            if c != 0: eqs.append((tag, c))
    return eqs if tagged else sorted({c for _, c in eqs}, key=sp.default_sort_key)
if __name__ == '__main__':
    out = {}
    pats = {'www': 'www', 'wwW': 'wwW'}
    charts = [(ca, cb, cc) for cc in coords for ca, cb in itertools.permutations([d for d in coords if d != cc], 2) if ca < cb]
    for pn, cp in pats.items():
        for k in range(3):
            for ch in charts:
                out[(pn, k) + ch] = system(cp, k, *ch)
        print(pn, 'done', len(out), flush=True)
    pickle.dump(out, open('cs_eqs.pkl', 'wb'))
