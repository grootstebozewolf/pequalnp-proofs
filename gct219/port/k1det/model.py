"""Lean-faithful sympy model of the P7aAk kernel-1 branch (pairs via P7gV, lambda via 1 in W)."""
import sympy as sp, re, itertools
AK = '/workspace/pequalnp/gct219/port/ak7/olean/AkCores.lean'
line = [l for l in open(AK) if l.startswith('def P7dP')][0]
w = sp.Symbol('w')
dargs = sp.symbols('a1 a2 a3 b1 b2 b3 c1 c2 c3')
body = line.split(':=', 1)[1].strip()
PDP = sp.sympify(body.replace('^', '**'), locals={str(s): s for s in dargs} | {'w': w})
def P7dP(*a): return PDP.subs(dict(zip(dargs, a)), simultaneous=True)
la, t0, t1, t2, mu = PV = sp.symbols('la t0 t1 t2 mu')
Y = [[sp.Symbol(f'Y{i}{k}') for k in range(4)] for i in range(3)]
sx = sp.symbols('sx0:3'); ax = sp.symbols('ax0:3'); bx = sp.symbols('bx0:3'); sr, ar, br = RV = sp.symbols('sr ar br')
UNK = [Y[i][k] for i in range(3) for k in range(4)] + list(sx) + list(ax) + list(bx) + list(RV)
PATS = {'P1': 'wwww', 'P2': 'wwwW', 'P3': 'wwWW'}
T = [t0, t1, t2]
def data(pat):
    c = -sp.Rational(3, 2)*la
    yv = [sum(T[i]*Y[i][k] for i in range(3)) for k in range(4)]
    S = [c]*4 + [c + sum(T[i]*sx[i] for i in range(3)) + mu*sr]
    X = [yv[j] if PATS[pat][j] == 'w' else 0 for j in range(4)] + [sum(T[i]*ax[i] for i in range(3)) + mu*ar]
    Yd = [yv[j] if PATS[pat][j] == 'W' else 0 for j in range(4)] + [sum(T[i]*bx[i] for i in range(3)) + mu*br]
    return S, X, Yd
PERM = {1: [0, 1, 2, 3, 4], 2: [0, 2, 1, 3, 4], 3: [0, 3, 2, 1, 4]}   # sigma = tau, swap12*tau, swap13*tau
def psi(S, X, Yd):
    s5 = lambda v: sum(v)
    cen = lambda v, k: -s5(v)/3 + v[k]
    d = (S[0]-S[1], X[0]-X[1], Yd[0]-Yd[1])
    c = lambda k: (cen(S, k), cen(X, k), cen(Yd, k))
    return P7dP(*d, *c(2), *c(3)) + P7dP(*d, *c(2), *c(4)) + P7dP(*d, *c(3), *c(4))
def pairpsi(pat, k):
    S, X, Yd = data(pat); p = PERM[k]
    return sp.expand(psi([S[j] for j in p], [X[j] for j in p], [Yd[j] for j in p]))
MONS = sorted(itertools.combinations_with_replacement(range(5), 3))
def mon(a): return sp.Mul(*[PV[i] for i in a])
def coeffs(pat, k):
    P = sp.Poly(pairpsi(pat, k), *PV)
    return {a: sp.expand(P.coeff_monomial(mon(a))) for a in MONS}
import os
CH2 = os.environ.get('CH2') == '1'
def chart(m, n):
    free = [j for j in range(4) if j != m]
    sub = {}
    for i in range(3):
        for ii, k in enumerate(free): sub[Y[i][k]] = 1 if ii == i else 0
    sub[RV[n]] = 1
    if CH2:   # nested r-charts: n=1: ar=1; n=0: ar=0, sr=1; n=2: ar=sr=0, br=1
        if n != 1: sub[ar] = 0
        if n == 2: sub[sr] = 0
    return sub
def redQ(e):
    return sp.expand(sp.rem(sp.Poly(sp.expand(e), w), sp.Poly(w**2 + w + 1, w)).as_expr()) if e != 0 else sp.Integer(0)
