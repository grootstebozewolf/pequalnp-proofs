"""Split d=4 conditions into (I) s-linear parts (depend only on bottom X) and (II) s-constant parts (depend on X and rho)."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
al, be, a = sp.symbols("al be a")
Y = {(r, j): sp.symbols(f"y{r}{j}") for r in (1, 2) for j in range(5)}
sig = [al + be*eta[j] for j in range(5)]
X = sp.zeros(3, 5)
for j in range(5):
    X[0, j] = Y[(1, j)]; X[1, j] = Y[(2, j)]
    X[2, j] = sig[j] - Y[(1, j)] - Y[(2, j)]
rho = [0]*5
rho[ja] = a; rho[jb] = -sum(sig) - a
c = sp.symbols("c"); s = sp.symbols("s0:3")
u = [sum(s[l]*basis[l][j] for l in range(3)) for j in range(5)]
def per(M):
    m = M.shape[1]
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(m), 3)))
B = sp.ones(3, 5) + c*X
Pd = {d: [] for d in range(4)}
for j in range(5):
    pj = sp.Poly(per(B[:, [k for k in range(5) if k != j]]), c)
    for d in range(4): Pd[d].append(pj.coeff_monomial(c**d))
A0 = [1 + u[j] + c*rho[j] for j in range(5)]
Q = sp.expand(sum(A0[j]*sum(c**d*Pd[d][j] for d in range(4)) for j in range(5)) - 120)
allv = lams + [al, be, a] + [Y[k] for k in sorted(Y)]
for d in range(1, 5):
    co = sp.expand(sp.Poly(Q, c).coeff_monomial(c**d))
    for mon, cc in sp.Poly(co, *s).terms():
        cc = sp.expand(cc)
        if cc == 0: continue
        P = sp.Poly(cc, *allv)
        kind = "s-linear" if sum(mon) == 1 else "s-const "
        has_rho = cc.has(a)
        print(f"c^{d} {kind} s^{mon}: terms {len(P.terms()):4d} deg {P.total_degree()}  contains a: {has_rho}  deg_a {sp.degree(cc, a)}  deg_(al,be) {(sp.degree(cc, al), sp.degree(cc, be))}")
