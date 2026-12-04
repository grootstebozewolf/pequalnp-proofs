"""Full d=4 reduced system (after linear sigma-solve) per type: unknowns lambda, al, be, a, y1j, y2j. Write sympy polys to pickle."""
import itertools, sympy as sp, sys, pickle
from ubasis import ubasis
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
al, be, a = sp.symbols("al be a")
Y = [sp.symbols(f"y{r}{j}") for r in (1, 2) for j in range(5)]
sig = [al + be*eta[j] for j in range(5)]
X = sp.zeros(3, 5)
for j in range(5):
    X[0, j] = Y[j]; X[1, j] = Y[5+j]; X[2, j] = sig[j] - Y[j] - Y[5+j]
rho = [0]*5; rho[ja] = a; rho[jb] = -sum(sig) - a
c = sp.symbols("c"); s = sp.symbols("s0:3")
u = [sum(s[l]*basis[l][j] for l in range(3)) for j in range(5)]
def per(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(M.shape[1]), 3)))
B = sp.ones(3, 5) + c*X
Pd = {d: [] for d in range(4)}
for j in range(5):
    pj = sp.Poly(per(B[:, [k for k in range(5) if k != j]]), c)
    for d in range(4): Pd[d].append(pj.coeff_monomial(c**d))
A0 = [1 + u[j] + c*rho[j] for j in range(5)]
Q = sp.expand(sum(A0[j]*sum(c**d*Pd[d][j] for d in range(4)) for j in range(5)) - 120)
polys = []
for d in range(1, 5):
    co = sp.expand(sp.Poly(Q, c).coeff_monomial(c**d))
    for mon, cc in sp.Poly(co, *s).terms():
        cc = sp.expand(cc)
        if cc != 0: polys.append(cc)
unk = list(lams) + [al, be, a] + Y
pickle.dump(dict(unk=unk, polys=polys, eta=eta, basis=basis, ja=ja, jb=jb), open(f"full_{typ}.pkl", "wb"))
print(typ, len(polys), "polys", len(unk), "unknowns")
