"""Eliminate (al, be) linearly from the s-linear conditions, then a from the s-constant conditions.
Outputs the reduced system in (lambda, y's)."""
import itertools, sys, sympy as sp, pickle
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
slin, sconst = [], []
for d in range(1, 5):
    co = sp.expand(sp.Poly(Q, c).coeff_monomial(c**d))
    for mon, cc in sp.Poly(co, *s).terms():
        cc = sp.expand(cc)
        if cc == 0: continue
        (slin if sum(mon) == 1 else sconst).append(((d, mon), cc))
print("s-linear:", len(slin), " s-const:", len(sconst))
yv = [Y[k] for k in sorted(Y)]
# express s-linear as linear forms in (al, be): coefficients
rows = []
for key, cc in slin:
    P = sp.Poly(cc, al, be)
    assert P.total_degree() <= 1
    rows.append([P.coeff_monomial(al), P.coeff_monomial(be), -P.coeff_monomial(1)])
M = sp.Matrix(rows)
# solve M[:, :2] [al, be]^T = M[:,2]
# find 2x2 minors
import itertools as it
piv = None
for comb in it.combinations(range(len(rows)), 2):
    sub = M[list(comb), :2]
    dt = sp.factor(sub.det())
    if dt != 0:
        piv = comb; print("pivot rows", comb, " minor:", str(dt)[:200]); break
pickle.dump(dict(typ=typ, slin=slin, sconst=sconst, piv=piv), open(f"elim_{typ}.pkl", "wb"))
