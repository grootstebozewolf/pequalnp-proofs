"""Exact fit: impose that columns 1 and 2 of v (bottom rows) are equal (observed numerically for (3,1,1)),
set up the reduced polynomial system over QQ with python-flint, then use msolve / sympy to find exact points."""
import itertools, sys, flint, sympy as sp
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
al, be, a = sp.symbols("al be a")
# free bottom entries: columns 0,1,3,4 in rows 1,2 ; column 2 := column 1
cols_free = [0, 1, 3, 4]
Y = {(r, j): sp.symbols(f"y{r}{j}") for r in (1, 2) for j in cols_free}
sig = [al + be*eta[j] for j in range(5)]
X = sp.zeros(3, 5)
for j in range(5):
    jj = 1 if j == 2 else j
    X[0, j] = Y[(1, jj)]; X[1, j] = Y[(2, jj)]
    X[2, j] = sig[j] - X[0, j] - X[1, j]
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
conds = []
for d in range(1, 5):
    co = sp.expand(sp.Poly(Q, c).coeff_monomial(c**d))
    for mon, cc in sp.Poly(co, *s).terms():
        cc = sp.expand(cc)
        if cc != 0: conds.append(cc)
unk = lams + [al, be, a] + [Y[k] for k in sorted(Y)]
print(typ, "nonzero conditions:", len(conds), "unknowns:", len(unk), unk)
# clear denominators
polys = []
for cc in conds:
    p = sp.Poly(cc, *unk)
    den = sp.ilcm(*[sp.denom(cf) for cf in p.coeffs()]) if p.coeffs() else 1
    polys.append(sp.expand(cc*den))
with open(f"fit_{typ}.ms", "w") as f:
    f.write(",".join(str(x) for x in unk) + "\n0\n" + ",\n".join(str(p).replace("**", "^") for p in polys) + "\n")
