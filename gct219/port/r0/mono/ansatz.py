"""Ansatz search for exact d=4 extensions: 
 (A) X supported on one column j* (bottom), rho free on ja,jb.
 (B) X supported on two columns.
 (C) all three bottom rows of X equal.
For each type, symbolically derive conditions and solve exactly with sympy over QQ."""
import itertools, sympy as sp, sys
from ubasis import ubasis
mode = sys.argv[1]   # 'col1', 'col2', 'rows_equal'
typ = sys.argv[2]
basis, eta, lams, (ja, jb) = ubasis(typ)
c = sp.symbols("c"); s = sp.symbols("s0:3")
al, be = sp.symbols("al be")
X = sp.zeros(3, 5)
params = []
if mode == "col1":
    jstar = int(sys.argv[3])
    for r in range(3):
        X[r, jstar] = sp.symbols(f"q{r}")
        params.append(sp.symbols(f"q{r}"))
elif mode == "rows_equal":
    row = sp.symbols("w0:5")
    for r in range(3):
        for j in range(5): X[r, j] = row[j]
    params += list(row)
elif mode == "rank1":
    rr = sp.symbols("p0:3"); ww = sp.symbols("w0:5")
    for r in range(3):
        for j in range(5): X[r, j] = rr[r]*ww[j]
    params += list(rr) + list(ww)
rho_syms = [sp.symbols(f"rho{j}") for j in range(5)]
params_rho = [rho_syms[ja], rho_syms[jb]]
rho = [0]*5
rho[ja] = rho_syms[ja]; rho[jb] = rho_syms[jb]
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
        cc = sp.factor(sp.expand(cc))
        if cc != 0: conds.append(((d, mon), cc))
print(mode, typ, "conditions:")
for k, cc in conds:
    print("  ", k, ":", str(cc)[:300])
