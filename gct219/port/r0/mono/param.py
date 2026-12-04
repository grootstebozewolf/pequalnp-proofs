"""Parametrize the bottom part X of the extra vector v (d=4) by solving the linear conditions
   sigma_j := column-sum_j(X) = alpha + beta*eta_j ,   a + b + sum_j sigma_j = 0   (modulo U_eta on row 0: rho supported on ja,jb).
Free parameters: alpha, beta, and for each column j two of the three entries X[r,j]."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
al, be = sp.symbols("al be")
sig = [al + be*eta[j] for j in range(5)]
# X[1,j], X[2,j] free; X[3,j] = sig_j - X[1,j] - X[2,j]
Y = {(r, j): sp.symbols(f"y{r}{j}") for r in (1, 2) for j in range(5)}
X = sp.zeros(3, 5)
for j in range(5):
    X[0, j] = Y[(1, j)]; X[1, j] = Y[(2, j)]
    X[2, j] = sig[j] - Y[(1, j)] - Y[(2, j)]
sumsig = sp.expand(sum(sig))
# rho supported on ja, jb: rho_ja = a, rho_jb = b, with a + b = -sumsig ; set b = -sumsig - a
a = sp.symbols("a")
rho = [0]*5
rho[ja] = a
rho[jb] = -sumsig - a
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
PQ = sp.Poly(Q, c)
conds = []
for d in range(1, 5):
    co = sp.expand(PQ.coeff_monomial(c**d))
    for mon, cc in sp.Poly(co, *s).terms():
        conds.append(((d, mon), sp.expand(cc)))
print(typ, "conditions after linear solve:", len(conds))
for key, cc in conds:
    print("  ", key, "value:", str(cc)[:80] if cc == 0 else "nonzero")
