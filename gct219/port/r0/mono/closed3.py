"""Conditions for L_4 = U_eta + span(v) to be level, written with  Phi_d := sum_j A0_j * P_j^{(d)}  (row-0 Laplace).
perm = sum_j A0j * P_j, A0j = 1 + u_j + c*rho_j.  Collect by powers of c."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
c = sp.symbols("c"); s = sp.symbols("s0:3")
X = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"x{r+1}{j}"))
rho = [sp.symbols(f"rho{j}") for j in range(5)]
u = [sum(s[l]*basis[l][j] for l in range(3)) for j in range(5)]
def per(M):
    m = M.shape[1]
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(m), 3)))
B = sp.ones(3, 5) + c*X
Pd = {d: [] for d in range(4)}
for j in range(5):
    cols = [k for k in range(5) if k != j]
    pj = sp.Poly(per(B[:, cols]), c)
    for d in range(4): Pd[d].append(pj.coeff_monomial(c**d))
A0 = [1 + u[j] + c*rho[j] for j in range(5)]
perm = sp.expand(sum(A0[j]*sum(c**d*Pd[d][j] for d in range(4)) for j in range(5)))
Q = sp.expand(perm - 120)
PQ = sp.Poly(Q, c)
for d in range(1, 5):
    co = sp.expand(PQ.coeff_monomial(c**d))
    # split into s-independent and s-linear
    co_poly = sp.Poly(co, *s)
    parts = {}
    for mon, cc in co_poly.terms():
        parts[mon] = sp.expand(cc)
    print(f"--- c^{d}")
    for mon, cc in sorted(parts.items()):
        print("   s^", mon, ":", str(sp.factor(cc))[:700])
