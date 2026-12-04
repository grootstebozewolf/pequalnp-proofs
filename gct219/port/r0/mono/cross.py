"""Cross terms between two extras v, w in the level conditions: coefficient of c_v * c_w (and s_l c_v c_w).
Use Laplace along row 0: perm = sum_j A0_j P_j(B), B = J + c v_bot + d w_bot."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
c, d = sp.symbols("c d"); s = sp.symbols("s0:3")
Xv = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"v{r+1}{j}"))
Xw = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"w{r+1}{j}"))
rhov = [sp.symbols(f"rv{j}") for j in range(5)]
rhow = [sp.symbols(f"rw{j}") for j in range(5)]
u = [sum(s[l]*basis[l][j] for l in range(3)) for j in range(5)]
def per(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(M.shape[1]), 3)))
B = sp.ones(3, 5) + c*Xv + d*Xw
P = []
for j in range(5):
    P.append(per(B[:, [k for k in range(5) if k != j]]))
A0 = [1 + u[j] + c*rhov[j] + d*rhow[j] for j in range(5)]
Q = sp.expand(sum(A0[j]*P[j] for j in range(5)) - 120)
PQ = sp.Poly(Q, c, d)
print(typ)
co = sp.expand(PQ.coeff_monomial(c*d))
for mon, cc in sp.Poly(co, *s).terms():
    print(f"  c*d , s^{mon}: ", str(sp.factor(cc))[:1500])
