"""Closed forms for the d=4 extension conditions via Laplace expansion along row 0:
perm(A) = sum_j A[0,j] * P_j(B),  B = rows 1..3,  P_j = permanent of B with column j deleted.
B = J + c X."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
c = sp.symbols("c")
X = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"x{r+1}{j}"))
def per3(M):  # 3x4 permanent
    tot = 0
    for e in itertools.permutations(range(4), 3):
        tot += sp.prod([M[r, e[r]] for r in range(3)])
    return sp.expand(tot)
B = sp.ones(3, 5) + c*X
Pj = []
for j in range(5):
    cols = [k for k in range(5) if k != j]
    Pj.append(per3(B[:, cols]))
for j in range(5):
    pj = sp.Poly(Pj[j], c)
    print(f"P_{j}: ", [sp.factor(pj.coeff_monomial(c**d)) for d in range(4)])
