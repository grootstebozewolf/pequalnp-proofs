"""Dimension of the space E of single matrices v satisfying the linear conditions (sigma(bottom) in span(1,eta), total sum 0),
and dimension of its bottom projection; modulo U_eta."""
import itertools, sympy as sp, sys
from ubasis import ubasis, TYPES
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
V = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"v{r}{j}")); vv = list(V)
conds = []
sig = [sum(V[r, j] for r in (1, 2, 3)) for j in range(5)]
M = sp.Matrix([[1]*5, list(eta), sig])
for cmb in itertools.combinations(range(5), 3):
    conds.append(sp.expand(M[:, list(cmb)].det()))
conds.append(sp.expand(sum(vv)))
A = sp.Matrix([[sp.Poly(cn, *vv).coeff_monomial(v) for v in vv] for cn in conds])
ns = A.nullspace()
print(typ, "linear rank", A.rank(), " dim E =", len(ns))
def flat(Mb): return sp.Matrix([Mb[r, j] for r in range(4) for j in range(5)])
Ub = []
for b in basis:
    Mb = sp.zeros(4, 5)
    for j in range(5): Mb[0, j] = b[j]
    Ub.append(flat(Mb))
Um = sp.Matrix.hstack(*Ub)
Em = sp.Matrix.hstack(*ns)
print("  dim(E + U) =", Um.row_join(Em).rank(), " dim E/U =", Um.row_join(Em).rank() - Um.rank())
bot_idx = [r*5 + j for r in (1, 2, 3) for j in range(5)]
print("  bottom-projection rank of E:", Em[bot_idx, :].rank())
