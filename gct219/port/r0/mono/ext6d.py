"""Describe the linear-condition solution space for w (5->6), modulo L5: which matrices."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]; jstar = int(sys.argv[2])
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); k1, k2, e = sp.symbols("k1 k2 e")
W = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"w{r}{j}")); wv = list(W)
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
t[1, jstar] += k1 + k2; t[2, jstar] += -k1; t[3, jstar] += -k2
t += e*W
Q = perm(sp.ones(4, 5) + t) - 120
params = list(s) + [k1, k2, e]
lin = []
for mon, co in sp.Poly(Q, *params).terms():
    if mon[-1] >= 1 and sp.Poly(sp.expand(co), *wv).total_degree() == 1:
        lin.append(sp.expand(co))
M = sp.Matrix([[sp.Poly(co, *wv).coeff_monomial(v) for v in wv] for co in lin])
ns = M.nullspace()
def show(v):
    return sp.Matrix(4, 5, lambda r, j: sp.factor(v[r*5 + j]))
print(typ, "j*", jstar, "nullspace basis:")
for v in ns:
    print(show(v))
