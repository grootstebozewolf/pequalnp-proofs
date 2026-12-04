"""Exact d=4: L4 = U_eta + span(v), v supported on column j*, rows 1..3 only, with sum_{r=1}^3 v[r,j*] = 0.
Check level, dim, u_0 symbolically over QQ(lambda, z)."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    res = []
    for jstar in range(5):
        s = sp.symbols("s0:3"); c = sp.symbols("c"); z0, z1 = sp.symbols("z0 z1")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        t[1, jstar] += c*z0; t[2, jstar] += c*z1; t[3, jstar] += c*(-z0 - z1)
        Q = perm(sp.ones(4, 5) + t) - 120
        params = list(s) + [c]
        B = sp.Matrix([[sp.diff(t[r, j], p) for r in range(4) for j in range(5)] for p in params])
        Bot = sp.Matrix([[sp.diff(t[r, j], p) for r in (1, 2, 3) for j in range(5)] for p in params])
        res.append((jstar, Q == 0))
    print(typ, " d=4 single-column bottom (column sum 0) level:", res)
