"""Exact check: L = U_eta + C_{j*}, C_{j*} = {matrices supported on column j*, column sum 0} (dim 3).
dim L = 6 ?  level ?  u_0(L) = ?   Symbolic over QQ(lambda)."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    line = []
    for jstar in range(5):
        s = sp.symbols("s0:3"); c = sp.symbols("c0:3")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        # column j*: entries rows 1,2,3 = c0,c1,c2 ; row 0 = -sum
        for r in range(3):
            t[r+1, jstar] += c[r]
        t[0, jstar] += -sum(c)
        Q = perm(sp.ones(4, 5) + t) - 120
        # dimension and u
        params = list(s) + list(c)
        B = sp.Matrix([[sp.diff(t[r, j], p) for r in range(4) for j in range(5)] for p in params])
        dimL = B.rank()
        Bot = sp.Matrix([[sp.diff(t[r, j], p) for r in (1, 2, 3) for j in range(5)] for p in params])
        u0 = dimL - Bot.rank()
        line.append((jstar, Q == 0, dimL, u0))
    print(typ, "  (j*, level, dim L, u_0):", line)
