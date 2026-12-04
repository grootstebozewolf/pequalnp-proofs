"""Exact check: extra vectors = {matrices supported on column j*, rows 1..3 only, column sum 0} (dim 2), and
subspaces thereof (dim 1). L = U_eta + span(extras). Symbolic over QQ(lambda)."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    res = []
    for jstar in range(5):
        s = sp.symbols("s0:3"); c1, c2 = sp.symbols("c1 c2")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        # extras: e1 = row1: +1, row2: -1 ; e2 = row1: +1, row3: -1  (column j*)
        t[1, jstar] += c1 + c2; t[2, jstar] += -c1; t[3, jstar] += -c2
        Q = perm(sp.ones(4, 5) + t) - 120
        # dim / u
        params = list(s) + [c1, c2]
        B = sp.Matrix([[sp.diff(t[r, j], p) for r in range(4) for j in range(5)] for p in params])
        Bot = sp.Matrix([[sp.diff(t[r, j], p) for r in (1, 2, 3) for j in range(5)] for p in params])
        res.append((jstar, Q == 0, B.rank(), B.rank() - Bot.rank()))
    print(typ, " d=5 column ansatz (j*, level, dimL, u_0):", res)
