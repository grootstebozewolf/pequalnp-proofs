"""Calibration: for the 2-valued eta type (4,1) (W1: eta = e_2), the full column space C_{j*} (incl. row 0, column sum 0)
gives dim-6 level spaces? And the bottom-only K_{j*} gives d=5. Compare with W1 which is U + C_2."""
import itertools, sympy as sp
from ubasis import TYPES
import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
ubasis.TYPES["(4,1)"] = dict(fixed={0: 0, 1: 0, 2: 1, 3: 0, 4: 0}, free=[])
ubasis.TYPES["(3,2)"] = dict(fixed={0: 0, 1: 0, 2: 0, 3: 1, 4: 1}, free=[])
for typ in ["(4,1)", "(3,2)"]:
    basis, eta, lams, (ja, jb) = ubasis.ubasis(typ)
    s = sp.symbols("s0:3"); c = sp.symbols("c0:3")
    res = []
    for jstar in range(5):
        # full column space
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        for r in range(3): t[r+1, jstar] += c[r]
        t[0, jstar] += -sum(c)
        Q1 = perm(sp.ones(4, 5) + t) - 120
        # bottom-only
        t2 = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t2[0, j] += s[l]*basis[l][j]
        k1, k2 = sp.symbols("k1 k2")
        t2[1, jstar] += k1 + k2; t2[2, jstar] += -k1; t2[3, jstar] += -k2
        Q2 = perm(sp.ones(4, 5) + t2) - 120
        res.append((jstar, Q1 == 0, Q2 == 0))
    print(typ, "eta", eta, " (j*, full-column d6 level, bottom-only d5 level):", res)
