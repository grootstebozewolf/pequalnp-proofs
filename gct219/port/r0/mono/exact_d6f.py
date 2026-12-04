"""Exact: full column space C_{j*} = {supported on column j*, column sum 0} (dim 3), L = U_eta + C_{j*}. Print obstruction Q."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    out = []
    for jstar in range(5):
        s = sp.symbols("s0:3"); c = sp.symbols("c0:3")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        for r in range(3): t[r+1, jstar] += c[r]
        t[0, jstar] += -sum(c)
        Q = sp.factor(perm(sp.ones(4, 5) + t) - 120)
        out.append((jstar, Q))
    print(typ, "eta", eta)
    for jstar, Q in out: print("    j*", jstar, "Q =", Q)
