"""Exact check: v supported on single column j*, v[0,j*] = -sum_{r>=1} v[r,j*] (column sum 0), arbitrary bottom.
L_4 = U_eta + span(v).  Symbolic over QQ(lambda)."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    out = []
    for jstar in range(5):
        z = sp.symbols("z0:3"); s = sp.symbols("s0:3"); c = sp.symbols("c")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        for r in range(3):
            t[r+1, jstar] += c*z[r]
        t[0, jstar] += c*(-sum(z))
        Q = perm(sp.ones(4, 5) + t) - 120
        out.append((jstar, sp.factor(Q)))
    print(typ, "ja,jb =", (ja, jb))
    for jstar, Q in out:
        print("    j* =", jstar, " Q =", Q)
