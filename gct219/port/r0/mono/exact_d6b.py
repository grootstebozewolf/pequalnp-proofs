"""Exact check for d=6: extras = full bottom column-sum-0 space on column j1 (dim 2) + one bottom column-sum-0 vector on column j2 (dim 1).
Also: three distinct columns, one vector each."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
print("== two columns: 2 + 1")
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    res = []
    for j1 in range(5):
        for j2 in range(5):
            if j1 == j2: continue
            s = sp.symbols("s0:3"); c1, c2, c3 = sp.symbols("c1 c2 c3")
            t = sp.zeros(4, 5)
            for l in range(3):
                for j in range(5): t[0, j] += s[l]*basis[l][j]
            t[1, j1] += c1 + c2; t[2, j1] += -c1; t[3, j1] += -c2
            t[1, j2] += c3; t[2, j2] += -c3
            Q = perm(sp.ones(4, 5) + t) - 120
            params = list(s) + [c1, c2, c3]
            B = sp.Matrix([[sp.diff(t[r, j], p) for r in range(4) for j in range(5)] for p in params])
            Bot = sp.Matrix([[sp.diff(t[r, j], p) for r in (1, 2, 3) for j in range(5)] for p in params])
            res.append((j1, j2, Q == 0, B.rank(), B.rank() - Bot.rank()))
    good = [r for r in res if r[2]]
    print(typ, " level pairs:", [(r[0], r[1], r[3], r[4]) for r in good], " of", len(res))
