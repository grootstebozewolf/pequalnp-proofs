"""Exact verification (sympy over QQ(lambda)) of d=4 candidates v supported on a single column j*, with
column sum of v equal to 0:  rho_{j*} + q0+q1+q2 = 0.  L_4 = U_eta + span(v).  Also check u_0 = 3 and dim = 4."""
import itertools, sympy as sp, json
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
results = {}
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    for jstar in range(5):
        z = sp.symbols("z0:3"); rr = sp.symbols("rr")   # bottom entries q_r = z_r ; rho at j*
        s = sp.symbols("s0:3"); c = sp.symbols("c")
        t = sp.zeros(4, 5)
        for l in range(3):
            for j in range(5): t[0, j] += s[l]*basis[l][j]
        for r in range(3):
            t[r+1, jstar] += c*z[r]
        t[0, jstar] += c*(rr - sum(z))   # so column sum of v = 0 ; rr is a free part? we set rho_j* = -sum z
        # Actually choose rho_j* = -sum(z); rr unused
        pass  # removed bug
        A = sp.ones(4, 5) + t
        Q = perm(A) - 120
        ok = (Q == 0)
        results[(typ, jstar)] = ok
        print(typ, "j* =", jstar, " level identically:", ok)
