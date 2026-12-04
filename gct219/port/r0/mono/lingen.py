"""Linear (degree-1 in the c's) conditions for general L_d = U_eta + span(v_1..v_k).
perm(J + sum s_l u_l + sum c_m v_m).  Extract coefficients of monomials of total degree 1 in c (and s-degree 0 or 1)."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]; k = int(sys.argv[2])
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); cs = sp.symbols(f"c0:{k}")
Vs = [sp.Matrix(4, 5, lambda r, j: sp.symbols(f"v{m}_{r}{j}")) for m in range(k)]
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
for m in range(k): t += cs[m]*Vs[m]
Q = perm(sp.ones(4, 5) + t) - 120
params = list(s) + list(cs)
lin = []
for mon, co in sp.Poly(Q, *params).terms():
    cdeg = sum(mon[3:])
    if cdeg == 1:
        lin.append((mon, sp.factor(co)))
print(typ, "k", k, "linear conditions:", len(lin))
for mon, co in lin:
    print("  ", mon, ":", str(co)[:300])
