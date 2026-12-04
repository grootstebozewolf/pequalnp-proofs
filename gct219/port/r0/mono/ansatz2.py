"""d=6 ansatz: bottom parts of the 3 extras have all three rows equal (each bottom = 1_rows ⊗ w_m, w_m in C^5), row-0 parts free on (ja,jb).
Exact Groebner with independence of the three w_m (charts)."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); cs = sp.symbols("c0:3")
Wm = {(m, j): sp.symbols(f"w{m}{j}") for m in range(3) for j in range(5)}
rho = {(m, 0): sp.symbols(f"a{m}") for m in range(3)}
rho.update({(m, 1): sp.symbols(f"b{m}") for m in range(3)})
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
for m in range(3):
    for r in (1, 2, 3):
        for j in range(5): t[r, j] += cs[m]*Wm[(m, j)]
    t[0, ja] += cs[m]*rho[(m, 0)]; t[0, jb] += cs[m]*rho[(m, 1)]
Q = sp.expand(perm(sp.ones(4, 5) + t) - 120)
conds = [sp.expand(co) for mon, co in sp.Poly(Q, *(list(s)+list(cs))).terms()]
conds = [cn for cn in conds if cn != 0]
Wmat = sp.Matrix(3, 5, lambda m, j: Wm[(m, j)])
minors = [sp.expand(Wmat[:, list(cmb)].det()) for cmb in itertools.combinations(range(5), 3)]
allv = [Wm[k] for k in sorted(Wm)] + [rho[k] for k in sorted(rho)] + list(lams)
res = []
for i, mi in enumerate(minors):
    z = sp.symbols("z")
    G = sp.groebner(conds + [z*mi - 1], [z] + allv, order="grevlex")
    res.append(list(G.exprs) == [1])
print(typ, "#conds", len(conds), "equal-rows ansatz unit per minor chart:", res)
