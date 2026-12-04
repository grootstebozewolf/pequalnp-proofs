"""Exact check: can L = U_eta + span(v1, v2, v3) be level with d=6 when the bottom parts are column-supported?
Already: three distinct columns -> unit. Here: extras whose bottoms are supported on <= 2 columns (each extra column-sum 0 in rows1..3),
allowing row-0 parts. General: bottoms in span of K_{j1}, K_{j2} (two columns) -- dim 4 space of bottom matrices. 3-dim subspaces => charts.
Simpler sufficient test: the 3 extras' bottoms lie in the 4-dimensional space  K_{j1} + K_{j2}."""
import itertools, sympy as sp, sys
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3")
for (j1, j2) in itertools.combinations(range(5), 2):
    # K basis: for column j: (rows) (1,-1,0), (1,0,-1)
    Kb = []
    for j in (j1, j2):
        for (r1, r2) in ((1, 2), (1, 3)):
            M = sp.zeros(4, 5); M[r1, j] = 1; M[r2, j] = -1; Kb.append(M)
    cs = sp.symbols("c0:3")
    gam = {(m, i): sp.symbols(f"g{m}{i}") for m in range(3) for i in range(4)}
    rho = {(m, 0): sp.symbols(f"a{m}") for m in range(3)}
    rho.update({(m, 1): sp.symbols(f"b{m}") for m in range(3)})
    t = sp.zeros(4, 5)
    for l in range(3):
        for j in range(5): t[0, j] += s[l]*basis[l][j]
    extras = []
    for m in range(3):
        vm = sp.zeros(4, 5)
        for i in range(4): vm += gam[(m, i)] * Kb[i]
        vm[0, ja] += rho[(m, 0)]; vm[0, jb] += rho[(m, 1)]
        extras.append(vm)
        t += cs[m]*vm
    Q = sp.expand(perm(sp.ones(4, 5) + t) - 120)
    conds = [sp.expand(co) for mon, co in sp.Poly(Q, *(list(s)+list(cs))).terms()]
    conds = [cn for cn in conds if cn != 0]
    # independence of extras modulo U (bottom rank 3): 3x4 coefficient matrix gam has rank 3 ; charts: 3x3 minors = 1 via separate z
    Gm = sp.Matrix(3, 4, lambda m, i: gam[(m, i)])
    minors = [Gm[:, list(cmb)].det() for cmb in itertools.combinations(range(4), 3)]
    zs = sp.symbols("z0:4")
    allv = [gam[k] for k in sorted(gam)] + [rho[k] for k in sorted(rho)] + list(lams)
    res = []
    for i, mi in enumerate(minors):
        G = sp.groebner(conds + [zs[i]*mi - 1], [zs[i]] + allv, order="grevlex")
        res.append(list(G.exprs) == [1])
    print(typ, "cols", (j1, j2), "unit per minor-chart:", res, flush=True)
