"""d=6: three extra vectors, one per distinct column, supported on rows 1..3 (column sum 0). Charts for each extra nonzero:
choose for each m which of p_m, q_m is nonzero. Distinct columns => independence iff each nonzero.
Groebner over QQ (sympy) with Rabinowitsch."""
import itertools, sympy as sp, sys
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3")
summary = {}
for cols in itertools.combinations(range(5), 3):
    cs = sp.symbols("c0:3")
    P = {(m, r): sp.symbols(f"p{m}{r}") for m in range(3) for r in range(2)}
    t = sp.zeros(4, 5)
    for l in range(3):
        for j in range(5): t[0, j] += s[l]*basis[l][j]
    for m, j in enumerate(cols):
        p, q = P[(m, 0)], P[(m, 1)]
        t[1, j] += cs[m]*p; t[2, j] += cs[m]*q; t[3, j] += cs[m]*(-p-q)
    Q = sp.expand(perm(sp.ones(4, 5) + t) - 120)
    conds = [sp.expand(co) for mon, co in sp.Poly(Q, *(list(s)+list(cs))).terms()]
    zs = sp.symbols("z0:3")
    chart_res = []
    for choice in itertools.product((0, 1), repeat=3):
        rab = [zs[m]*P[(m, choice[m])] - 1 for m in range(3)]
        allv = list(zs) + [P[k] for k in sorted(P)] + list(lams)
        G = sp.groebner(conds + rab, *allv, order="grevlex")
        chart_res.append(list(G.exprs) == [1])
    summary[cols] = chart_res
    print(typ, "cols", cols, " unit ideal per chart (p/q choice):", chart_res, flush=True)
