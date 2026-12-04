"""d=6 column-type constructions with generic coefficients within the chosen columns (bottom rows only, each column sum 0)."""
import itertools, sympy as sp
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
for typ in TYPES:
    basis, eta, lams, (ja, jb) = ubasis(typ)
    s = sp.symbols("s0:3")
    # three columns j1,j2,j3 each contribute one extra vector: bottom (p, q, -p-q) generic symbolic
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
        # conditions on the p's : coefficients in s, c
        conds = set()
        for mon, co in sp.Poly(Q, *(list(s)+list(cs))).terms():
            conds.add(sp.factor(co))
        pv = [P[k] for k in sorted(P)] + list(lams)
        sols = sp.solve(list(conds), [P[k] for k in sorted(P)], dict=True)
        # check nondegeneracy: extras independent on bottom
        good = []
        for so in sols:
            M = sp.zeros(3, 15)
            for m, j in enumerate(cols):
                p = P[(m, 0)].subs(so); q = P[(m, 1)].subs(so)
                M[m, 0*5+j] = p; M[m, 1*5+j] = q; M[m, 2*5+j] = -p-q
            good.append(M.rank())
        print(typ, "cols", cols, "#conds", len(conds), "solutions ranks:", good[:6], "nsol", len(sols))
