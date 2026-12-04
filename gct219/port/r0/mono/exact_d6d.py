"""d=6: three extra vectors, each supported on rows 1..3 of one column (column sum 0), generic; Groebner check of whether
the extras can be independent (product of 3x3 minors != 0)."""
import itertools, sympy as sp, sys
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3")
for cols in itertools.combinations(range(5), 3):
    cs = sp.symbols("c0:3")
    P = {(m, r): sp.symbols(f"p{m}{r}") for m in range(3) for r in range(2)}
    t = sp.zeros(4, 5)
    for l in range(3):
        for j in range(5): t[0, j] += s[l]*basis[l][j]
    vecs = []
    for m, j in enumerate(cols):
        p, q = P[(m, 0)], P[(m, 1)]
        t[1, j] += cs[m]*p; t[2, j] += cs[m]*q; t[3, j] += cs[m]*(-p-q)
        vecs.append((p, q, -p-q))
    Q = sp.expand(perm(sp.ones(4, 5) + t) - 120)
    conds = []
    for mon, co in sp.Poly(Q, *(list(s)+list(cs))).terms():
        conds.append(sp.expand(co))
    # independence of the 3 vectors in the bottom: the 3x3 matrix of their entries (rows = vectors) has det != 0
    # independence: 3 x 15 matrix of bottom entries; use sum of squares of 3x3 minors (char 0: =0 iff all minors 0)
    M = sp.zeros(3, 15)
    for m, j in enumerate(cols):
        p, q, rr = vecs[m]
        M[m, j] = p; M[m, 5 + j] = q; M[m, 10 + j] = rr
    # distinct columns => the 3 extras are independent iff each is nonzero.
    # nonzero over alg. closed field: use a separate Rabinowitsch var per vector, with linear combinations? Simpler: since vectors live in
    # different columns, independence <=> each vector nonzero <=> (p,q) != 0.  Encode prod_m (z_m * p_m - 1)?? not equivalent.
    # Use: for each m a variable z_m and equation z_m*(alpha_m*p_m + beta_m*q_m) - 1 with generic alpha,beta? Chart over the two coordinates:
    D = sp.prod([P[(m, 0)] for m in range(3)])   # chart: p_m != 0 for all m (other charts p<->q by symmetry? not quite). We'll loop charts.
    zz = sp.symbols("zz")
    allv = [P[k] for k in sorted(P)] + list(lams)
    G = sp.groebner(conds + [zz*D - 1], *([zz] + allv), order="grevlex")
    unit = list(G.exprs) == [1]
    print(typ, "cols", cols, "det =", sp.factor(D), " saturated unit ideal:", unit, flush=True)
