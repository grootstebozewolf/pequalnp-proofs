"""5->6 extension of L5 = U_eta + K_{j*}: restrict w to the linear-condition solution space, list the higher conditions
(factored), and decide exactly whether a genuine extension (bottom of w outside K) exists."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
for jstar in [int(x) for x in sys.argv[2].split(",")]:
    s = sp.symbols("s0:3"); k1, k2, e = sp.symbols("k1 k2 e")
    W = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"w{r}{j}")); wv = list(W)
    t = sp.zeros(4, 5)
    for l in range(3):
        for j in range(5): t[0, j] += s[l]*basis[l][j]
    t[1, jstar] += k1 + k2; t[2, jstar] += -k1; t[3, jstar] += -k2
    t = t + e*W
    Q = perm(sp.ones(4, 5) + t) - 120
    params = list(s) + [k1, k2, e]
    lin, allc = [], []
    for mon, co in sp.Poly(Q, *params).terms():
        if mon[-1] >= 1:
            co = sp.expand(co); allc.append(co)
            if sp.Poly(co, *wv).total_degree() == 1: lin.append(co)
    M = sp.Matrix([[sp.Poly(co, *wv).coeff_monomial(v) for v in wv] for co in lin])
    ns = []
    for v in M.nullspace():
        L = sp.Integer(1)
        for x in v: L = sp.lcm(L, sp.denom(sp.together(x)))
        ns.append(sp.Matrix([sp.expand(x*L) for x in v]))
    g = sp.symbols(f"g0:{len(ns)}")
    wgen = sum((g[i]*ns[i] for i in range(len(ns))), sp.zeros(20, 1))
    subs = {wv[i]: wgen[i] for i in range(20)}
    conds = []
    for co in allc:
        cc = sp.factor(sp.expand(co.subs(subs)))
        if cc != 0 and cc not in conds: conds.append(cc)
    bot = [sp.factor(sp.expand(b)) for b in
           [wgen[r*5 + j] for r in (1, 2, 3) for j in range(5) if j != jstar] + [sum(wgen[r*5 + jstar] for r in (1, 2, 3))]]
    bot = sorted(set(b for b in bot if b != 0), key=str)
    print(f"=== {typ} j*={jstar}: nullspace dim {len(ns)}; higher conds {len(conds)}; distinct bottom-outside-K functionals {len(bot)}", flush=True)
    for cc in conds: print("    cond:", str(cc)[:600])
    for b in bot: print("    bot :", str(b)[:300])
