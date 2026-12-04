"""Exact decision for 5->6 extension of column-type L5: saturate the restricted higher-condition ideal by each
bottom-outside-K functional and by eta-genericity; unit ideal => no genuine extension.  sympy over QQ."""
import itertools, sympy as sp, sys
from ubasis import ubasis
from build import eta_diffs
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]
basis, eta, lams, (ja, jb) = ubasis(typ)
etad = sp.expand(sp.prod(eta_diffs(typ)))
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
        cc = sp.expand(co.subs(subs))
        if cc != 0: conds.append(cc)
    bot = [sp.expand(b) for b in
           [wgen[r*5 + j] for r in (1, 2, 3) for j in range(5) if j != jstar] + [sum(wgen[r*5 + jstar] for r in (1, 2, 3))]]
    bot = [b for b in bot if b != 0]
    # cover: bottom outside K <=> some functional in 'bot' nonzero.  Instead of per-functional charts, use one Rabinowitsch with
    # auxiliary coefficients: z * sum_i h_i * bot_i - 1 (h_i new vars) -- exact: this is 1 iff the bot_i generate the unit ideal
    # together... no. Correct approach: z*(sum) is wrong. Use separate charts, but group identical functionals.
    uniq = []
    for b in bot:
        if not any(sp.expand(b - u) == 0 or sp.expand(b + u) == 0 for u in uniq): uniq.append(b)
    hs = sp.symbols(f"h0:{len(uniq)}")
    y = sp.symbols("y")
    lin_comb = sum(hs[i]*uniq[i] for i in range(len(uniq)))
    G = sp.groebner(conds + [y*lin_comb*etad - 1], [y] + list(hs) + list(g) + list(lams), order="grevlex")
    unit = list(G.exprs) == [1]
    print(f"{typ} j*={jstar}: #conds {len(conds)}, #distinct bottom functionals {len(uniq)}, unit ideal (no genuine extension): {unit}", flush=True)
