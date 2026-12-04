"""5->6 extension: w = a*N1 + b*N2 + r*R (R = row-0 sum-zero vector not in U_eta) [+ L5, irrelevant].
Bottom of w must be outside K (u stays 3): (a,b) != 0. Solve all conditions exactly (sympy Groebner)."""
import itertools, sympy as sp, sys
from ubasis import ubasis, TYPES
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
def run(typ, jstar):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    s = sp.symbols("s0:3"); k1, k2, e = sp.symbols("k1 k2 e")
    W = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"w{r}{j}")); wv = list(W)
    t = sp.zeros(4, 5)
    for l in range(3):
        for j in range(5): t[0, j] += s[l]*basis[l][j]
    t[1, jstar] += k1 + k2; t[2, jstar] += -k1; t[3, jstar] += -k2
    T0 = t.copy()
    t = T0 + e*W
    Q = perm(sp.ones(4, 5) + t) - 120
    params = list(s) + [k1, k2, e]
    lin = []
    allc = []
    for mon, co in sp.Poly(Q, *params).terms():
        if mon[-1] >= 1:
            co = sp.expand(co); allc.append(co)
            if sp.Poly(co, *wv).total_degree() == 1: lin.append(co)
    M = sp.Matrix([[sp.Poly(co, *wv).coeff_monomial(v) for v in wv] for co in lin])
    ns = M.nullspace()
    # clear denominators in lambda
    ns2 = []
    for v in ns:
        dens = [sp.denom(sp.together(x)) for x in v]
        L = sp.Integer(1)
        for d in dens: L = sp.lcm(L, d)
        ns2.append(sp.Matrix([sp.expand(x*L) for x in v]))
    ns = ns2
    # keep nullspace vectors with nonzero bottom outside K
    a_ = sp.symbols(f"g0:{len(ns)}")
    wgen = sum((a_[i]*ns[i] for i in range(len(ns))), sp.zeros(20, 1))
    subs = {wv[i]: wgen[i] for i in range(20)}
    conds = [sp.together(sp.expand(co.subs(subs))) for co in allc]
    conds = [sp.numer(sp.factor(cn)) for cn in conds]
    conds = [cn for cn in conds if cn != 0]
    # bottom of w modulo K: K = span(e1-e2, e1-e3 at column jstar). Bottom of wgen mod K -> coordinates excluding column jstar
    # plus column-jstar sum.
    bot = [wgen[r*5 + j] for r in (1, 2, 3) for j in range(5) if j != jstar] + [sum(wgen[r*5 + jstar] for r in (1, 2, 3))]
    bot = [sp.expand(b) for b in bot if sp.expand(b) != 0]
    # eta genericity
    from build import eta_diffs
    etad = sp.prod(eta_diffs(typ))
    res = []
    zz, yy = sp.symbols("zz yy")
    for bpoly in bot:
        G = sp.groebner(conds + [zz*bpoly - 1, yy*etad - 1], *([zz, yy] + list(a_) + list(lams)), order="grevlex")
        res.append(list(G.exprs) == [1])
    return len(ns), len(conds), res
if __name__ == "__main__":
    for typ in (sys.argv[1:] or TYPES):
        for jstar in range(5):
            n, nc, res = run(typ, jstar)
            print(typ, "j*", jstar, "lin-nullspace dim", n, "#conds", nc, "unit ideal per bottom-chart:", res, flush=True)
