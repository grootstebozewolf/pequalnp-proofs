"""Rebuild with parameter-monomial key tracking to compare generators with direct perm.  Simpler: evaluate perm at
several random parameter values and fit coefficients?  Instead we re-derive: use the stored 'keys' by modifying build to dump keys."""
import itertools, numpy as np, flint
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm_num(A): return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)
# Redo build's generator extraction here, with keys recorded, for d=4
import build, sys
def gens_with_keys(typ, d):
    k = d - 3
    basis, eta_s, lams, (ja, jb) = ubasis(typ)
    lam_names = [str(s) for s in lams]
    vnames = []
    for m in range(k):
        vnames += [f"a{m}", f"b{m}"] + [f"x{m}_{r}_{j}" for r in (1, 2, 3) for j in range(5)]
    names = lam_names + vnames
    par = [f"s{l}" for l in range(3)] + [f"c{m}" for m in range(k)]
    ctx = flint.fmpq_mpoly_ctx.get(names + par, "degrevlex")
    G = dict(zip(names + par, ctx.gens()))
    zero = ctx.constant(0); one = ctx.constant(1)
    import sympy as sp
    def conv(e):
        e = sp.expand(e); res = zero
        for monom, coef in (sp.Poly(e, *lams).terms() if lams else [((), e)]):
            term = ctx.constant(flint.fmpq(int(sp.numer(coef)), int(sp.denom(coef))))
            for s, ex in zip(lams, monom): term = term * G[str(s)]**ex
            res = res + term
        return res
    U = [[conv(x) for x in w] for w in basis]
    t = [[zero]*5 for _ in range(4)]
    for l in range(3):
        for j in range(5): t[0][j] += G[f"s{l}"] * U[l][j]
    for m in range(k):
        c = G[f"c{m}"]
        t[0][ja] += c*G[f"a{m}"]; t[0][jb] += c*G[f"b{m}"]
        for r in (1, 2, 3):
            for j in range(5): t[r][j] += c*G[f"x{m}_{r}_{j}"]
    A = [[one + t[r][j] for j in range(5)] for r in range(4)]
    per = build.perm_poly_local(ctx, A) - 120
    nv = len(names)
    gens = {}
    for exps, c in zip(per.monoms(), per.coeffs()):
        key = tuple(exps[nv:])
        mon = ctx.from_dict({tuple(list(exps[:nv]) + [0]*len(par)): c})
        gens[key] = gens.get(key, zero) + mon
    return names, par, {kk: str(g) for kk, g in gens.items() if not g == zero}, (ja, jb), lams, basis

rng = np.random.default_rng(3)
for typ in ["(3,1,1)", "(2,2,1)", "(2,1,1,1)", "(1,1,1,1,1)"]:
    names, par, gens, (ja, jb), lams, basis = gens_with_keys(typ, 4)
    worst = 0
    for trial in range(4):
        val = {v: rng.normal() for v in names}
        pv = rng.normal(size=len(par))
        subs = {s: val[str(s)] for s in lams}
        U = [np.array([complex(x.subs(subs)) for x in w]) for w in basis]
        t = np.zeros((4, 5), complex)
        for l in range(3): t[0] += pv[l]*U[l]
        c = pv[3]
        t[0, ja] += c*val["a0"]; t[0, jb] += c*val["b0"]
        for r in (1, 2, 3):
            for j in range(5): t[r, j] += c*val[f"x0_{r}_{j}"]
        direct = perm_num(1 + t) - 120
        recon = 0
        for key, gs in gens.items():
            gv = complex(eval(gs.replace("^", "**"), {}, val))
            recon += gv * np.prod([pv[i]**int(key[i]) for i in range(len(par))])
        worst = max(worst, abs(direct - recon))
    print(typ, "generators", len(gens), "max |direct - reconstructed| =", worst)
