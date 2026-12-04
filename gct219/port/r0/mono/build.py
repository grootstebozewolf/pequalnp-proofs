"""Build msolve systems for the monotone-reduction search.
L_d = U_eta + span(v_1..v_k), k = d-3.  v_m has row-0 part supported on columns ja, jb (row-0 modulo U_eta) and arbitrary rows 1..3.
Unknowns: lambda parameters of eta, and for each v_m:  x{m}_{r}_{j} (r=1..3, j=0..4), a{m}, b{m} (row 0 at ja, jb).
Non-degeneracy chart (chart = list of k bottom-entry indices, linearised as (r-1)*5+j): the k x k minor of the
rows-1..3 parts of v_1..v_k on those k columns equals 1 (Rabinowitsch z).  Charts cover "the bottom parts are independent",
i.e. dim L_d = d and L_d ∩ row0-supported = U_eta.
eta-genericity: product of differences of the distinct eta values != 0 (Rabinowitsch y).
Level: perm(J + t) = 120 for all t in L_d."""
import itertools, sys, flint, sympy as sp
from ubasis import ubasis, eta_symbols, TYPES

BOT = [(r, j) for r in (1, 2, 3) for j in range(5)]

def perm_poly_local(ctx, A):
    tot = ctx.constant(0)
    for e in itertools.permutations(range(5), 4):
        p = ctx.constant(1)
        for r in range(4):
            p = p * A[r][e[r]]
        tot = tot + p
    return tot

def det_small(ctx, M):
    n = len(M)
    if n == 0: return ctx.constant(1)
    if n == 1: return M[0][0]
    s = ctx.constant(0)
    for j in range(n):
        sub = [[M[a][b] for b in range(n) if b != j] for a in range(1, n)]
        term = M[0][j] * det_small(ctx, sub)
        s = s + (term if j % 2 == 0 else -term)
    return s

def eta_diffs(typ):
    eta, lams = eta_symbols(typ)
    vals = []
    for e in eta:
        if not any(sp.expand(e - v) == 0 for v in vals): vals.append(e)
    return [sp.expand(vals[a] - vals[b]) for a in range(len(vals)) for b in range(a + 1, len(vals))]

def build(typ, d, prime=0, out=None, chart=None, generic=True, pivot_normalize=False):
    k = d - 3
    basis, eta_s, lams, (ja, jb) = ubasis(typ)
    lam_names = [str(s) for s in lams]
    vnames = []
    for m in range(k):
        vnames += [f"a{m}", f"b{m}"] + [f"x{m}_{r}_{j}" for r in (1, 2, 3) for j in range(5)]
    extra = []
    if k > 0: extra.append("z")
    if generic: extra.append("y")
    names = lam_names + vnames + extra
    par = [f"s{l}" for l in range(3)] + [f"c{m}" for m in range(k)]
    ctx = flint.fmpq_mpoly_ctx.get(names + par, "degrevlex")
    G = dict(zip(names + par, ctx.gens()))
    zero = ctx.constant(0); one = ctx.constant(1)
    def conv(e):
        e = sp.expand(e); res = zero
        for monom, coef in (sp.Poly(e, *lams).terms() if lams else [((), e)]):
            term = ctx.constant(flint.fmpq(int(sp.numer(coef)), int(sp.denom(coef))))
            for s, ex in zip(lams, monom):
                term = term * G[str(s)]**ex
            res = res + term
        return res
    U = [[conv(x) for x in w] for w in basis]
    t = [[zero]*5 for _ in range(4)]
    for l in range(3):
        for j in range(5):
            t[0][j] = t[0][j] + G[f"s{l}"] * U[l][j]
    for m in range(k):
        c = G[f"c{m}"]
        t[0][ja] = t[0][ja] + c * G[f"a{m}"]
        t[0][jb] = t[0][jb] + c * G[f"b{m}"]
        for r in (1, 2, 3):
            for j in range(5):
                t[r][j] = t[r][j] + c * G[f"x{m}_{r}_{j}"]
    A = [[one + t[r][j] for j in range(5)] for r in range(4)]
    per = perm_poly_local(ctx, A) - 120
    nv = len(names); npar = len(par)
    gens = {}
    for exps, c in zip(per.monoms(), per.coeffs()):
        key = tuple(exps[nv:])
        mon = ctx.from_dict({tuple(list(exps[:nv]) + [0]*npar): c})
        gens[key] = gens.get(key, zero) + mon
    gl = [g for g in gens.values() if not g == zero]
    if k > 0:
        if chart is None: chart = list(range(k))
        M = [[G[f"x{m}_{BOT[cc][0]}_{BOT[cc][1]}"] for cc in chart] for m in range(k)]
        gl.append(G["z"] * det_small(ctx, M) - 1)
    if generic:
        prod = one
        for dff in eta_diffs(typ):
            prod = prod * conv(dff)
        gl.append(G["y"] * prod - 1)
    used = sorted({names[i] for g in gl for mm in g.monoms() for i in range(nv) if mm[i]})
    tag = out or f"mono_{typ}_d{d}_c{'-'.join(map(str, chart or []))}"
    with open(tag + ".ms", "w") as f:
        f.write(",".join(used) + "\n" + str(prime) + "\n" + ",\n".join(str(g) for g in gl) + "\n")
    print(tag, "prime", prime, "unknowns", len(used), "gens", len(gl), "maxdeg", max(g.total_degree() for g in gl), flush=True)
    return tag + ".ms"

if __name__ == "__main__":
    typ = sys.argv[1]; d = int(sys.argv[2]); prime = int(sys.argv[3])
    chart = [int(c) for c in sys.argv[4].split(",")] if len(sys.argv) > 4 and sys.argv[4] else None
    build(typ, d, prime, chart=chart)
