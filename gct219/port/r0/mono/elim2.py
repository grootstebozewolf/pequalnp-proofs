"""Branch where the pivot 2x2 minor for (al, be) is nonzero: solve al, be rationally, substitute, then
eliminate a linearly from s-constant conditions. Reduced system in (lambda, y's)."""
import itertools as it, sys, pickle, flint
from fractions import Fraction
sys.path.insert(0, ".")
import sympy as sp
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
E = pickle.load(open(f"elim_{typ}.pkl", "rb"))
al, be, a = sp.symbols("al be a")
yv = [sp.symbols(f"y{r}{j}") for r in (1, 2) for j in range(5)]
allv = lams + yv
ctx = flint.fmpq_mpoly_ctx.get([str(v) for v in allv], "degrevlex")
G = dict(zip([str(v) for v in allv], ctx.gens()))
def to_flint(e):
    e = sp.expand(e)
    if e == 0: return ctx.constant(0)
    P = sp.Poly(e, *allv)
    dct = {}
    for mon, cf in P.terms():
        dct[tuple(mon)] = flint.fmpq(int(sp.numer(cf)), int(sp.denom(cf)))
    return ctx.from_dict(dct)
# linear rows in (al, be)
rows = []
for key, cc in E["slin"]:
    P = sp.Poly(sp.expand(cc), al, be)
    rows.append((to_flint(P.coeff_monomial(al)), to_flint(P.coeff_monomial(be)), to_flint(-P.coeff_monomial(1))))
i1, i2 = E["piv"]
A11, A12, r1 = rows[i1]; A21, A22, r2 = rows[i2]
D = A11*A22 - A12*A21
# Cramer: al = (r1 A22 - A12 r2)/D ; be = (A11 r2 - r1 A21)/D
Nal = r1*A22 - A12*r2
Nbe = A11*r2 - r1*A21
# consistency: for other rows: A_k1 Nal + A_k2 Nbe - r_k D = 0
cons = []
for k in range(len(rows)):
    if k in (i1, i2): continue
    Ak1, Ak2, rk = rows[k]
    cons.append(Ak1*Nal + Ak2*Nbe - rk*D)
print("consistency eqs from s-linear:", len(cons))
# s-constant conditions: linear in a, with coefficients polynomial in al, be, lambda, y
# substitute al = Nal/D, be = Nbe/D -> multiply by D^deg
sc = []
for key, cc in E["sconst"]:
    P = sp.Poly(sp.expand(cc), a, al, be)
    terms = {}
    for mon, cf in P.terms():
        terms.setdefault(mon, []).append(cf)
    # represent as sum c_{pqr} a^p al^q be^r
    expr_terms = []
    maxdeg = 0
    for mon, cfs in terms.items():
        pa, pal, pbe = mon
        cf = sum(cfs)
        deg = pal + pbe
        maxdeg = max(maxdeg, deg)
        expr_terms.append((pa, pal, pbe, to_flint(cf)))
    # multiply by D^maxdeg
    tot = ctx.constant(0)
    # compute max overall
    sc.append((expr_terms, maxdeg))
# find global max deg
gmax = max(m for _, m in sc)
res_a = []
for expr_terms, _ in sc:
    tot = ctx.constant(0)
    for pa, pal, pbe, cf in expr_terms:
        tot = tot + cf * ctx.constant(1)  # placeholder
    res_a.append(expr_terms)
# Build polynomials in a with coefficients in frac: coefficient of a^p = sum cf * Nal^pal Nbe^pbe * D^(gmax-pal-pbe)
polys_in_a = []
for expr_terms, _ in sc:
    byp = {}
    for pa, pal, pbe, cf in expr_terms:
        term = cf * Nal**pal * Nbe**pbe * D**(gmax - pal - pbe)
        byp[pa] = byp.get(pa, ctx.constant(0)) + term
    polys_in_a.append(byp)
for i, byp in enumerate(polys_in_a):
    print("s-const", i, "powers of a:", sorted(byp.keys()), " sizes:", {p: len(list(v.monoms())) for p, v in byp.items()})
pickle.dump(dict(cons=[str(c_) for c_ in cons], polys_in_a=[{p: str(v) for p, v in b.items()} for b in polys_in_a], vars=[str(v) for v in allv]), open(f"elim2_{typ}.pkl", "wb"))
