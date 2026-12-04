"""General d=6 system: L6 = U_eta + span(v1, v2, v3).
Gauge: bottom parts of the 3 extra vectors: the 3x15 bottom matrix, in a chart where a chosen 3x3 minor is the identity.
Row-0 parts of extras modulo U_eta: supported on (ja, jb) -> 2 per extra.
"""
import itertools, sympy as sp, sys, flint
from ubasis import ubasis, TYPES
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
BOT = [(r, j) for r in (1, 2, 3) for j in range(5)]
piv = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0, 1, 2]
others = [i for i in range(15) if i not in piv]
# extras m=0..2 ; bottom entries: identity on piv columns, free elsewhere
names = [str(l) for l in lams] + [f"a{m}" for m in range(3)] + [f"b{m}" for m in range(3)] + [f"g{m}_{i}" for m in range(3) for i in others]
par = [f"s{l}" for l in range(3)] + [f"c{m}" for m in range(3)]
ctx = flint.fmpq_mpoly_ctx.get(names + par, "degrevlex")
G = dict(zip(names + par, ctx.gens()))
zero = ctx.constant(0); one = ctx.constant(1)
def conv(e):
    e = sp.expand(e); res = zero
    for monom, coef in (sp.Poly(e, *lams).terms() if lams else [((), e)]):
        term = ctx.constant(flint.fmpq(int(sp.numer(coef)), int(sp.denom(coef))))
        for sy, ex in zip(lams, monom): term = term * G[str(sy)]**ex
        res = res + term
    return res
U = [[conv(x) for x in w] for w in basis]
t = [[zero]*5 for _ in range(4)]
for l in range(3):
    for j in range(5): t[0][j] += G[f"s{l}"] * U[l][j]
for m in range(3):
    c = G[f"c{m}"]
    t[0][ja] += c*G[f"a{m}"]; t[0][jb] += c*G[f"b{m}"]
    for idx, (r, j) in enumerate(BOT):
        if idx in piv:
            if piv.index(idx) == m: t[r][j] += c
        else:
            t[r][j] += c*G[f"g{m}_{idx}"]
A = [[one + t[r][j] for j in range(5)] for r in range(4)]
per = zero
for e in itertools.permutations(range(5), 4):
    p = one
    for r in range(4): p = p * A[r][e[r]]
    per += p
per = per - 120
nv = len(names)
gens = {}
for exps, co in zip(per.monoms(), per.coeffs()):
    key = tuple(exps[nv:])
    mon = ctx.from_dict({tuple(list(exps[:nv]) + [0]*len(par)): co})
    gens[key] = gens.get(key, zero) + mon
gl = [g for g in gens.values() if not g == zero]
used = sorted({names[i] for g in gl for mm in g.monoms() for i in range(nv) if mm[i]})
fn = f"gen6_{typ}_p{'-'.join(map(str,piv))}.ms"
with open(fn, "w") as f:
    f.write(",".join(used) + "\n0\n" + ",\n".join(str(g) for g in gl) + "\n")
print(fn, "unknowns", len(used), "gens", len(gl), "maxdeg", max(g.total_degree() for g in gl))
