"""Restricted to the linear-condition solution space for w (5->6), analyse the higher conditions:
w = sum g_i N_i (nullspace). Which combinations of the g's give a genuine extension?"""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]; jstar = int(sys.argv[2])
basis, eta, lams, (ja, jb) = ubasis(typ)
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
        co = sp.expand(co); allc.append((mon, co))
        if sp.Poly(co, *wv).total_degree() == 1: lin.append(co)
M = sp.Matrix([[sp.Poly(co, *wv).coeff_monomial(v) for v in wv] for co in lin])
ns = M.nullspace()
ns2 = []
for v in ns:
    L = sp.Integer(1)
    for x in v: L = sp.lcm(L, sp.denom(sp.together(x)))
    ns2.append(sp.Matrix([sp.expand(x*L) for x in v]))
ns = ns2
g = sp.symbols(f"g0:{len(ns)}")
wgen = sum((g[i]*ns[i] for i in range(len(ns))), sp.zeros(20, 1))
subs = {wv[i]: wgen[i] for i in range(20)}
print(typ, "j*", jstar, "nullspace dim", len(ns))
for i, v in enumerate(ns):
    print(f"  N{i} =\n", sp.Matrix(4, 5, lambda r, j: sp.factor(v[r*5+j])))
seen = []
for mon, co in allc:
    cc = sp.factor(sp.expand(co.subs(subs)))
    if cc != 0 and cc not in seen:
        seen.append(cc)
print("distinct nonzero higher conditions:", len(seen))
for cc in seen:
    print("   ", str(cc)[:400])
