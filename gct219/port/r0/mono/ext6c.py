"""Linear analysis of the 5->6 extension: collect conditions linear in w; compute the solution space for w (mod L5) and
check whether its bottom part lies in K_{j*} (which would mean no genuine extension from the linear conditions alone)."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]; jstar = int(sys.argv[2])
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); k1, k2, e = sp.symbols("k1 k2 e")
W = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"w{r}{j}"))
wv = list(W)
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
t[1, jstar] += k1 + k2; t[2, jstar] += -k1; t[3, jstar] += -k2
t += e*W
Q = perm(sp.ones(4, 5) + t) - 120
params = list(s) + [k1, k2, e]
lin = []
quad = []
for mon, co in sp.Poly(Q, *params).terms():
    if mon[-1] >= 1:
        co = sp.expand(co)
        dw = sp.Poly(co, *wv).total_degree()
        (lin if dw == 1 else quad).append((mon, co))
print(typ, "j*", jstar, "linear-in-w conditions:", len(lin), " higher:", len(quad))
# matrix of linear conditions
rows = []
for mon, co in lin:
    P = sp.Poly(co, *wv)
    rows.append([P.coeff_monomial(v) for v in wv])
M = sp.Matrix(rows)
# reduce coefficients: entries may depend on lambda; compute rank generically by evaluating at random lambda and symbolically
rk = M.rank()
print("rank of linear system (symbolic, generic lambda assumed):", rk)
ns = M.nullspace()
print("solution dim:", len(ns))
# L5 inside solutions? build L5 basis vectors in 20 coords
def flat(Mb): return sp.Matrix([Mb[r, j] for r in range(4) for j in range(5)])
L5 = []
for b in basis:
    Mb = sp.zeros(4, 5)
    for j in range(5): Mb[0, j] = b[j]
    L5.append(flat(Mb))
for (r1, r2) in ((1, 2), (1, 3)):
    Mb = sp.zeros(4, 5); Mb[r1, jstar] = 1; Mb[r2, jstar] = -1; L5.append(flat(Mb))
L5m = sp.Matrix.hstack(*L5)
sol = sp.Matrix.hstack(*ns) if ns else sp.zeros(20, 0)
both = L5m.row_join(sol)
print("dim L5 =", L5m.rank(), " dim(L5 + solutions) =", both.rank(), " => extra dims beyond L5:", both.rank() - L5m.rank())
# bottom parts: rows 1..3 coords indices
bot_idx = [r*5 + j for r in (1, 2, 3) for j in range(5)]
Kb = L5m[bot_idx, :]
solb = both[bot_idx, :]
print("bottom rank L5:", Kb.rank(), " bottom rank (L5+sol):", solb.rank(), " => bottom extra:", solb.rank() - Kb.rank())
