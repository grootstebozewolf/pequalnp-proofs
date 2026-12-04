"""Extension L5 = U_eta + K_{j*}  ->  L6 = L5 + span(w).  Symbolic system (sympy, exact over QQ(lambda)).
w parametrized: all 20 entries, then reduced modulo L5 by fixing a complement:
  - row 0 of w: modulo U_eta -> supported on ja, jb (2 params)
  - bottom rows of w: modulo K_{j*} (K spans {col j*, rows1..3, col sum 0}, dim 2). Complement: we keep all 15 but note redundancy;
    nondegeneracy handled by charts on bottom modulo K.
Level: perm(J + u + k + e*w) = 120 for all coefficients."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1]; jstar = int(sys.argv[2])
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); k1, k2, e = sp.symbols("k1 k2 e")
W = sp.Matrix(4, 5, lambda r, j: sp.symbols(f"w{r}{j}"))
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
t[1, jstar] += k1 + k2; t[2, jstar] += -k1; t[3, jstar] += -k2
t += e*W
Q = perm(sp.ones(4, 5) + t) - 120
params = list(s) + [k1, k2, e]
conds = []
for mon, co in sp.Poly(Q, *params).terms():
    # only terms with e-degree >= 1 (e=0 part vanishes since L5 level)
    if mon[-1] >= 1:
        conds.append((mon, sp.factor(co)))
print(typ, "j*", jstar, "ja jb", ja, jb, "conditions:", len(conds))
for mon, co in conds:
    print("   mon(s,k1,k2,e) =", mon, ":", str(co)[:250])
