"""Linear (degree-1-in-c) conditions for d=4 extension, solved symbolically -> parametrization of the bottom part X.
X rows 1..3, columns 0..4.  Column sums sigma_j = sum_r X[r][j]."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r][e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); c = sp.symbols("c")
a, b = sp.symbols("a b")
X = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"x{r+1}{j}"))
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
t[0, ja] += c*a; t[0, jb] += c*b
for r in range(3):
    for j in range(5): t[r+1, j] += c*X[r, j]
A = sp.ones(4, 5) + t
Q = perm(A.tolist()) - 120
P = sp.Poly(Q, *(s + (c,)))
lin = []
for mon, co in P.terms():
    if mon[3] == 1 and sum(mon[:3]) <= 1:
        lin.append(sp.expand(co))
sig = [sum(X[r, j] for r in range(3)) for j in range(5)]
print("linear conditions:", len(lin))
# check: are they spanned by: sigma_j - alpha - beta*eta_j (for all j) and a+b+sum sigma ?
al, be = sp.symbols("al be")
target = [sig[j] - al - be*eta[j] for j in range(5)] + [a + b + sum(sig)]
vars_ = list(X) + [a, b, al, be] + lams
M1 = sp.Matrix([[sp.Poly(e, *vars_).coeff_monomial(v) if not v.is_number else 0 for v in vars_] for e in lin])
# Compare the space of linear conditions with candidate functionals
def coeffs(e, vs):
    pe = sp.Poly(sp.expand(e), *vs)
    return [pe.coeff_monomial(v) for v in vs]
allv = list(X) + [a, b]
Lc = sp.Matrix([coeffs(e, allv) for e in lin])
cand = [sig[j] - al - be*eta[j] for j in range(5)]
# eliminate al, be: the conditions "sigma in span(1, eta)": take 3x3 minors of [1, eta, sigma]
M = sp.Matrix([[1]*5, list(eta), sig])
sig_conds = [M[:, list(cmb)].det() for cmb in itertools.combinations(range(5), 3)]
Cc = sp.Matrix([coeffs(e, allv) for e in sig_conds] + [coeffs(a + b + sum(sig), allv)])
print("rank lin:", Lc.rank(), " rank candidates:", Cc.rank(), " rank union:", Lc.col_join(Cc).rank())
