"""Degree-2-in-c conditions for d=4 extension: structure."""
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
groups = {}
for mon, co in P.terms():
    groups.setdefault((mon[3], sum(mon[:3])), []).append((mon[:3], sp.expand(co)))
for kkey in sorted(groups):
    print("c-deg", kkey[0], "s-deg", kkey[1], "count", len(groups[kkey]))
# candidate closed form: for the s-linear, c^2 part: consider pair-column sums
sig = [sum(X[r, j] for r in range(3)) for j in range(5)]
# pairwise products of rows: for rows r<r'
def row(r): return [X[r, j] for j in range(5)]
# sigma^{(2)}_j?  Let us test: coefficient for u_l (s_l) equals  c_const * sum over pairs of rows of ...
