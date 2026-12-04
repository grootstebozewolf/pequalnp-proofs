"""Structural analysis of the d=4 extension system (one extra vector v), symbolic (sympy).
t(s,c) = sum_l s_l u_l (row 0) + c v.  Q(c) := perm(J+t) - 120 as polynomial in s, c."""
import itertools, sympy as sp, sys
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r][e[r]] for r in range(4)]) for e in PERMS))
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
s = sp.symbols("s0:3"); c = sp.symbols("c")
a, b = sp.symbols("a b")
X = {(r, j): sp.symbols(f"x{r}{j}") for r in (1, 2, 3) for j in range(5)}
t = [[0]*5 for _ in range(4)]
for l in range(3):
    for j in range(5): t[0][j] += s[l]*basis[l][j]
t[0][ja] += c*a; t[0][jb] += c*b
for (r, j), v in X.items(): t[r][j] += c*v
A = [[1 + t[r][j] for j in range(5)] for r in range(4)]
Q = perm(A) - 120
P = sp.Poly(Q, *(s + (c,)))
terms = {}
for mon, co in P.terms():
    terms.setdefault(mon[3], []).append((mon[:3], sp.expand(co)))
for dc in sorted(terms):
    print(f"=== degree {dc} in c: {len(terms[dc])} coeff(s)")
    for ms, co in terms[dc]:
        f = sp.factor(co)
        print("   s-monom", ms, ":", str(f)[:600])
