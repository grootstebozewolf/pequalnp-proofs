"""Cubic (top-degree) conditions for general d=6: L = U_eta + span(v1,v2,v3).
Top degree terms (degree 4 in the c's) of perm: sum_j rho_j(c) * per3(X(c) without column j), X(c) = sum c_m X_m.
Also degree-3-in-c with s^1: sum_j u_j * per3(X(c) without j)  (s-linear cubic).
Study the s-linear cubic conditions: vector (per3(X without j))_j in span(1, eta) for all X in the bottom span B (polarized)."""
import itertools, sympy as sp, sys
from ubasis import ubasis
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
basis, eta, lams, (ja, jb) = ubasis(typ)
cs = sp.symbols("c0:3"); s = sp.symbols("s0:3")
Xs = [sp.Matrix(3, 5, lambda r, j: sp.symbols(f"x{m}_{r+1}{j}")) for m in range(3)]
rho = [[sp.symbols(f"r{m}_{j}") for j in range(5)] for m in range(3)]
u = [sum(s[l]*basis[l][j] for l in range(3)) for j in range(5)]
def per(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(M.shape[1]), 3)))
X = sum((cs[m]*Xs[m] for m in range(3)), sp.zeros(3, 5))
P3 = [per(X[:, [k for k in range(5) if k != j]]) for j in range(5)]
# s-linear cubic condition: sum_j u_j P3_j = 0 for all s  <=> for each basis u_l
for l in range(3):
    expr = sp.expand(sum(basis[l][j]*P3[j] for j in range(5)))
    print(f"s_{l}-linear cubic: terms", len(sp.Poly(expr, *cs).terms()) if expr != 0 else 0)
# check: is sum_j u_j P3_j proportional to something interpretable? print factored for l=0
expr = sp.expand(sum(basis[0][j]*P3[j] for j in range(5)))
print(sp.factor(expr))
