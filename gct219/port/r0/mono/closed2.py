"""Closed forms for coefficients of P_j(c) = per(B without column j), B = J + cX (3 rows, 5 cols)."""
import itertools, sympy as sp
c = sp.symbols("c")
X = sp.Matrix(3, 5, lambda r, j: sp.symbols(f"x{r+1}{j}"))
def per3(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(3)]) for e in itertools.permutations(range(M.shape[1]), 3)))
B = sp.ones(3, 5) + c*X
P = []
for j in range(5):
    cols = [k for k in range(5) if k != j]
    P.append(sp.Poly(per3(B[:, cols]), c))
sig = [sum(X[r, j] for r in range(3)) for j in range(5)]
S = sum(sig)
def match(expr, cand, name):
    d = sp.expand(expr - cand)
    print(f"   {name}: {'MATCH' if d == 0 else 'differs: ' + str(d)[:200]}")
for j in range(5):
    print("column", j)
    match(P[j].coeff_monomial(c), 6*(S - sig[j]), "deg1 = 6(S - sigma_j)")
    # degree 2: 2 * sum over pairs of rows of [ (S - sig_j)^2 - sum_{k!=j} sig_k^2  - pair-of-same-row terms ]... try elementary approach
    cols = [k for k in range(5) if k != j]
    # e2 of "entries" counted with distinct rows and distinct columns:
    tot2 = 0
    for (r1, r2) in itertools.combinations(range(3), 2):
        for (k1, k2) in itertools.permutations(cols, 2):
            tot2 += X[r1, k1]*X[r2, k2]
    match(P[j].coeff_monomial(c**2), 2*tot2, "deg2 = 2*sum_{row pairs} sum_{distinct cols != j} X r1 k1 X r2 k2")
    tot3 = 0
    for e in itertools.permutations(cols, 3):
        tot3 += X[0, e[0]]*X[1, e[1]]*X[2, e[2]]
    match(P[j].coeff_monomial(c**3), tot3, "deg3 = per(X without column j)")
