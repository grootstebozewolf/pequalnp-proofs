"""Exact: outside-different case: quadratic G-vector in span(1,eta) <=> Q_j = Q_out for j in S <=> Psi(S\\j) = Psi(S)."""
import sympy as sp, itertools
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
S = (2, 3, 4)
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
# note: unordered row pairs
Q = {j: (Psi(S) if j not in S else Psi([k for k in S if k != j])) for j in range(5)}
for j in S:
    print(j, "Psi(S) - Psi(S\\j) =", sp.factor(sp.expand(Q[0] - Q[j])))
# check generator list from lex elimination equals ideal (Psi(S)-Psi(S\j))
gens = [sp.expand(Q[0] - Q[j]) for j in S]
gb = sp.groebner(gens, *[x[r, j] for r in range(3) for j in S], order='grevlex')
print("GB of differences:", [sp.factor(g) for g in gb.exprs])
# relation with column sums: Psi(S) = T^2 - sum_r rs_r^2 - sum_j cs_j^2 + sum x^2 ?
T = sum(x[r, j] for r in range(3) for j in S)
rs = [sum(x[r, j] for j in S) for r in range(3)]
cs = [sum(x[r, j] for r in range(3)) for j in S]
sq = sum(x[r, j]**2 for r in range(3) for j in S)
print("2*Psi(S) == T^2 - sum rs^2 - sum cs^2 + sum x^2:", sp.expand(2*Psi(S) - (T**2 - sum(v**2 for v in rs) - sum(v**2 for v in cs) + sq)) == 0)
for j in S:
    colj = [x[r, j] for r in range(3)]
    # Psi(S) - Psi(S\j) = sum_{b != c} x_bj (rs_c - x_cj) ... check
    cand = sum(x[b, j]*(rs[c] - x[c, j]) for b, c in itertools.permutations(range(3), 2))
    print(j, "diff == sum_{b!=c} x_bj (rs_c - x_cj):", sp.expand(Q[0] - Q[j] - cand) == 0)
    cand2 = 2*cs[j]*T - 2*sum(x[r, j]*rs[r] for r in range(3)) - 2*cs[j]**2 + 2*sum(x[r, j]**2 for r in range(3))
    print(j, "diff == 2 cs_j (T - cs_j) - 2 sum_r x_rj (rs_r - x_rj):", sp.expand(Q[0] - Q[j] - cand2) == 0)
