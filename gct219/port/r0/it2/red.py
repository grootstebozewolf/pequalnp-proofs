"""Exact reduction for 3-column support, per3 == 0 on X, dim X = 4.
Notation: column vectors of the 3x3 block on S={2,3,4}: c_j in C^3.  cs_j = 1.c_j, T = sum cs_j.
Psi(R) = sum_{unordered row pairs b<c} sum_{l != m in R} x_bl x_cm.
G-vector parts (verified in scal6.py / q2vec3.py):
  linear   L_j = T (j outside S),  T - cs_j (j in S)
  quadratic Q_j = Psi(S) (j outside), Psi(S\\j) (j in S)
  cubic    C_j = per3 (j outside), 0 (j in S)
Scalar conditions with row-0 part r0, sig = sum r0:
  s3: sig + T = 0;  s2: 6 r0.L + 6 Psi(S) = 0;  s1: r0.Q + 2 per3 = 0;  s0: r0.C = 0."""
import sympy as sp, itertools
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
r0 = sp.symbols('rr0:5')
S = (2, 3, 4)
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
T = sum(cs.values())
PsiS = Psi(S)
# check Psi vs Phi earlier: Phi = 2 Psi
# outside-different eta = (0,1,e2,e3,e4): linear vector in span(1,eta) <=> cs_j = 0 for all j in S.
# Under cs = 0: Psi(S) - Psi(S\\j) = cs_j (T - cs_j) - col_j . (rs - col_j)
rs = [sum(x[r, j] for j in S) for r in range(3)]
for j in S:
    colj_dot = sum(x[r, j]*(rs[r] - x[r, j]) for r in range(3))
    lhs = sp.expand(PsiS - Psi([k for k in S if k != j]))
    print(j, "Psi(S)-Psi(S\\j) == cs_j(T - cs_j) - c_j.(rs - c_j):", sp.expand(lhs - (cs[j]*(T - cs[j]) - colj_dot)) == 0)
# quadratic relation: 2 Psi(S) = T^2 - sum rs^2 - sum cs^2 + sum x^2
sq = sum(x[r, j]**2 for r in range(3) for j in S)
print("2 Psi(S) == T^2 - sum rs^2 - sum cs^2 + sum_entries x^2:", sp.expand(2*PsiS - (T**2 - sum(v**2 for v in rs) - sum(v**2 for v in cs) + sq)) == 0)
# permanent expansion: per3 = T^3 - ... use formula per(M) = ... check: 6 per3 = T^3 - 3 T sum cs^2 + 2 sum cs^3 - 3 T sum rs^2 + 2 sum rs^3 + 6 sum x^3 - 3 ... skip
