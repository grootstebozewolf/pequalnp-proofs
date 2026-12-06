"""t494u: exact sympy check of the Part-3 §2 cofactors against the REAL definitions (SubDefs.lean = upstream/P7geoStandalone.lean:
Q1/R1/Y1 sums over ordered tuples of pairwise distinct indices; L482Defs cs5/e5/S1x/rx/Q2x/G3x; cQm).
For each pair (j,k) in ((1,0),(2,0),(4,3)) with uB 0/1/2: LAc component diff == cofactor combination of Q1/R1/Y1 (uB m)(t), where
t(r+1, j) = cQm V r j + lam (rows 1..3), ring identity over QQ in the 15 entries of V and lam."""
import sympy as sp, itertools
R5 = range(5)
V = [[sp.Symbol(f'v{r}{j}') for j in R5] for r in range(3)]; lam = sp.Symbol('lam')
cQm = lambda a, r, j: a[r][j] - sum(a[r][k] for k in R5) / 3
Z = [[cQm(V, r, j) for j in R5] for r in range(3)]
t = {(r + 1, j): Z[r][j] + lam for r in range(3) for j in R5}
uB = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
dist = lambda *xs: len(set(xs)) == len(xs)
def Q1(x): return sum(x[j] * (t[1, l] + t[2, l] + t[3, l]) for j in R5 for l in R5 if j != l)
def R1(x): return sum(x[j] * (t[1, l] * t[2, m] + t[1, l] * t[3, m] + t[2, l] * t[3, m]) for j in R5 for l in R5 for m in R5 if dist(j, l, m))
def Y1(x): return sum(x[j] * t[1, l] * t[2, m] * t[3, n] for j in R5 for l in R5 for m in R5 for n in R5 if dist(j, l, m, n))
cs5 = lambda j: V[0][j] + V[1][j] + V[2][j]
e5 = lambda j: V[0][j] * V[1][j] + V[0][j] * V[2][j] + V[1][j] * V[2][j]
S1x = lambda j: sum(Z[0][l] + Z[1][l] + Z[2][l] for l in R5 if l != j)
rx = lambda r, j: sum(Z[r][l] for l in R5 if l != j)
Q2x = lambda j: rx(0, j) * rx(1, j) + rx(0, j) * rx(2, j) + rx(1, j) * rx(2, j) - sum(Z[0][l] * Z[1][l] + Z[0][l] * Z[2][l] + Z[1][l] * Z[2][l] for l in R5 if l != j)
G3x = lambda j: sum(Z[0][l] * Z[1][m] * Z[2][n] for l in R5 for m in R5 for n in R5 if dist(j, l, m, n))
comps = [cs5, e5, S1x, Q2x, G3x]
# the user's cofactors (hQ, hR, hY stand for Q1, R1, Y1 of uB m)
cof = [lambda q, r, y: q, lambda q, r, y: 3 * lam * q - sp.Rational(1, 2) * r, lambda q, r, y: -q,
       lambda q, r, y: 6 * lam * q - r, lambda q, r, y: -6 * lam**2 * q + 2 * lam * r - y]
bad = 0
for m, (j, k) in enumerate(((1, 0), (2, 0), (4, 3))):
    q, r, y = Q1(uB[m]), R1(uB[m]), Y1(uB[m])
    for ci, (f, c) in enumerate(zip(comps, cof)):
        res = sp.expand(f(j) - f(k) - c(q, r, y))
        print(f'pair ({j},{k}) uB {m} component {ci} ({f.__name__ if hasattr(f,"__name__") else ""}): residual', 'ZERO' if res == 0 else f'NONZERO ({len(sp.Add.make_args(res))} terms)', flush=True)
        if res != 0: bad += 1
print('nonzero residuals:', bad)
