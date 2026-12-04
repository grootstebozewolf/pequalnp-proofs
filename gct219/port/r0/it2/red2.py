"""Exact identities among Psi, column sums, row sums, entry squares (3x3 block on S)."""
import sympy as sp, itertools
x = sp.Matrix(3, 3, lambda r, j: sp.symbols(f'x{r}{j+2}'))
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cols = (0, 1, 2)
PsiS = Psi(cols)
T = sum(x[r, j] for r in range(3) for j in cols)
rs = [sum(x[r, j] for j in cols) for r in range(3)]
cs = [sum(x[r, j] for r in range(3)) for j in cols]
sq = sum(x[r, j]**2 for r in range(3) for j in cols)
for name, cand in {"T^2 - sum rs^2 - sum cs^2 + sq": T**2 - sum(v**2 for v in rs) - sum(v**2 for v in cs) + sq,
                   "(T^2 - sum rs^2 - sum cs^2 + sq)/2": (T**2 - sum(v**2 for v in rs) - sum(v**2 for v in cs) + sq)/2}.items():
    print("Psi(S) ==", name, ":", sp.expand(PsiS - cand) == 0)
# Psi(S\j)
for j in cols:
    R = [k for k in cols if k != j]
    print(j, "Psi(S\\j) =", sp.factor(Psi(R)))
# permanent
per = sum(sp.prod([x[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
print("per3 =", sp.factor(per))
