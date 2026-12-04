"""Exact check: the 3 quadratic conditions (outside-different case, cs=0) are linearly independent as quadratic forms,
hence the 6-dim cs=0 space has no >=4-dim linear subspace on which all three vanish."""
import sympy as sp, itertools
x = sp.Matrix(3, 3, lambda r, j: sp.symbols(f'x{r}{j+2}'))
cols = (0, 1, 2)
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
sub = {x[2, j]: -x[0, j] - x[1, j] for j in cols}
vars6 = [x[r, j] for r in range(2) for j in cols]
diffs = [sp.expand((PsiS - Psi([k for k in cols if k != j])).subs(sub)) for j in cols]
mons = sorted(set(m for d in diffs for m in sp.Poly(d, *vars6).monoms()))
M = sp.Matrix([[sp.Poly(d, *vars6).coeff_monomial(m) for m in mons] for d in diffs])
print("rank of the 3 quadratic forms:", M.rank())
# symmetric matrices of the quadratic forms and check linear independence directly
print("factor diffs:"); [print("  ", sp.factor(d)) for d in diffs]
# per3 restricted
per = sum(sp.prod([x[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
print("per3 | cs=0:", sp.factor(sp.expand(per.subs(sub))))
