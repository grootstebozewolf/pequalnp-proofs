"""Exact: outside-different eta position, 3-column support. Consequences of linear + quadratic G-vector in span(1,eta);
then scalar s^2, s^1 with general row-0. (per3 == 0 assumed separately.)"""
import sympy as sp, itertools
x = sp.Matrix(3, 3, lambda r, j: sp.symbols(f'x{r}{j+2}'))
cols = (0, 1, 2)
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
T = sum(x[r, j] for r in range(3) for j in cols)
rs = sp.Matrix([sum(x[r, j] for j in cols) for r in range(3)])
cs = [sum(x[r, j] for r in range(3)) for j in cols]
sq = sum(x[r, j]**2 for r in range(3) for j in cols)
zero_cs = {sp.symbols(f'x{r}{j+2}'): None for r in range(3) for j in cols}
# impose cs_j = 0 by substitution x_{2,j} = -x_{0,j}-x_{1,j}
sub = {x[2, j]: -x[0, j] - x[1, j] for j in cols}
diffs = [sp.expand((PsiS - Psi([k for k in cols if k != j])).subs(sub)) for j in cols]
for j, d in zip(cols, diffs):
    print("cs=0: Psi(S)-Psi(S\\j) for column", j+2, "=", sp.factor(d))
    colj = sp.Matrix([x[r, j] for r in range(3)]).subs(sub)
    rsv = rs.subs(sub)
    print("    == c_j.c_j - c_j.rs :", sp.expand(d - (colj.dot(colj) - colj.dot(rsv))) == 0)
print("cs=0: sum_j (Psi(S)-Psi(S\\j)) == sum_j ||c_j||^2 - ||rs||^2:",
      sp.expand(sum(diffs) - (sq.subs(sub) - rs.subs(sub).dot(rs.subs(sub)))) == 0)
print("cs=0: 2 Psi(S) == sq - sum rs^2 :", sp.expand(2*PsiS.subs(sub) - (sq.subs(sub) - rs.subs(sub).dot(rs.subs(sub)))) == 0)
# hence under cs=0 and all diffs 0: Psi(S) = 0
I = sp.groebner(diffs, *[x[r, j] for r in range(2) for j in cols], order='grevlex')
print("Psi(S) in ideal of diffs (cs=0)?", I.reduce(sp.expand(PsiS.subs(sub)))[1] == 0)
per = sum(sp.prod([x[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
print("per3 in ideal of diffs (cs=0)?", I.reduce(sp.expand(per.subs(sub)))[1] == 0)
# dimension of solution set of diffs in the 6-dim cs=0 space: hilbert? use dimension
print("dim of variety of diffs (cs=0):", I.dimension())
