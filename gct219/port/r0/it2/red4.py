"""Exact: outside-different eta position. Variety in the cs=0 space (6-dim) cut by the quadratic-vector conditions.
Also: per3 on it."""
import sympy as sp, itertools
x = sp.Matrix(3, 3, lambda r, j: sp.symbols(f'x{r}{j+2}'))
cols = (0, 1, 2)
def Psi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
sub = {x[2, j]: -x[0, j] - x[1, j] for j in cols}
vars6 = [x[r, j] for r in range(2) for j in cols]
diffs = [sp.expand((PsiS - Psi([k for k in cols if k != j])).subs(sub)) for j in cols]
per = sum(sp.prod([x[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
I = sp.groebner(diffs, *vars6, order='grevlex')
from sympy import ZZ
# dimension via sympy: use ideal dimension? compute with Groebner leading terms
import sympy
def dim_from_gb(gb, vars):
    # crude: count via Hilbert? use sympy.polys? fallback: Singular not available. Use Macaulay via leading monomials and maximal independent set.
    lms = [sp.Poly(g, *vars).LM(order=gb.order).exponents for g in gb.exprs]
    n = len(vars)
    best = 0
    for r in range(n + 1):
        for idx in itertools.combinations(range(n), r):
            ok = all(any(e[i] > 0 for i in range(n) if i not in idx) for e in lms)
            if ok: best = max(best, r)
    return best
print("dim variety (diffs) in cs=0 space:", dim_from_gb(I, vars6))
Ip = sp.groebner(diffs + [sp.expand(per.subs(sub))], *vars6, order='grevlex')
print("dim variety (diffs + per3) in cs=0 space:", dim_from_gb(Ip, vars6))
# factor the diffs
for d in diffs: print(sp.factor(d))
