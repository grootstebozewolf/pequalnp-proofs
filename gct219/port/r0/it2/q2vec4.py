"""Exact: eliminate a,b from Q_j = a + b eta_j (quadratic G-vector in span(1,eta)), both eta positions."""
import sympy as sp, itertools
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
S = (2, 3, 4)
def Phi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in R for m in R if l != m)
PhiS = Phi(S)
Q = {j: (PhiS if j not in S else Phi([k for k in S if k != j])) for j in range(5)}
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
e2, e3, e4 = sp.symbols('e2 e3 e4'); a, b = sp.symbols('a b')
xs = [x[r, j] for r in range(3) for j in S]
for name, eta in (("outside different eta=(0,1,e2,e3,e4)", [0, 1, e2, e3, e4]),
                  ("outside equal eta=(0,0,1,e3,e4)", [0, 0, 1, e3, e4])):
    eqs = [sp.expand(Q[j] - a - b*eta[j]) for j in range(5)]
    gb = sp.groebner(eqs, a, b, e2, e3, e4, *xs, order='lex')
    elim = [sp.factor(g) for g in gb.exprs if not g.has(a, b)]
    print("=====", name)
    for g in elim: print("   ", g)
