"""Exact: x-degree-2 part (quadratic) of the G-vector under 3-column support S={2,3,4}; membership in span(1, eta)."""
import sympy as sp, itertools
s = sp.symbols('s')
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
r0 = sp.symbols('rr0:5')
S = (2, 3, 4)
supp = {x[r, j]: 0 for r in range(3) for j in (0, 1)}
A = sp.zeros(4, 5)
for j in range(5): A[0, j] = r0[j]
for rr in range(3):
    for j in range(5): A[rr + 1, j] = x[rr, j]
As = A + s*sp.ones(4, 5)
tot = sp.expand(sum(sp.prod([As[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4)) - 120*s**4)
xs = [x[r, j] for r in range(3) for j in range(5)]
P = sp.Poly(tot, *r0)
Gj = {j: sp.expand(P.coeff_monomial(r0[j]).subs(supp)) for j in range(5)}
def xpart(expr, d):
    Q = sp.Poly(sp.expand(expr), *xs, s)
    return sp.expand(sum(c*sp.prod([v**m for v, m in zip(xs + [s], mon)]) for mon, c in zip(Q.monoms(), Q.coeffs()) if sum(mon[:len(xs)]) == d))
def Phi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in R for m in R if l != m)
Q2 = {}
for j in range(5):
    Q2[j] = sp.expand(xpart(Gj[j], 2) / (2*s))
    R = S if j not in S else [k for k in S if k != j]
    print(j, "quad G_j /(2s) == Phi(S\\j or S):", sp.expand(Q2[j] - Phi(R)) == 0)
e = sp.symbols('e1:5'); a, b = sp.symbols('a b')
for name, eta in (("outside different eta=(0,1,e2,e3,e4)", [0, 1, e[1], e[2], e[3]]),
                  ("outside equal eta=(0,0,1,e3,e4)", [0, 0, 1, e[2], e[3]])):
    eqs = [Q2[j] - a - b*eta[j] for j in range(5)]
    gb = sp.groebner(eqs, a, b, *e[1:], *xs, order='lex')
    elim = [sp.factor(g) for g in gb.exprs if not g.has(a, b)]
    print(name, "-> quad vector in span(1,eta) iff:", elim)
