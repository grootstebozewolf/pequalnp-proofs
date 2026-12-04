"""Exact: quadratic (x-degree 1) part of the G-vector under 3-column support, and its membership in span(1, eta).
Section-free: uses aO = C + sum_j r0_j G_j, and U_eta = (span(1,eta))^perp."""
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
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
T = sum(cs.values())
for j in range(5):
    Q = sp.Poly(Gj[j], *xs, s)
    q1 = sp.expand(sum(c*sp.prod([v**m for v, m in zip(xs + [s], mon)]) for mon, c in zip(Q.monoms(), Q.coeffs()) if sum(mon[:len(xs)]) == 1))
    cand = 24*s**3*(T if j not in S else T - cs[j])
    print(j, "x-degree1 part of G_j == 24 s^3 (T - cs_j[j in S]):", sp.expand(q1 - cand) == 0)
# membership: Q_j = 24 s^3 (T - cs_j) in span(1, eta).  eta normalized eta_0 = 0.
e = sp.symbols('e1:5')
for name, eta in (("eta=(0,1,e2,e3,e4) outside different", [0, 1, e[1], e[2], e[3]]),
                  ("eta=(0,0,1,e3,e4) outside equal", [0, 0, 1, e[2], e[3]])):
    a, b = sp.symbols('a b')
    eqs = [ (T if j not in S else T - cs[j]) - a - b*eta[j] for j in range(5)]
    # eliminate a, b
    gb = sp.groebner(eqs, a, b, *e[1:], *xs, order='lex')
    elim = [g for g in gb.exprs if not g.has(a, b)]
    print(name, "-> elimination:", [sp.factor(g) for g in elim])
for j in range(5):
    Q = sp.Poly(Gj[j], *xs, s)
    q1 = sp.expand(sum(c*sp.prod([v**m for v, m in zip(xs + [s], mon)]) for mon, c in zip(Q.monoms(), Q.coeffs()) if sum(mon[:len(xs)]) == 1))
    print(j, sp.factor(q1))
