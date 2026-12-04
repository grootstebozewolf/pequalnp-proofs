"""Exact: full row-0 dependence of aO(s + t). aO(s+t) - 120 s^4 = C(x) + sum_j r0_j G_j(x), G_j = per(s + x without column j).
Homogeneous parts (deg 2,3,4 in the x-entries; s fills) and their membership in span(1, eta) for x supported on S={2,3,4}."""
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
def part(expr, degs):
    Q = sp.Poly(sp.expand(expr.subs(supp)), *xs, s)
    return sp.expand(sum(c*sp.prod([v**m for v, m in zip(xs + [s], mon)]) for mon, c in zip(Q.monoms(), Q.coeffs()) if sum(mon[:len(xs)]) in degs))
# split tot = C + sum r0_j Gj  (linear in r0)
C0 = P.coeff_monomial(1)
Gj = {j: P.coeff_monomial(r0[j]) for j in range(5)}
assert sp.expand(tot - C0 - sum(r0[j]*Gj[j] for j in range(5))) == 0
for d in (1, 2, 3, 4):
    print("=== homogeneous degree", d, "in x (support S={2,3,4})")
    print("  C part:", sp.factor(part(C0, [d])))
    for j in range(5):
        print(f"  G_{j} part:", sp.factor(part(Gj[j], [d - 1])))
