"""Exact: conditions for G-vector parts (linear, quadratic, cubic in x) to lie in span(1, eta), 3-column support S={2,3,4}.
Membership test via 3x3 minors of [1 | eta | v]."""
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
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
T = sum(cs.values())
parts = {d: [sp.expand(xpart(Gj[j], d)) for j in range(5)] for d in (1, 2, 3)}
# normalize by powers of s
norm = {1: 6*s**2, 2: 2*s, 3: 1}
V = {d: [sp.expand(parts[d][j]/norm[d]) for j in range(5)] for d in (1, 2, 3)}
for d in (1, 2, 3):
    print("x-degree", d, "G-vector /", norm[d], ":", [sp.factor(v) for v in V[d]])
    for j in S:
        R = [k for k in S if k != j]
        if d == 1: print("    j", j, " == T - cs_j:", sp.expand(V[d][j] - (T - cs[j])) == 0, " outside == T:", sp.expand(V[d][0]-T)==0)
        if d == 2: print("    j", j, " == Phi(S\\j):", sp.expand(V[d][j] - Phi(R)) == 0, " outside == Phi(S):", sp.expand(V[d][0]-Phi(S))==0)
e = sp.symbols('e1:5')
def minors(v, eta):
    M = sp.Matrix(5, 3, lambda i, k: [1, eta[i], v[i]][k])
    out = []
    for rows in itertools.combinations(range(5), 3):
        m = sp.factor(M[list(rows), :].det())
        if m != 0: out.append(m)
    return out
for name, eta in (("outside different eta=(0,1,e2,e3,e4)", [0, 1, e[1], e[2], e[3]]),
                  ("outside equal eta=(0,0,1,e3,e4)", [0, 0, 1, e[2], e[3]])):
    print("=====", name)
    for d in (1, 2, 3):
        ms = minors(V[d], eta)
        # reduce the list: groebner basis of the minors in x and e
        gens = [sp.expand(m) for m in ms]
        gb = sp.groebner(gens, *e[1:], *xs, order='grevlex') if gens else []
        print("  x-degree", d, ": #nonzero minors", len(ms), " GB:", [sp.factor(g) for g in gb.exprs][:8])
