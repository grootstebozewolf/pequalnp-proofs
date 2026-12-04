"""Exact: scalar conditions s^2, s^1, s^0 for 3-column support, using the ACTUAL row-0 part r0 (5 unknowns), not a section."""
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
Ps = sp.Poly(sp.expand(tot.subs(supp)), s)
co = {m[0]: sp.expand(c) for m, c in zip(Ps.monoms(), Ps.coeffs())}
def Phi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
T = sum(cs.values())
per3 = sum(x[0, l]*x[1, m]*x[2, n] for l in S for m in S for n in S if len({l,m,n})==3)
PhiS = Phi(S)
sig = sum(r0)
for d in (3, 2, 1, 0):
    c = co.get(d, 0)
    print("=== s^", d, ":", sp.factor(c))
# candidate closed forms
cand = {
 3: 24*(sig + T),
 2: 6*(sig*T + sum(r0[j]*(T - cs[j]) for j in S)) + 3*PhiS,
 1: 2*(sig*PhiS + sum(r0[j]*Phi([k for k in S if k != j]) for j in S)) + 2*per3,
 0: sig*per3,
}
for d in (3, 2, 1, 0):
    print("s^", d, "candidate match:", sp.expand(co.get(d, 0) - cand[d]) == 0)
