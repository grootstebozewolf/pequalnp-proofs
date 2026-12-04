"""Exact closed forms, general row-0. Phi(R) := sum_{b != c rows} sum_{l != m in R} x_bl x_cm."""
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
Ps = sp.Poly(sp.expand(tot.subs(supp)), s)
co = {m[0]: sp.expand(c) for m, c in zip(Ps.monoms(), Ps.coeffs())}
def Phi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(x[r, j] for r in range(3)) for j in S}
T = sum(cs.values())
per3 = sum(x[0, l]*x[1, m]*x[2, n] for l in S for m in S for n in S if len({l,m,n})==3)
PhiS = Phi(S)
sig = sum(r0)
cand = {
 3: 24*(sig + T),
 2: 6*sig*T + 6*sum(r0[j]*(T - cs[j]) for j in S) + 3*PhiS,
 1: 2*sig*PhiS + 2*sum(r0[j]*Phi([k for k in S if k != j]) for j in S) + 2*per3,
 0: (r0[0] + r0[1])*per3,
}
for d in (3, 2, 1, 0):
    print("s^", d, "candidate match:", sp.expand(co.get(d, 0) - cand[d]) == 0)
# alternative s2: 6*sum_j r0_j * L_j + ...
for d in (2, 1):
    print("diff s^", d, sp.factor(sp.expand(co.get(d, 0) - cand[d])))
print("PhiS/2:", sp.factor(PhiS/2))
