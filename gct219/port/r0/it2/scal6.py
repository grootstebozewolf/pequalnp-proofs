"""Exact closed forms, general row-0. L_j = T (j outside S), T - cs_j (j in S); Q_j = Phi(S) (j outside), Phi(S\\j) (j in S); C_j = per3 (j outside), 0 (j in S)."""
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
Lj = {j: (T if j not in S else T - cs[j]) for j in range(5)}
Qj = {j: (PhiS if j not in S else Phi([k for k in S if k != j])) for j in range(5)}
Cj = {j: (per3 if j not in S else 0) for j in range(5)}
# C-part x-degree 2 = 3 PhiS ? x-degree 3 = 2 per3 ?
cand = {
 3: 24*(sig + T),
 2: 6*sum(r0[j]*Lj[j] for j in range(5)) + 3*PhiS,
 1: sum(r0[j]*Qj[j] for j in range(5)) + 2*per3,
 0: sum(r0[j]*Cj[j] for j in range(5)),
}
for d in (3, 2, 1, 0):
    print("s^", d, "candidate match:", sp.expand(co.get(d, 0) - cand[d]) == 0)
print(sp.factor(sp.expand(co[1] - cand[1])))
