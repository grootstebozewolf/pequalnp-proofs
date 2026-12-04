"""Exact check: scalar conditions s^2, s^1 for 3-column support, both section placements, in lam = tau + T (lam = tau if jb outside S)."""
import sympy as sp, itertools
s, tau, lam = sp.symbols('s tau lam')
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
S = (2, 3, 4)
T = sum(x[r, j] for r in range(3) for j in S)
cs = {j: sum(x[r, j] for r in range(3)) for j in range(5)}
def Phi(R): return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in R for m in R if l != m)
D = sum(x[0, l]*x[1, m]*x[2, n] for l in S for m in S for n in S if len({l,m,n})==3)
PhiS = Phi(S)
def setup(ja, jb):
    r0 = [0]*5
    r0[ja] += -T - tau; r0[jb] += tau
    A = sp.zeros(4, 5)
    for j in range(5): A[0, j] = r0[j]
    for rr in range(3):
        for j in S: A[rr + 1, j] = x[rr, j]
    As = A + s*sp.ones(4, 5)
    tot = sum(sp.prod([As[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4))
    P = sp.Poly(sp.expand(tot - 120*s**4), s)
    return {m[0]: sp.expand(c) for m, c in zip(P.monoms(), P.coeffs())}
z = lambda e: sp.expand(e) == 0
for ja, jb, shift in ((0, 1, 0), (0, 2, T)):
    co = setup(ja, jb); shift = T
    # lam = tau + shift
    c2 = sp.expand(co[2].subs(tau, lam - shift)); c1 = sp.expand(co[1].subs(tau, lam - shift)); c0 = sp.expand(co[0].subs(tau, lam - shift))
    per3 = sp.expand(sum(x[0, l]*x[1, m]*x[2, n] for l in S for m in S for n in S if len({l,m,n})==3))
    if (ja, jb) == (0, 2):
        k = jb; Sk = [j for j in S if j != k]
        e2 = -6*cs[k]*lam - 6*(T**2 - PhiS)
        e1 = -2*(PhiS - Phi(Sk))*lam + 2*(D - T*PhiS)
    else:
        e2 = 3*(PhiS - 2*T**2)
        e1 = 2*D - T*PhiS
    e0 = -per3*(lam)
    print("section", (ja, jb), "s2:", z(c2 - e2), " s1:", z(c1 - e1), " s0:", z(c0 - e0))
# quadratic part vectors
for ja, jb in ((0, 1), (0, 2)):
    co = setup(ja, jb)
    c2 = sp.expand(co[2].subs(tau, lam - T)); c1 = sp.expand(co[1].subs(tau, lam - T)); c0 = sp.expand(co[0].subs(tau, lam - T))
    for d, c in ((2, c2), (1, c1), (0, c0)):
        P = sp.Poly(c, lam)
        print("section", (ja, jb), "s^", d, [(m[0], sp.factor(cc)) for m, cc in zip(P.monoms(), P.coeffs()) if d != 1 or True][:3] if d != 1 else "cubic-ish")
