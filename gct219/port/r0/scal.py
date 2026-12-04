"""Scalar conditions in tau: r0 = (-T - tau) e_0 + tau e_1  (mod U_eta).  Coefficient vectors L_j = T - cs_j,
Q_j (s^1), C_j = Gx_j (s^0).  Output scalar conditions as linear forms in tau."""
import sympy as sp, itertools, pickle
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
r0 = sp.symbols('rr0:5')
A = sp.zeros(4, 5)
for j in range(5): A[0, j] = r0[j]
for rr in range(3):
    for j in range(5): A[rr + 1, j] = x[rr, j]
s = sp.symbols('s')
As = A + s*sp.ones(4,5)
perms = sp.expand(sum(sp.prod([As[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4)))
Ps = sp.Poly(sp.expand(perms - 120*s**4), s)
co = {m[0]: sp.expand(c) for m, c in zip(Ps.monoms(), Ps.coeffs())}
tau = sp.symbols('tau')
cs = [sum(x[r,j] for r in range(3)) for j in range(5)]
T = sum(cs)
sub = {r0[0]: -T - tau, r0[1]: tau, r0[2]: 0, r0[3]: 0, r0[4]: 0}
out = {}
for d in (2, 1, 0):
    v = sp.expand(co[d].subs(sub))
    P = sp.Poly(v, tau)
    out[d] = v
    print("=== s^", d, " degree in tau:", P.degree())
    for m, c in zip(P.monoms(), P.coeffs()):
        print("   tau^", m[0], ":", sp.factor(c))
pickle.dump(out, open('scal.pkl','wb'))
