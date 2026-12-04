"""Exact: outside-EQUAL eta=(0,0,1,e3,e4): scalar conditions in terms of the two quotient coordinates of row-0:
sig = sum r0  and  rho = eta . r0.   (U_eta = {sig = 0, rho = 0}.)
Scalar (verified scal6.py): s3: 24(sig+T); s2: 6 r0.L + 6 Psi(S); s1: r0.Q + 2 per3; s0: r0.C,  C = per3 * 1_{S^c}."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); w = sp.symbols('w2:5')
r0 = sp.symbols('rr0:5'); e3, e4 = sp.symbols('e3 e4')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], w[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(X[r, j] for r in range(3)) for j in cols}
T = sum(cs.values()); PsiS = Psi(cols)
per3 = sum(sp.prod([X[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
L = [T, T] + [T - cs[j] for j in cols]
Q = [PsiS, PsiS] + [Psi([k for k in cols if k != j]) for j in cols]
eta = [0, 0, 1, e3, e4]
sig = sum(r0); rho = sum(r0[j]*eta[j] for j in range(5))
# r0.L = a*sig + b*rho when L in span(1,eta): a = L_0 (cols 0,1 have eta 0), b = L_2 - L_0
def coef(vec):
    return vec[0], sp.expand(vec[2] - vec[0])
for nm, vec in (("L", L), ("Q", Q)):
    a, b = coef(vec)
    ok = all(sp.expand(vec[j] - a - b*eta[j]) == 0 for j in range(5))
    print(nm, "in span(1,eta) identically?", ok, " a =", sp.factor(a), " b =", sp.factor(b))
# impose linear conditions cs3 = e3 cs2, cs4 = e4 cs2
sub = {cs[1]: e3*cs[0], cs[2]: e4*cs[0]}
aL, bL = coef(L); aQ, bQ = coef(Q)
print("a_L =", sp.factor(aL), " b_L =", sp.factor(bL))
# substitute linear conditions: w3 = e3 cs2 - u3 - v3 etc. Use cs2 symbol.
c2 = sp.symbols('c2')
subs_lin = {w[1]: e3*(u[0]+v[0]+w[0]) - u[1] - v[1], w[2]: e4*(u[0]+v[0]+w[0]) - u[2] - v[2]}
for nm, vec in (("L", L), ("Q", Q)):
    a, b = coef(vec)
    print(nm, "under linear conds: a =", sp.factor(sp.expand(a.subs(subs_lin))), " b =", sp.factor(sp.expand(b.subs(subs_lin))))
print("----")
for nm, vec in (("L", L), ("Q", Q)):
    a, b = coef(vec)
    print(nm, "under linear conds: a =", sp.factor(sp.expand(a.subs(subs_lin))))
    print(nm, "under linear conds: b =", sp.factor(sp.expand(b.subs(subs_lin))))
print("---- checks")
aQ, bQ = coef(Q)
print("a_Q == Psi(S):", sp.expand(aQ - PsiS) == 0)
print("b_Q == Psi(S\\2) - Psi(S):", sp.expand(bQ - (Psi([1, 2]) - PsiS)) == 0)
# quadratic membership conditions: (Psi(S\j) - Psi(S)) = eta_j (Psi(S\2) - Psi(S))
for j, ee in ((1, e3), (2, e4)):
    print("quad cond col", j+2, ":", sp.factor(sp.expand((Psi([k for k in cols if k != j]) - PsiS) - ee*(Psi([1, 2]) - PsiS))))
