"""Exact closed form of the rho-eliminant of scalar s^2 and s^1 (outside-EQUAL eta), and reduction under the linear/quadratic vector conditions."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); w = sp.symbols('w2:5')
e3, e4, rho = sp.symbols('e3 e4 rho')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], w[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(X[r, j] for r in range(3)) for j in cols}
T = sum(cs.values()); PsiS = Psi(cols)
per3 = sum(sp.prod([X[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
bL = -cs[0]
bQ = Psi([1, 2]) - PsiS
sig = -T
s2 = sp.expand(6*(T*sig + bL*rho) + 6*PsiS)
s1 = sp.expand(PsiS*sig + bQ*rho + 2*per3)
E = sp.expand(bQ*s2/6 - bL*s1)
# candidate closed form: b_Q (Psi - T^2) - b_L (2 per3 - T Psi)  [rho terms cancel: bQ*bL - bL*bQ]
cand = sp.expand(bQ*(PsiS - T**2) - bL*(2*per3 - T*PsiS))
print("E == b_Q(Psi - T^2) - b_L(2 per3 - T Psi):", sp.expand(E - cand) == 0)
# linear conditions
subs_lin = {w[1]: e3*(u[0]+v[0]+w[0]) - u[1] - v[1], w[2]: e4*(u[0]+v[0]+w[0]) - u[2] - v[2]}
El = sp.expand(E.subs(subs_lin))
# T = cs2 (1 + e3 + e4)
print("T under lin == cs2(1+e3+e4):", sp.expand(T.subs(subs_lin) - cs[0]*(1 + e3 + e4)) == 0)
# b_L = -cs2 ; try to express E in terms of cs2 and bQ
c2 = cs[0]
for name, c in {
  "bQ*(Psi - T^2) + cs2*(2 per3 - T Psi)": bQ*(PsiS - T**2) + c2*(2*per3 - T*PsiS),
}.items():
    print(name, sp.expand(E - c) == 0)
# impose quadratic vector conditions: (Psi(S\j) - Psi(S)) = eta_j (Psi(S\2) - Psi(S)), j=3,4 (block 1,2), on top of linear.
qc = [sp.expand((Psi([k for k in cols if k != j]) - PsiS) - ee*(Psi([1, 2]) - PsiS)) for j, ee in ((1, e3), (2, e4))]
allvars = list(u) + list(v) + list(w)
gb = sp.groebner([sp.expand(g.subs(subs_lin)) for g in qc], *allvars, e3, e4, order='grevlex')
red_E = gb.reduce(El)[1]
print("E reduced mod (linear + quadratic vector conds):", sp.factor(red_E))
# also add per3 = 0
gb2 = sp.groebner([sp.expand(g.subs(subs_lin)) for g in qc] + [sp.expand(per3.subs(subs_lin))], *allvars, e3, e4, order='grevlex')
print("E reduced mod (linear + quadratic + per3):", sp.factor(gb2.reduce(El)[1]))
