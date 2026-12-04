"""Exact: outside-EQUAL eta=(0,0,1,e3,e4). Eliminate the row-0 quotient coordinate rho between scalar s^2 and s^1,
using sig = -T.  Scalars (general r0, verified scal6.py):
  s2 = 6 r0.L + 6 Psi(S) = 6(a_L sig + b_L rho) + 6 Psi(S)
  s1 =   r0.Q + 2 per3   =   a_Q sig + b_Q rho  + 2 per3
  s0 = r0.C = per3 * (r0_0 + r0_1)
with a_L = L_out = T, b_L = L_2 - T = -cs_2, a_Q = Psi(S), b_Q = Psi(S\\2) - Psi(S)."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); w = sp.symbols('w2:5')
e3, e4, rho = sp.symbols('e3 e4 rho')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], w[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(X[r, j] for r in range(3)) for j in cols}
T = sum(cs.values()); PsiS = Psi(cols)
per3 = sum(sp.prod([X[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
aL, bL = T, -cs[0]
aQ, bQ = PsiS, Psi([1, 2]) - PsiS
sig = -T
s2 = sp.expand(6*(aL*sig + bL*rho) + 6*PsiS)
s1 = sp.expand(aQ*sig + bQ*rho + 2*per3)
print("s2:", sp.factor(s2))
print("s1:", sp.factor(s1))
# eliminate rho: bQ * s2/6 - bL * s1
elim = sp.expand(bQ*s2/6 - bL*s1)
print("eliminant b_Q*s2/6 - b_L*s1:", sp.factor(elim))
# under linear conditions cs3 = e3 cs2, cs4 = e4 cs2
subs_lin = {w[1]: e3*(u[0]+v[0]+w[0]) - u[1] - v[1], w[2]: e4*(u[0]+v[0]+w[0]) - u[2] - v[2]}
print("eliminant under linear conds:", sp.factor(sp.expand(elim.subs(subs_lin))))
# under per3 = 0
print("eliminant under linear conds and per3=0:", sp.factor(sp.expand(elim.subs(subs_lin).subs({}))))
