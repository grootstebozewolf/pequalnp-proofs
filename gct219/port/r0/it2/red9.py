"""Exact: radical decomposition of the ideal of the 3 quadratic conditions B_j in the cs=0 space, plus per3."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5')
vars6 = list(u) + list(v)
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], -u[j]-v[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
B = [sp.expand(PsiS - Psi([k for k in cols if k != j])) for j in cols]
per = sum(sp.prod([X[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
try:
    from sympy.polys.polytools import groebner
    dec = sp.radical  # placeholder
except Exception as ex:
    print(ex)
I = sp.groebner(B, *vars6, order='grevlex')
print("GB:", [sp.factor(g) for g in I.exprs])
# try Singular? not installed. Use sympy minimal decomposition via factorisation of GB? do saturation by hand:
# check components: h(c_a,c_b)=0 pairwise
def h(p, q): return 2*p[0]*q[0] + p[0]*q[1] + p[1]*q[0] + 2*p[1]*q[1]
col = [(u[j], v[j]) for j in cols]
Hp = [sp.expand(h(col[a], col[b])) for a, b in itertools.combinations(cols, 2)]
IH = sp.groebner(Hp, *vars6, order='grevlex')
print("same ideal as pairwise h:", all(I.reduce(g)[1] == 0 for g in Hp) and all(IH.reduce(g)[1] == 0 for g in B))
om = sp.symbols('om')
def red(e): return sp.expand(sp.rem(sp.Poly(sp.expand(e), om), sp.Poly(om**2+om+1, om)).as_expr())
def h(p, q): return 2*p[0]*q[0] + p[0]*q[1] + p[1]*q[0] + 2*p[1]*q[1]
# isotropic lines: u = lam v. h((lam,1),(lam,1)) = 2 lam^2 + 2 lam + 2 = 2(lam^2+lam+1)
print("isotropic slopes:", sp.factor(h((om, 1), (om, 1))), sp.factor(red(h((om, 1), (om, 1)))))
# cross pairing of the two isotropic lines
print("h(L_om, L_om2):", red(h((om, 1), (om**2, 1))))
# components: C_sigma = {each column on L_sigma}: linear equations u_j - om v_j = 0 for j=2,3,4
for (nm, lam) in (("om", om), ("om2", om**2)):
    gens = [u[j] - lam*v[j] for j in cols]
    ok = all(red(sp.expand(b.subs({u[j]: lam*v[j] for j in cols}))) == 0 for b in B)
    print("all columns on L_%s => B=0:" % nm, ok)
# dimension count: each component is linear of dim 3 (one free v per column)
