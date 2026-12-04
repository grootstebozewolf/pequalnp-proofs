"""Exact: B_j in complex product form using omega, a primitive cube root of unity (omega^2 + omega + 1 = 0).
w_r = x_{r,2} + omega x_{r,3} + omega^2 x_{r,4}?  Try: for columns, z_j = u_j + omega v_j (rows 0,1) ..."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); om = sp.symbols('om')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], -u[j]-v[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
B = [sp.expand(PsiS - Psi([k for k in cols if k != j])) for j in cols]
def red(e): return sp.expand(sp.rem(sp.Poly(sp.expand(e), om), sp.Poly(om**2+om+1, om)).as_expr())
U = sum(u); V = sum(v)
# z_j = u_j + om v_j ; z_j' = u_j + om^2 v_j
for j in cols:
    zj = u[j] + om*v[j]; zcj = u[j] + om**2*v[j]
    Z = U + om*V; Zc = U + om**2*V
    # candidate: z_j*(z_j - Z)? includes squares. B has no? B_j = (2u+v)(u-U)+(u+2v)(v-V)
    for name, cand in {
        "zj*zcj - (zj*Zc + zcj*Z)/2": zj*zcj - (zj*Zc + zcj*Z)/2,
        "zj*(zcj - Zc) + zcj*(zj - Z)": zj*(zcj - Zc) + zcj*(zj - Z),
        "-(zj*(Zc - zcj) + zcj*(Z - zj))/2": -(zj*(Zc - zcj) + zcj*(Z - zj))/2,
    }.items():
        if red(cand - B[j]) == 0:
            print(j+2, "B_j ==", name)
j = 0
zj = u[j] + om*v[j]; zcj = u[j] + om**2*v[j]
Z = U + om*V; Zc = U + om**2*V
print("zj*(zj - Z):", sp.factor(red(zj*(zj - Z))))
print("zj*zcj:", sp.factor(red(zj*zcj)))
print("Re-type zj*(zcj - Zc):", sp.factor(red(zj*(zcj - Zc))))
print("B:", sp.factor(B[j]))
# Hermitian-like: (zj - Z) * zcj ?
print("(zj-Z)*zcj:", sp.factor(red((zj - Z)*zcj)))
a_, b_ = sp.symbols('a_ b_')
cand = a_*zj*(zj - Z) + b_*zcj*(zcj - Zc)
diff = sp.expand(red(cand - B[j]))
P = sp.Poly(diff, *list(u)+list(v))
eqs = []
for c in P.coeffs():
    pc = sp.Poly(c, om)
    eqs += pc.coeffs()
print(sp.solve(eqs, [a_, b_], dict=True))
