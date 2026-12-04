"""Exact: symmetric matrices of the 3 quadratic conditions B_j = Psi(S)-Psi(S\\j) on the cs=0 space (coords u = row0 of block, v = row1 of block; row2 = -u-v).
Pencil det(sum lam_j A_j)."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5')
vars6 = list(u) + list(v)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], -u[j]-v[j]][r])
cols = (0, 1, 2)
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
B = [sp.expand(PsiS - Psi([k for k in cols if k != j])) for j in cols]
def symmat(q):
    P = sp.Poly(q, *vars6)
    n = len(vars6); M = sp.zeros(n)
    for mon, c in zip(P.monoms(), P.coeffs()):
        idx = [i for i in range(n) for _ in range(mon[i])]
        if len(idx) == 2:
            a, b = idx
            if a == b: M[a, b] += c
            else: M[a, b] += c/2; M[b, a] += c/2
    return M
As = [symmat(b) for b in B]
for j, A in enumerate(As):
    print("A", j+2, "rank", A.rank()); sp.pprint(A)
l = sp.symbols('l0:3')
pencil = sum((l[j]*As[j] for j in range(3)), sp.zeros(6))
dp = sp.factor(pencil.det())
print("det pencil:", dp)
def is_square(Q, vs):
    Q = sp.expand(Q)
    if Q == 0: return True, 0
    fac = sp.factor(Q)
    # square iff all exponents in factorization even (over QQ up to constant)
    fl = sp.factor_list(Q)
    const, fs = fl
    ok = all(e % 2 == 0 for _, e in fs) and sp.sqrt(const)**2 == const
    return ok, fl
res = []
for a, b in itertools.combinations(range(3), 2):
    for s_ in (1, -1):
        Q = sp.expand(B[a] + s_*B[b])
        ok, fl = is_square(Q, vars6)
        res.append((a, b, s_, ok))
        if ok: print("square: B", a+2, "+" if s_ == 1 else "-", "B", b+2, ":", sp.factor(Q))
print(res)
# sum of all three
print("sum all:", sp.factor(sp.expand(sum(B))))
for a, b in itertools.combinations(range(3), 2):
    for s_ in (1, -1):
        Q = sp.expand(B[a] + s_*B[b])
        M = symmat(Q)
        print(a+2, b+2, s_, "rank", M.rank(), "factor:", sp.factor(Q))
U = sum(u); V = sum(v)
for j in cols:
    cand = (2*u[j] + v[j])*(u[j] - U) + (u[j] + 2*v[j])*(v[j] - V)
    print(j+2, "B_j == (2u_j+v_j)(u_j-U) + (u_j+2v_j)(v_j-V):", sp.expand(B[j] - cand) == 0)
# omega = u + zeta v ; check product form with cube root: B_j = Re/combination?
z = sp.symbols('z')
for j in cols:
    w = u[j] + z*v[j]; W = U + z*V
    # (2u+v)(u-U) + (u+2v)(v-V) =? 2*Re( conj? ) try coefficient: expand (u + z v)(u - U + ...)
# solve alpha,beta: B_j = alpha*(u_j + z v_j)( (u_j-U) + z' (v_j - V))
al, be = sp.symbols('al be')
for j in cols[:1]:
    expr = sp.expand(al*(u[j] + z*v[j])*((u[j]-U) + be*(v[j]-V)) - B[j])
    P = sp.Poly(expr, *vars6)
    sols = sp.solve(P.coeffs(), [al, be, z], dict=True)
    print("product solutions:", sols)
# Model: w_j = u_j + omega v_j, omega^2+omega+1=0.  Check 2 B_j =? wbar_j (w_j - W) + w_j (wbar_j - Wbar) i.e. 2 Re( conj(w_j)(w_j - W) )
# B_j = (2u_j+v_j)(u_j-U)+(u_j+2v_j)(v_j-V).
# Note 2u+v = w + wbar + ... let w = u + om v, wb = u + om^2 v: w + wb = 2u - v. not.
# try: N(w) = u^2 - uv + v^2 ?
om = sp.symbols('om')
for j in cols[:1]:
    wj = u[j] + om*v[j]; W = U + om*V
    wbj = u[j] + om**2*v[j]; Wb = U + om**2*V
    cand = sp.expand((wj*wbj - (wj*Wb + wbj*W)/1 ))
    # reduce om^2 = -om-1
    cand = sp.expand(sp.rem(sp.Poly(cand, om), sp.Poly(om**2+om+1, om)).as_expr())
    print("cand:", sp.factor(cand))
    print("B:", sp.factor(B[j]))
