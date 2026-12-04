"""Exact: B_j via 2x2 Gram on rows (u,v) of the cs=0 space.  h(p,q) = 2 p0 q0 + p0 q1 + p1 q0 + 2 p1 q1."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], -u[j]-v[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
PsiS = Psi(cols)
B = [sp.expand(PsiS - Psi([k for k in cols if k != j])) for j in cols]
def h(p, q): return 2*p[0]*q[0] + p[0]*q[1] + p[1]*q[0] + 2*p[1]*q[1]
col = [ (u[j], v[j]) for j in cols]
tot = (sum(u), sum(v))
for j in cols:
    cand = h(col[j], col[j]) - h(col[j], tot)
    print(j+2, "B_j == h(c_j,c_j) - h(c_j, rs):", sp.expand(B[j] - cand) == 0)
# also check sum_j B_j = - sum_j h(c_j, rs - c_j)
pairs = list(itertools.combinations(cols, 2))
H = {p: sp.expand(h(col[p[0]], col[p[1]])) for p in pairs}
# solve B_j = - sum_{k != j} h(c_j, c_k) ; express pairwise h in terms of B
Mb = sp.Matrix([[1 if j in p else 0 for p in pairs] for j in cols])
print("incidence matrix\n", Mb, "det", Mb.det())
for j in cols:
    print(j+2, "B_j + sum_{k!=j} h(c_j,c_k) == 0:", sp.expand(B[j] + sum(H[tuple(sorted((j, k)))] for k in cols if k != j)) == 0)
# inverse: h(c_a,c_b) = -(B_a + B_b - B_c)/2
for p in pairs:
    c = [k for k in cols if k not in p][0]
    cand = -(B[p[0]] + B[p[1]] - B[c])/2
    print("h(c_%d,c_%d) == -(B_%d+B_%d-B_%d)/2:" % (p[0]+2, p[1]+2, p[0]+2, p[1]+2, c+2), sp.expand(H[p] - cand) == 0)
p0, p1 = sp.symbols('p0 p1')
print("h(p,p) =", sp.factor(h((p0, p1), (p0, p1))))
Hm = sp.Matrix([[2, 1], [1, 2]])
print("Gram rank", Hm.rank(), "disc", sp.factor(Hm.det()))
