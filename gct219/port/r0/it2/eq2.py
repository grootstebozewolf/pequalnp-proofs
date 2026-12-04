"""Exact: outside-EQUAL eta=(0,0,1,e3,e4). Quadratic G-vector conditions, linear conditions, and scalar s^2.
Columns of block indexed 2,3,4.  L_j = T - cs_j (j in S); L_out = T."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); w = sp.symbols('w2:5')
e3, e4 = sp.symbols('e3 e4')
cols = (0, 1, 2)   # block index -> column index +2
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], w[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(X[r, j] for r in range(3)) for j in cols}
T = sum(cs.values())
PsiS = Psi(cols)
Lvec = [T, T] + [T - cs[j] for j in cols]               # columns 0,1,2,3,4
Qvec = [PsiS, PsiS] + [Psi([k for k in cols if k != j]) for j in cols]
eta = [0, 0, 1, e3, e4]
# direct solution: columns 0,1 have eta 0 => a = vec_0 ; column 2 (block 0) has eta 1 => a + b = vec_2 => b = vec_2 - vec_0
# then for columns 3,4: vec_j = a + b eta_j
def conds(vec):
    a = vec[0]; b = sp.expand(vec[2] - vec[0])
    return [sp.expand(vec[3] - a - b*e3), sp.expand(vec[4] - a - b*e4), sp.expand(vec[1] - a)]
for nm, vec in (("linear", Lvec), ("quadratic", Qvec)):
    print("=====", nm)
    for c in conds(vec):
        print("   ", sp.factor(c))
# interpret: b_lin = L_2 - L_out = -cs_2 ; conditions: L_j - L_out = b_lin * eta_j  i.e. -(cs_j) = -cs_2 * eta_j
for j, ee in ((1, e3), (2, e4)):
    print("linear col", j+2, "cs_j - eta*cs_2 ==0:", sp.expand(cs[j] - ee*cs[0]) == 0)
# quadratic: b_quad = Q_2 - Q_out = Psi(S\2) - Psi(S); condition Q_j - Q_out = b_quad * eta_j
dq = {j: sp.expand(Psi([k for k in cols if k != j]) - PsiS) for j in cols}
for j, ee in ((1, e3), (2, e4)):
    print("quad col", j+2, "  (Psi(S\\j)-Psi(S)) - eta*(Psi(S\\2)-Psi(S)) ==0:", sp.expand(dq[j] - ee*dq[0]) == 0)
# compare with computed conds
cq = conds(Qvec)
print("matches e3-cond:", sp.expand(cq[0] - (dq[1] - e3*dq[0])) == 0, "  matches e4-cond:", sp.expand(cq[1] - (dq[2] - e4*dq[0])) == 0)
cl = conds(Lvec)
for j, ee in ((1, e3), (2, e4)):
    print("linear: cond == cs_j - eta cs_2 ?", sp.expand(cl[j-1] - (cs[j] - ee*cs[0])) == 0, "  == cs_2 - eta cs_j?", sp.expand(cl[j-1] - (cs[0] - ee*cs[j])) == 0)
cl = conds(Lvec)
for i in range(2):
    for j in cols:
        for ee in (e3, e4):
            for sg in (1, -1):
                if sp.expand(cl[i] - sg*(cs[j] - ee*cs[0])) == 0:
                    print("cl", i, "== ", sg, "*(cs_%d - %s cs_2)" % (j+2, ee))
cq = conds(Qvec)
for i, (j, ee) in enumerate(((1, e3), (2, e4))):
    for sg in (1, -1):
        if sp.expand(cq[i] - sg*(dq[j] - ee*dq[0])) == 0:
            print("cq", i, "==", sg, "*((Psi(S\\%d)-Psi(S)) - %s (Psi(S\\2)-Psi(S)))" % (j+2, ee))
