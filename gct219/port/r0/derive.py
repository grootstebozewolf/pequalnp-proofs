"""Derive the conditions for L = U_eta (+) graph_r(X) to be a level space, dim L = 3 + dim X.
Columns indexed 0..4, eta = (0, 1, e2, e3, e4).  Rows: row 0 = the U row."""
import itertools, sympy as sp
e2, e3, e4 = sp.symbols('e2 e3 e4')
eta = [sp.Integer(0), sp.Integer(1), e2, e3, e4]
# basis of U_eta: w with sum w = 0, eta.w = 0.  Use parametrization by w2,w3,w4 (if generic) -- solve linear.
w = sp.symbols('w0:5')
sols = sp.solve([sum(w), sum(eta[j]*w[j] for j in range(5))], [w[0], w[1]], dict=True)[0]
Ubasis = []
for k in (2, 3, 4):
    sub = {w[k]: 1}
    sub.update({w[l]: 0 for l in (2, 3, 4) if l != k})
    vec = [sp.simplify(sols[w[0]].subs(sub)), sp.simplify(sols[w[1]].subs(sub))] + [sub[w[2]], sub[w[3]], sub[w[4]]]
    Ubasis.append(vec)
for v in Ubasis: print("U basis:", v)
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
r0 = sp.symbols('r0:5')
A = sp.zeros(4, 5)
for j in range(5): A[0, j] = 1 + r0[j]
for rr in range(3):
    for j in range(5): A[rr + 1, j] = 1 + x[rr, j]
perm = sum(sp.prod([A[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4))
P = sp.expand(perm - 120)
# linear in row 0: P = c0(x) + sum_j r0_j * G_j(x)
c0 = P.subs({r0[j]: 0 for j in range(5)})
Gj = [sp.expand(sp.diff(P, r0[j])) for j in range(5)]
chk = sp.expand(P - c0 - sum(r0[j]*Gj[j] for j in range(5)))
print("linear in r0:", chk == 0)
# pure U part: x = 0
for v in Ubasis:
    val = sp.expand(P.subs({x[rr, j]: 0 for rr in range(3) for j in range(5)}).subs({r0[j]: v[j] for j in range(5)}))
    print("pure U check:", val)
# degree split of G_j
for j in range(5):
    degs = sorted({sum(m) for m in sp.Poly(Gj[j], *list(x)).monoms()})
    print("G_%d degrees" % j, degs)
import pickle
pickle.dump((Gj, c0, Ubasis), open('derive.pkl', 'wb'))
