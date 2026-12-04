"""Family test 2 (exact): L = U_eta (+) D(Y), D(y) = matrix with row 0 = y, rows 1,2,3 = -y  (all column sums 0).
Y subset {y : sum y = 0}, dim Y = 4 gives dim L = 7 if the sum is direct.  eta symbolic."""
import sympy as sp, itertools
e2, e3, e4 = sp.symbols('e2 e3 e4')
def aO(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4)))
def run(eta, Yb, label):
    basis = []
    ns = sp.Matrix([[1]*5, list(eta)]).nullspace()
    for v in ns:
        M = sp.zeros(4, 5)
        for j in range(5): M[0, j] = v[j]
        basis.append(M)
    for y in Yb:
        M = sp.zeros(4, 5)
        for j in range(5):
            M[0, j] = y[j]
            for r in (1, 2, 3): M[r, j] = -y[j]
        basis.append(M)
    pars = sp.symbols(f'p0:{len(basis)}')
    t = sum((pars[k] * basis[k] for k in range(len(basis))), sp.zeros(4, 5))
    F = sp.expand(aO(sp.ones(4, 5) + t) - 120)
    Bm = sp.Matrix([[b[r, c] for r in range(4) for c in range(5)] for b in basis])
    dimL = Bm.rank()
    us = []
    for i in range(4):
        others = [r for r in range(4) if r != i]
        us.append(dimL - sp.Matrix([[b[r, c] for r in others for c in range(5)] for b in basis]).rank())
    print(label, "level:", F == 0, "dim L:", dimL, "u:", us)
    if F != 0:
        P = sp.Poly(F, *pars)
        print("   residual terms:", len(P.terms()), " eta-conditions:", sp.factor(F))
# Y = all sum-zero vectors
yb = []
for k in range(1, 5):
    y = [0]*5; y[0] = -1; y[k] = 1; yb.append(y)
for eta, lab in [((0,1,0,0,0),"t41"), ((0,0,0,1,2),"t311"), ((0,0,1,1,2),"t221"), ((0,1,e2,e3,e4),"generic")]:
    run(eta, yb, lab)
