"""Does the exact d=5 space L5 = U_eta + K_{j*}, K_{j*} = {rows1..3, column j*, column sum 0}, extend to a level L6 = L5 + span(w)?
Unknowns: w (4x5) modulo L5, lambda.  Numerical probe (evidence) + symbolic system."""
import itertools, numpy as np, sys
import sympy as sp
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm_num(A): return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)

def bases(typ, jstar, lamvals):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    subs = dict(zip(lams, lamvals))
    U = []
    for w in basis:
        M = np.zeros((4, 5))
        M[0] = [float(x.subs(subs)) if lams else float(x) for x in w]
        U.append(M)
    K = []
    for (r1, r2) in ((1, 2), (1, 3)):
        M = np.zeros((4, 5)); M[r1, jstar] = 1; M[r2, jstar] = -1; K.append(M)
    return U, K, eta, lams

if __name__ == "__main__":
    typ = sys.argv[1]; jstar = int(sys.argv[2])
    nl = len(__import__("ubasis").eta_symbols(typ)[1]); U, K, eta, lams = bases(typ, jstar, [0.3]*nl)
    # check L5 level numerically
    rng = np.random.default_rng(0); worst = 0
    for _ in range(10):
        co = rng.normal(size=5)
        t = sum(co[i]*(U+K)[i] for i in range(5))
        worst = max(worst, abs(perm_num(1+t) - 120))
    print(typ, "j*", jstar, "L5 level check:", worst)
