"""Family test (exact, sympy): L = U_eta (+) C_S, where C_S = {t : supported on columns S, every column sum 0 and every
row sum 0}.  dim C_S = 3(|S|-1) for |S| >= 2 (corner-minor argument).  Check which (eta, S) give a level space."""
import sympy as sp, itertools
def aO(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4)))
def CS(S):
    S = list(S); c0 = S[0]
    basis = []
    for r in range(3):
        for c in S[1:]:
            M = sp.zeros(4, 5)
            M[r, c] += 1; M[r, c0] -= 1; M[3, c] -= 1; M[3, c0] += 1
            basis.append(M)
    return basis
def Ueta(eta):
    ns = sp.Matrix([[1]*5, list(eta)]).nullspace()
    out = []
    for v in ns:
        M = sp.zeros(4, 5)
        for j in range(5): M[0, j] = v[j]
        out.append(M)
    return out
def analyse(eta, S, label):
    basis = Ueta(eta) + CS(S)
    pars = sp.symbols(f'p0:{len(basis)}')
    t = sum((pars[k] * basis[k] for k in range(len(basis))), sp.zeros(4, 5))
    A = sp.ones(4, 5) + t
    ok = sp.expand(aO(A) - 120) == 0
    Bm = sp.Matrix([[b[r, c] for r in range(4) for c in range(5)] for b in basis])
    dimL = Bm.rank()
    us = []
    for i in range(4):
        others = [r for r in range(4) if r != i]
        us.append(dimL - sp.Matrix([[b[r, c] for r in others for c in range(5)] for b in basis]).rank())
    vals = list(eta); pat = sorted([vals.count(v) for v in set(vals)], reverse=True)
    print(f"{label}: eta={eta} S={S}: level={ok}, dim L={dimL}, u={us}, eta type={tuple(pat)}", flush=True)
for S in [(0,1,2,3,4),(1,2,3,4),(2,3,4),(0,1,2)]:
    for eta, lab in [((0,1,0,0,0),"t41"), ((0,0,0,1,2),"t311"), ((0,0,1,1,2),"t221"), ((0,1,2,3,4),"t5")]:
        analyse(eta, S, lab)
