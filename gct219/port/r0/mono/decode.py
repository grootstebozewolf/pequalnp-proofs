"""Decode numerical solution x -> (lambda, alpha, beta, a, X, rho) and check level exactly-ish."""
import itertools, sys, numpy as np
import sympy as sp
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A): return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)
def decode(x, typ):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    nl = len(lams)
    lam = x[:nl]; al, be, a = x[nl:nl+3]; Y = x[nl+3:].reshape(2, 5)
    subs = dict(zip(lams, lam))
    etav = np.array([float(e.subs(subs)) if lams else float(e) for e in eta])
    Uv = [np.array([float(w[j].subs(subs)) if lams else float(w[j]) for j in range(5)]) for w in basis]
    sig = al + be*etav
    X = np.zeros((3, 5)); X[0] = Y[0]; X[1] = Y[1]; X[2] = sig - Y[0] - Y[1]
    rho = np.zeros(5); rho[ja] = a; rho[jb] = -sig.sum() - a
    v = np.zeros((4, 5)); v[0] = rho; v[1:] = X
    return dict(lam=lam, eta=etav, U=Uv, X=X, rho=rho, v=v, sig=sig)
if __name__ == "__main__":
    typ = sys.argv[1]
    x = np.array([float(t) for t in sys.argv[2].split(",")])
    d = decode(x, typ)
    np.set_printoptions(precision=6, suppress=True)
    print("lambda", d["lam"], "eta", d["eta"])
    print("U basis rows:"); [print("  ", u) for u in d["U"]]
    print("v =\n", d["v"])
    # check level of L_4 = U + span(v): sample
    rng = np.random.default_rng(1)
    worst = 0
    for _ in range(20):
        s = rng.normal(size=3); c = rng.normal()
        t = np.zeros((4, 5)); t[0] = sum(s[l]*d["U"][l] for l in range(3)); t += c*d["v"]
        worst = max(worst, abs(perm(1 + t) - 120))
    print("max |perm - 120| over samples:", worst)
    # dimension and u
    rows = [np.concatenate([[u[j] for j in range(5)], np.zeros(15)]) for u in d["U"]] + [d["v"].reshape(-1)]
    print("dim L_4 =", np.linalg.matrix_rank(np.array(rows), tol=1e-8))
    # u_0 = dim of L ∩ row0-supported
    bottom = d["v"][1:].reshape(-1)
    print("bottom part norm:", np.linalg.norm(bottom), "=> u_0 =", 3 if np.linalg.norm(bottom) > 1e-8 else ">=4")
