"""Numerical probe (evidence only): does a d=4 level extension L_4 = U_eta + span(v) exist for each eta type?
Unknowns: lambda (free eta params), alpha, beta (sigma = alpha + beta eta), a (rho_ja = a, rho_jb = -sum sigma - a),
y_{r,j} r=1,2 (X[3,j] = sigma_j - X[1,j]-X[2,j]).  Nondegeneracy: ||X|| = 1 (bottom part nonzero).
eta genericity: |diff of distinct eta values| >= delta. Least squares on the remaining conditions."""
import itertools, sys, os, numpy as np
from scipy.optimize import least_squares
import sympy as sp
from ubasis import ubasis
PERMS3 = list(itertools.permutations(range(4), 3))
TYPES = ["(3,1,1)", "(2,2,1)", "(2,1,1,1)", "(1,1,1,1,1)"]

def make(typ):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    f_eta = sp.lambdify(lams, eta, "numpy")
    f_basis = sp.lambdify(lams, basis, "numpy")
    return f_eta, f_basis, len(lams), (ja, jb)

def per_del(B, j):
    cols = [k for k in range(5) if k != j]
    M = B[:, cols]
    return sum(np.prod([M[r, e[r]] for r in range(3)]) for e in PERMS3)

def residuals(x, typ, info, delta=0.2):
    f_eta, f_basis, nl, (ja, jb) = info
    lam = x[:nl]; al, be, a = x[nl:nl+3]; Y = x[nl+3:].reshape(2, 5)
    eta = np.array(f_eta(*lam), dtype=float) if nl else np.array(f_eta(), dtype=float)
    basis = np.array(f_basis(*lam), dtype=float) if nl else np.array(f_basis(), dtype=float)
    sig = al + be*eta
    X = np.zeros((3, 5)); X[0] = Y[0]; X[1] = Y[1]; X[2] = sig - Y[0] - Y[1]
    rho = np.zeros(5); rho[ja] = a; rho[jb] = -sig.sum() - a
    # Q(c) along direction v, with u = sum s_l basis_l : evaluate at several s and c and interpolate
    res = []
    ss = [np.zeros(3)] + [np.eye(3)[l] for l in range(3)]
    for sv in ss:
        u = sum(sv[l]*basis[l] for l in range(3))
        vals = []
        cs = [0.37, 0.81, 1.29, 1.77, 2.23]
        for cc in cs:
            B = np.ones((3, 5)) + cc*X
            A0 = 1 + u + cc*rho
            pv = sum(A0[j]*per_del(B, j) for j in range(5))
            vals.append(pv - 120)
        # polynomial in c of degree <=4: coefficients via Vandermonde on 5 points
        V = np.vander(cs, 5, increasing=True)
        co = np.linalg.solve(V, vals)
        res.extend(co[1:])   # coefficients of c^1..c^4
    return np.array(res), X

def run(typ, ntrial=int(os.environ.get("NTRIAL", 60)), seed=0):
    info = make(typ)
    nl = info[2]
    rng = np.random.default_rng(seed)
    best = None
    for tr in range(ntrial):
        x0 = rng.normal(size=nl + 3 + 10)
        def f(x):
            r, X = residuals(x, typ, info)
            nrm = np.linalg.norm(X)
            pen = [10*(nrm - 1)]
            return np.concatenate([r, pen])
        sol = least_squares(f, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
        r, X = residuals(sol.x, typ, info)
        # genericity of eta
        lam = sol.x[:nl]
        eta = np.array(info[0](*lam), dtype=float) if nl else np.array(info[0](), dtype=float)
        vals = sorted(set(np.round(eta, 9)))
        mind = min(abs(vals[i]-vals[j]) for i in range(len(vals)) for j in range(i+1, len(vals))) if len(vals) > 1 else 0
        cost = np.linalg.norm(r)
        if mind > 0.05 and np.linalg.norm(X) > 0.5:
            if best is None or cost < best[0]:
                best = (cost, sol.x.copy(), mind)
    return best

if __name__ == "__main__":
    for typ in (sys.argv[1:] or TYPES):
        b = run(typ)
        if b is None:
            print(typ, "no candidate with generic eta found")
        else:
            print(typ, "best residual", f"{b[0]:.3e}", " eta min diff", f"{b[2]:.3f}", " x =", np.array2string(b[1], precision=17, max_line_width=300))
