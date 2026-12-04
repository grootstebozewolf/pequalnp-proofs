"""Numerical probe (evidence only) for general d = 3 + k level spaces L_d = U_eta + span(v_1..v_k), k = d-3.
Extras parametrized: bottom 3x5 parts X_m (15 each), row-0 parts rho_m supported on (ja, jb) (2 each).
Conditions: perm(J + sum s_l u_l + sum c_m v_m) = 120 for all s, c.  Evaluated by sampling + Vandermonde in c's? Use random
linear combinations: evaluate Q at random (s, c) and penalize. Nondegeneracy: bottom parts of extras independent (sum of sq 3x3 minors = 1? scale).
"""
import itertools, sys, os, numpy as np
from scipy.optimize import least_squares
from ubasis import ubasis, eta_symbols
from vecperm import perm_batch
PERMS = list(itertools.permutations(range(5), 4))
def perm_num(A): return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)

def unpack(x, typ, k):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    nl = len(lams)
    lam = x[:nl]
    subs = dict(zip(lams, lam))
    etav = np.array([float(e.subs(subs)) if lams else float(e) for e in eta])
    Uv = [np.array([float(w[j].subs(subs)) if lams else float(w[j]) for j in range(5)]) for w in basis]
    rest = x[nl:]
    V = []
    idx = 0
    for m in range(k):
        X = rest[idx:idx+15].reshape(3, 5); idx += 15
        ab = rest[idx:idx+2]; idx += 2
        v = np.zeros((4, 5)); v[1:] = X
        v[0, ja] = ab[0]; v[0, jb] = ab[1]
        V.append(v)
    return etav, Uv, V, (ja, jb)

def resid(x, typ, k, pts):
    etav, Uv, V, _ = unpack(x, typ, k)
    SV = np.array([p[0] for p in pts]); CV = np.array([p[1] for p in pts])
    T = np.zeros((len(pts), 4, 5))
    for l in range(3):
        T[:, 0, :] += SV[:, l][:, None] * Uv[l][None, :]
    for m in range(k):
        T += CV[:, m][:, None, None] * V[m][None, :, :]
    return perm_batch(T) - 120

def bottom_indep(V):
    k = len(V)
    M = np.array([v[1:].reshape(-1) for v in V])
    s = np.linalg.svd(M, compute_uv=False)
    return s[k-1] if k <= len(s) else 0

SEED_COLUMN = os.environ.get("SEEDCOL", "0") == "1"
def run(typ, k, ntrial=20, seed=0):
    basis, eta, lams, (ja, jb) = ubasis(typ)
    nl = len(lams)
    rng = np.random.default_rng(seed)
    # tensor grid: 2 nodes in each s_l (degree <=1 in s), 5 nodes in each c_m (degree <=4 in c) => unisolvent for the coefficient extraction
    import itertools as _it
    snodes = [-0.6, 0.9]; cnodes = [-1.3, -0.5, 0.2, 0.8, 1.6]
    pts = [(np.array(sv), np.array(cv)) for sv in _it.product(snodes, repeat=3) for cv in _it.product(cnodes, repeat=k)]
    best = None
    n = nl + k*17
    for tr in range(ntrial):
        x0 = rng.normal(size=n)
        if SEED_COLUMN and k >= 2:
            # seed: column-type d=5 part: extras 0,1 bottom on one column, column sum 0; extra 2 random
            x0[:] = 0.1 * x0
            jcol = rng.integers(0, 5)
            x0[nl + 0*17 + 0*5 + jcol] = 1; x0[nl + 0*17 + 1*5 + jcol] = -1
            x0[nl + 1*17 + 0*5 + jcol] = 1; x0[nl + 1*17 + 2*5 + jcol] = -1
            if k >= 3:
                x0[nl + 2*17: nl + 3*17] = rng.normal(size=17)
        def f(x):
            r = resid(x, typ, k, pts)
            _, _, V, _ = unpack(x, typ, k)
            bi = bottom_indep(V)
            return np.concatenate([r, [5*(bi - 0.5)]])
        sol = least_squares(f, x0, xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=1500)
        r = resid(sol.x, typ, k, pts)
        _, _, V, _ = unpack(sol.x, typ, k)
        bi = bottom_indep(V)
        etav, _, _, _ = unpack(sol.x, typ, k)
        vals = sorted(set(np.round(etav, 8)))
        mind = min(abs(vals[i]-vals[j]) for i in range(len(vals)) for j in range(i+1, len(vals)))
        cost = np.linalg.norm(r)
        if bi > 0.2 and mind > 0.05:
            if best is None or cost < best[0]:
                best = (cost, sol.x.copy(), bi, mind)
    return best

if __name__ == "__main__":
    k = int(os.environ.get("K", 3)); ntrial = int(os.environ.get("NTRIAL", 20))
    for typ in sys.argv[1:]:
        b = run(typ, k, ntrial)
        if b is None: print(typ, "k", k, "no admissible candidate")
        else: print(typ, "k", k, "d", 3+k, "best residual", f"{b[0]:.3e}", "bottom sv_min", f"{b[2]:.3f}", "eta mindiff", f"{b[3]:.3f}",
                    "x=", np.array2string(b[1], precision=10, max_line_width=400), flush=True)
