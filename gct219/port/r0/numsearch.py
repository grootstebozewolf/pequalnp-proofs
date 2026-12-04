"""Numerical probe (EVIDENCE ONLY, not proof): search for level spaces L = U_eta (+) graph_rho(X),
dim X = dX (dim L = 3 + dX), with prescribed eta.  Formulation via s-expansion of aO(s + t):
  s^3: sum r0 + T(x) = 0               -> section r0 = (-T - tau) e_0 + tau e_1  (mod U_eta)
  s^2, s^1, s^0: vanish
  plus: for w in U_eta, w . (coefficient vectors) = 0  (automatic if vectors in span(1, eta)).
Gauge for X: rows of  X = [I_{dX} | M]  in a fixed coordinate ordering of C^{3x5}.
usage: python numsearch.py <eta comma> <dX> <restarts>"""
import numpy as np, itertools, sys
from scipy.optimize import least_squares
INJ = list(itertools.permutations(range(5), 4))
def aO_s(t, s):
    # t: N x 4 x 5 ; returns aO(s + t) for each
    A = s + t
    tot = 0
    for e in INJ:
        tot = tot + A[:, 0, e[0]] * A[:, 1, e[1]] * A[:, 2, e[2]] * A[:, 3, e[3]]
    return tot
SVALS = np.array([0.0, 1.0, -1.0, 2.0, -2.0])
def residuals_of_space(t):
    # t: N x 4 x 5 sample points of L; returns coefficients of s^3..s^0 of aO(s+t) - 120 s^4 (via interpolation)
    V = np.vander(SVALS, 5, increasing=True)   # columns s^0..s^4
    vals = np.stack([aO_s(t, sv) - 120 * sv**4 for sv in SVALS], axis=1)  # N x 5
    coef = np.linalg.solve(V, vals.T).T   # N x 5 coefficients of s^0..s^4
    return coef
class Model:
    def __init__(self, eta, dX, seed=0, piv=None):
        ea = np.array(eta, dtype=complex)
        self.ja = int(np.argmin(np.abs(ea)))
        self.jb = int(np.argmin(np.abs(ea - 1)))
        assert abs(ea[self.ja]) < 1e-12 and abs(ea[self.jb] - 1) < 1e-12 and self.ja != self.jb
        self.piv = list(range(dX)) if piv is None else list(piv)
        self.free = [c for c in range(15) if c not in self.piv]
        self.eta = np.array(eta, dtype=complex); self.dX = dX
        # U basis
        M = np.array([[1]*5, list(eta)], dtype=complex)
        from scipy.linalg import null_space
        self.U = null_space(M).T   # 3 x 5
        assert self.U.shape[0] == 3
        rng = np.random.default_rng(seed)
        self.rng = rng
    def unpack(self, z):
        dX = self.dX
        # z real -> complex
        n = len(z)//2
        zc = z[:n] + 1j*z[n:]
        M = zc[:dX*(15-dX)].reshape(dX, 15-dX)
        rho = zc[dX*(15-dX):]
        X = np.zeros((dX, 15), dtype=complex)
        X[:, self.piv] = np.eye(dX)
        X[:, self.free] = M
        return X, rho
    def points(self, X, rho, Y, Zu):
        # Y: N x dX, Zu: N x 3
        dX = self.dX
        xv = Y @ X                # N x 15
        t = np.zeros((Y.shape[0], 4, 5), dtype=complex)
        t[:, 1:, :] = xv.reshape(-1, 3, 5)
        T = t[:, 1:, :].sum(axis=(1, 2))
        tau = Y @ rho             # N
        t[:, 0, self.ja] += -T - tau
        t[:, 0, self.jb] += tau
        # add U part
        t[:, 0, :] += Zu @ self.U
        return t
    def res(self, z, Y, Zu):
        X, rho = self.unpack(z)
        t = self.points(X, rho, Y, Zu)
        c = residuals_of_space(t)
        c = c[:, :4]   # s^0..s^3
        return np.concatenate([c.real.ravel(), c.imag.ravel()])
def run(eta, dX, restarts=10, seed=0, piv=None):
    m = Model(eta, dX, seed, piv)
    nunk = dX*(15-dX) + dX
    N = 4*nunk
    best = None
    for rs in range(restarts):
        rng = np.random.default_rng(seed*1000 + rs)
        Y = rng.standard_normal((N, dX)) + 1j*rng.standard_normal((N, dX))
        Zu = rng.standard_normal((N, 3)) + 1j*rng.standard_normal((N, 3))
        z0 = rng.standard_normal(2*nunk) * 0.5
        r = least_squares(m.res, z0, args=(Y, Zu), method="lm", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
        c = float(np.sqrt(np.mean(r.fun**2)))
        # fresh check
        Y2 = rng.standard_normal((60, dX)) + 1j*rng.standard_normal((60, dX))
        Z2 = rng.standard_normal((60, 3)) + 1j*rng.standard_normal((60, 3))
        f2 = m.res(r.x, Y2, Z2)
        c2 = float(np.sqrt(np.mean(f2**2)))
        X, rho = m.unpack(r.x)
        # dimension of L
        pts = []
        for k in range(3):
            tt = np.zeros((4, 5), dtype=complex); tt[0, :] = m.U[k]; pts.append(tt.ravel())
        for k in range(dX):
            Yk = np.zeros((1, dX)); Yk[0, k] = 1
            tt = m.points(X, rho, Yk, np.zeros((1, 3)))
            pts.append(tt.ravel())
        dimL = np.linalg.matrix_rank(np.array(pts), tol=1e-8)
        if best is None or c2 < best[0]:
            best = (c2, c, dimL, r.x)
        print(f"  restart {rs}: fit rms {c:.2e}  fresh rms {c2:.2e}  dim L {dimL}", flush=True)
        if c2 < 1e-10: break
    return best
if __name__ == "__main__":
    eta = [complex(v) for v in sys.argv[1].split(",")]
    dX = int(sys.argv[2]); rs = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    piv = [int(v) for v in sys.argv[4].split(",")] if len(sys.argv) > 4 else None
    b = run(eta, dX, rs, piv=piv)
    print("BEST fresh rms", b[0], "fit", b[1], "dimL", b[2])
    np.save(f"num_eta{sys.argv[1].replace(',','')}_dX{dX}.npy", b[3])
