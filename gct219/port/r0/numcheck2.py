"""Does the W1 witness lie in the pivot chart PIV=(2,7,12) of the numerical parametrization?  Is it a zero of res?"""
import numpy as np
from numsearch import Model
a = np.eye(6)
basis = []
for k in range(6):
    e = a[k]; tt = np.zeros((4, 5))
    tt[0, 0], tt[0, 1], tt[0, 3], tt[0, 4] = e[0], e[1], e[2], -(e[0] + e[1] + e[2])
    tt[0, 2] = -(e[3] + e[4] + e[5]); tt[1, 2], tt[2, 2], tt[3, 2] = e[3], e[4], e[5]
    basis.append(tt)
B = np.array(basis).astype(complex)
U = [b[0] for b in B if np.allclose(b[1:], 0)]
print("dim U (row0-supported) =", len(U))
Xm = np.array([b[1:].ravel() for b in B])
print("rank of X =", np.linalg.matrix_rank(Xm))
piv = [2, 7, 12]
print("rank of X on pivot coords", piv, "=", np.linalg.matrix_rank(Xm[:, piv]))
# basis of X in the chart: row-reduce Xm with pivot columns
Xr = Xm[np.linalg.matrix_rank(Xm[:, piv]) and [i for i in range(6) if np.linalg.matrix_rank(Xm[:i+1, piv]) > np.linalg.matrix_rank(Xm[:i, piv])][:3]]
P = Xr[:, piv]
Xn = np.linalg.solve(P, Xr)      # normalized so pivot coords = I
m = Model([0,0,1,0,0], 3, piv=piv)
M = Xn[:, m.free]
# row-0 parts for these X basis vectors: find coefficients in L
# L basis B; rows1..3 components
rows123 = np.array([b[1:].ravel() for b in B]).T     # 15 x 6
coef, *_ = np.linalg.lstsq(rows123, Xn.T, rcond=None)  # 6 x 3
Lrep = np.einsum('kc,kij->cij', coef, B)              # 3 x 4 x 5
print("rows1..3 match:", np.allclose(Lrep[:, 1:].reshape(3, 15), Xn))
# express row0 of Lrep as (-T - tau) e0 + tau e1 + U
row0 = Lrep[:, 0, :]   # 3 x 5
T = Lrep[:, 1:].sum(axis=(1, 2))
# eta = (0,0,0,0,1): U = {sum w =0, w_4 = 0}, basis e.g.
Ub = m.U
# solve row0 + T e0 + tau e1? r0 = (-T - tau) e0 + tau e1 + u => row0 + T e0 = tau (e1 - e0) + u
lhs = row0 + T[:, None] * np.eye(5)[m.ja]
A = np.hstack([(np.eye(5)[m.jb] - np.eye(5)[m.ja])[:, None], Ub.T])   # 5 x 4
sol, res_, *_ = np.linalg.lstsq(A, lhs.T, rcond=None)
print("section fit residuals:", np.linalg.norm(A @ sol - lhs.T, axis=0))
tau = sol[0]
z = np.concatenate([M.ravel(), tau])
zr = np.concatenate([z.real, z.imag])
rng = np.random.default_rng(3)
Y = rng.standard_normal((40, 3)) + 1j*rng.standard_normal((40, 3))
Zu = rng.standard_normal((40, 3)) + 1j*rng.standard_normal((40, 3))
print("res rms at witness:", np.sqrt(np.mean(m.res(zr, Y, Zu)**2)))
X2, rho2 = m.unpack(zr)
print("X match:", np.allclose(X2, Xn), " rho:", rho2, " tau:", tau)
# check points: basis vectors
for k in range(3):
    Yk = np.zeros((1, 3)); Yk[0, k] = 1
    tt = m.points(X2, rho2, Yk, np.zeros((1, 3)))[0]
    diff = tt - Lrep[k]
    # difference should be in U (row 0)
    print(k, "rows1..3 diff", np.abs(diff[1:]).max(), " row0 diff", np.round(diff[0], 6))
