"""Check that the numerical formulation accepts the exact dim-6 witness W1."""
import numpy as np, itertools
from numsearch import residuals_of_space
a = [0.3, -0.7, 1.1, 0.2, 0.9, -0.4]
t = np.zeros((4, 5), dtype=complex)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
c = residuals_of_space(t[None])
print("W1 sample coefficients s^0..s^4:", c)
# random points of W1
rng = np.random.default_rng(1)
basis = []
for k in range(6):
    e = np.zeros(6); e[k] = 1
    tt = np.zeros((4, 5))
    tt[0, 0], tt[0, 1], tt[0, 3], tt[0, 4] = e[0], e[1], e[2], -(e[0] + e[1] + e[2])
    tt[0, 2] = -(e[3] + e[4] + e[5]); tt[1, 2], tt[2, 2], tt[3, 2] = e[3], e[4], e[5]
    basis.append(tt)
B = np.array(basis)
Y = rng.standard_normal((20, 6))
T = np.einsum('nk,kij->nij', Y, B)
print("W1 random points max |coef|:", np.abs(residuals_of_space(T)).max())
