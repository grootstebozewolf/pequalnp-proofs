import numpy as np
from numsearch import residuals_of_space
a = np.eye(6); basis = []
for k in range(6):
    e = a[k]; tt = np.zeros((4, 5))
    tt[0, 0], tt[0, 1], tt[0, 3], tt[0, 4] = e[0], e[1], e[2], -(e[0] + e[1] + e[2])
    tt[0, 2] = -(e[3] + e[4] + e[5]); tt[1, 2], tt[2, 2], tt[3, 2] = e[3], e[4], e[5]
    basis.append(tt)
B = np.array(basis).astype(complex)
d = np.zeros((4, 5), dtype=complex); d[0] = [-2/3, -1/3, 1, 0, 0]
# is d in L? solve
Bm = B.reshape(6, 20).T
sol, *_ = np.linalg.lstsq(Bm, d.ravel(), rcond=None)
print("d in L?", np.allclose(Bm @ sol, d.ravel()))
for c in (0.0, 1.0):
    tt = B[3] + c * d   # B[3] column-type element
    print("coef for B3 +", c, "d:", np.round(residuals_of_space(tt[None])[0, :4], 8))
