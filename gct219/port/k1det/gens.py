import pickle, time, sympy as sp
from model import *
t=time.time(); C = {}
for pat in PATS:
    for k in (1, 2, 3):
        C[(pat, k)] = coeffs(pat, k)
    print(pat, [sum(1 for v in C[(pat,k)].values() if v != 0) for k in (1,2,3)], f'{time.time()-t:.0f}s', flush=True)
pickle.dump(C, open('coeffs.pkl', 'wb'))
