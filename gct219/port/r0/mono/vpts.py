import itertools, sys, re, numpy as np
from numgen import unpack, resid
fn, typ, k = sys.argv[1], sys.argv[2], int(sys.argv[3])
txt = open(fn).read().replace("\n"," ")
x = np.array([float(t) for t in re.search(r"x= \[(.*)\]", txt).group(1).split()])
rng = np.random.default_rng(0)
pts = [(rng.normal(size=3), rng.normal(size=k)) for _ in range(12 + 6*k)]
print("optimizer-points residual:", np.linalg.norm(resid(x, typ, k, pts)))
rng2 = np.random.default_rng(123)
pts2 = [(rng2.normal(size=3), rng2.normal(size=k)) for _ in range(60)]
r2 = resid(x, typ, k, pts2)
print("fresh residual norm:", np.linalg.norm(r2), "max", np.abs(r2).max())
# scale test: evaluate at small coefficients
pts3 = [(0.1*rng2.normal(size=3), 0.1*rng2.normal(size=k)) for _ in range(60)]
r3 = resid(x, typ, k, pts3)
print("small-coeff residual max:", np.abs(r3).max())
