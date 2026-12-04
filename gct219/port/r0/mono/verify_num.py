"""Independent check of numerical general d-candidates: decode extras, fresh random samples of level residual,
dim L, u_0, eta genericity."""
import itertools, sys, re, numpy as np
from numgen import unpack
PERMS = list(itertools.permutations(range(5), 4))
def perm_num(A): return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)
fn, typ, k = sys.argv[1], sys.argv[2], int(sys.argv[3])
txt = open(fn).read().replace("\n", " ")
m = re.search(r"x= \[(.*)\]", txt)
x = np.array([float(t) for t in m.group(1).split()])
etav, Uv, V, (ja, jb) = unpack(x, typ, k)
np.set_printoptions(precision=6, suppress=True, linewidth=200)
print(typ, "k", k, "eta", etav)
for i, v in enumerate(V):
    print(f" v{i+1} =\n", v)
rng = np.random.default_rng(123)
worst = 0; scale = 0
for _ in range(200):
    sv = rng.normal(size=3); cv = rng.normal(size=k)
    t = np.zeros((4, 5)); t[0] += sum(sv[l]*Uv[l] for l in range(3))
    for mm in range(k): t += cv[mm]*V[mm]
    val = perm_num(1 + t) - 120
    worst = max(worst, abs(val))
print("fresh-sample max |perm-120|:", worst)
allb = [np.concatenate([u, np.zeros(15)]) for u in Uv] + [v.reshape(-1) for v in V]
M = np.array(allb)
print("dim L =", np.linalg.matrix_rank(M, tol=1e-7))
bot = np.array([v[1:].reshape(-1) for v in V])
print("bottom rank of extras =", np.linalg.matrix_rank(bot, tol=1e-7), " => u_0 =", np.linalg.matrix_rank(M, tol=1e-7) - np.linalg.matrix_rank(bot, tol=1e-7))
