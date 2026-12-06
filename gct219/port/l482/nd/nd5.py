"""t488u A, positive-control search: Lean model LN∘M482 (crossl482.leanmodel, hp substituted) on chart ci with a SUBSET of the
4 lift directions kept (aX = 3 + #lifts); Newton/lstsq from random complex starts, then check ND (1-A1-A2 at a non-pivot, same for B)
at the point. A point with residual <1e-13 and ND ok = a consistent L of that dimension in this model (E-grade, numerical).
usage: nd5.py ci zero_vars|- nstarts seed cap_s"""
import sys, os, time, pickle, numpy as np, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); PORT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, PORT + '/l482'); sys.path.insert(0, PORT + '/r0/xsl5/cs')
import crossl482 as X
from csL import reps
ci, zv, ns, seed, cap = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
zero = [] if zv == '-' else [sp.Symbol(v) for v in zv.split(',')]
cache = f'{HERE}/LN_{ci}_{zv.replace(",","")}.pkl'
t0 = time.time()
if os.path.exists(cache): G = pickle.load(open(cache, 'rb'))
else:
    for v in zero: setattr(X, str(v), 0)
    X.M4 = tuple(v for v in X.M4 if v not in zero)
    G = [e for e in X.leanmodel(reps[ci])[1] if e != 0]; pickle.dump(G, open(cache, 'wb'))
tb = time.time() - t0
vs = sorted({s for e in G for s in e.free_symbols}, key=str)
F = sp.lambdify(vs, G, 'numpy'); J = sp.lambdify(vs, sp.Matrix(G).jacobian(vs).tolist(), 'numpy')
(pa, pb, qa, qb) = reps[ci]
def nd(vals):
    d = dict(zip(map(str, vs), vals)); g = lambda n: d.get(n, None)
    out = []
    for nm, pos in (('A', [(r, c) for r in range(3) for c in range(3)]), ('B', [(r, c) for r in range(3) for c in range(3, 5)])):
        piv = [pa, pb] if nm == 'A' else [qa, qb]
        v = []
        for p in pos:
            if p in piv: continue
            if nm == 'A': a, b = g(f'a_{p[0]}{p[1]}'), g(f'b_{p[0]}{p[1]}')
            else: a, b = g(f'c_{p[0]}{p[1]}'), g(f'd_{p[0]}{p[1]}')
            if a is None or b is None: continue   # variable absent from system => free, can be chosen generic
            v.append(abs(1 - a - b))
        out.append(max(v) if v else None)
    return out
rng = np.random.default_rng(seed); best = None; n = 0
for n in range(1, ns + 1):
    x = rng.normal(size=len(vs)) + 1j * rng.normal(size=len(vs))
    for it in range(200):
        f = np.array(F(*x), dtype=complex); r = np.linalg.norm(f)
        if r < 1e-13 or not np.isfinite(r): break
        dx = np.linalg.lstsq(np.array(J(*x), dtype=complex), -f, rcond=None)[0]; x = x + dx
    if best is None or r < best[0]: best = (r, x.copy(), it)
    if r < 1e-12 or time.time() - t0 > cap: break
r, x, it = best
res = nd(x) if r < 1e-9 else None
print(f'chart {ci} lifts-zeroed={zv} vars {len(vs)} eqs {len(G)} build {tb:.0f}s starts {n} best residual {r:.2e} iters {it} ND(A,B max |1-A1-A2| off-pivot)={res} total {time.time()-t0:.0f}s', flush=True)
