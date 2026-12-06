"""t488u A, point test: if the system specialised at a point of some coordinates is not (1), a complex solution of the
full system exists (non-unit certificate = the specialisation + a GB != {1}). Specialise all A/B entries (a_,b_,c_,d_)
at random small integers, keep lam/p/q free, full slimgb (Singular timeout 60 s each).
usage: nd2.py ci zero_vars tag ntries seed"""
import sys, os, time, random, pickle, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/l482'); sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
import crossl482 as X
from csL import reps
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci, zv, tag, nt, seed = int(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
zero = [] if zv == '-' else [sp.Symbol(v) for v in zv.split(',')]
cache = f'nd/LN_{ci}_{zv.replace(",","")}.pkl'
if os.path.exists(cache): gens = pickle.load(open(cache, 'rb'))
else:
    for v in zero: setattr(X, str(v), 0)
    X.M4 = tuple(v for v in X.M4 if v not in zero)
    gens = [e for e in X.leanmodel(reps[ci])[1] if e != 0]; pickle.dump(gens, open(cache, 'wb'))
geo = sorted({s for e in gens for s in e.free_symbols if str(s)[0] in 'abcd'}, key=str)
rnd = random.Random(seed)
print(f'chart {ci} zero={zv} gens={len(gens)} geo-vars={len(geo)}', flush=True)
for t in range(nt):
    pt = {s: rnd.randint(-5, 5) for s in geo}
    G = [sp.expand(e.subs(pt)) for e in gens]; G = [e for e in G if e != 0]
    if any(e.is_number for e in G): print(f'try {t}: constant generator -> (1) at this point'); continue
    vs = sorted({str(s) for e in G for s in e.free_symbols})
    src = (f'ring R=0,({",".join(vs)}),dp; ideal J={",".join(str(e).replace("**","^") for e in G)}; '
           'ideal G=slimgb(J); print("GB size "+string(ncols(G))+" deg(G[1]) "+string(deg(G[1]))+" dim "+string(dim(G))); quit;')
    t0 = time.time(); pr = subprocess.run(['timeout', '-k', '5', '--foreground', '60', SING, '-q'], input=src, capture_output=True, text=True)
    out = pr.stdout.strip().splitlines()[-1] if pr.stdout.strip() else ''
    print(f'try {t}: vars {len(vs)} {out} rc={pr.returncode} {time.time()-t0:.1f}s', flush=True)
    if 'deg(G[1]) 0' not in out and pr.returncode == 0:
        pickle.dump((pt, G), open(f'nd/witness_{tag}.pkl', 'wb')); print('NON-UNIT witness saved', {str(k): v for k, v in pt.items()}); break
