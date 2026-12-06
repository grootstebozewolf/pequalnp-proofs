"""Model non-degeneracy check (t488u A): Lean model LN∘M482 (crossl482.leanmodel, hp substituted) on chart ci, with some
lift directions removed (lift variable := 0 before taking coefficients, i.e. aX < 7). Full slimgb, no degBound.
usage: nd482.py ci zero_vars(comma or -) tag"""
import sys, time, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/l482'); sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
import crossl482 as X
from csL import reps
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci, zv, tag = int(sys.argv[1]), sys.argv[2], sys.argv[3]
zero = [] if zv == '-' else [sp.Symbol(v) for v in zv.split(',')]
keep = [v for v in X.M4 if v not in zero]
for v in zero: setattr(X, str(v), 0)
X.M4 = tuple(keep)
LA, LN = X.leanmodel(reps[ci])   # coefficients in the remaining lift variables of LN|_{zeroed lifts = 0}
gens = [e for e in LN if e != 0]
vs = sorted({str(s) for e in gens for s in e.free_symbols})
print(f'chart {ci} zero={zv} gens={len(gens)} vars={len(vs)}', flush=True)
src = (f'ring R=0,({",".join(vs)}),dp; ideal J={",".join(str(sp.expand(e)).replace("**","^") for e in gens)}; '
       'ideal G=slimgb(J); print("GB size "+string(ncols(G))+" deg(G[1]) "+string(deg(G[1]))+" dim "+string(dim(G))); quit;')
open(f'nd/nd_{tag}.sing', 'w').write(src)
t0 = time.time(); pr = subprocess.run([SING, '-q'], input=src, capture_output=True, text=True)
print(pr.stdout[-2000:], pr.stderr[-300:], f'rc={pr.returncode} {time.time()-t0:.1f}s', flush=True)
