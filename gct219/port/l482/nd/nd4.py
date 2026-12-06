"""t488u A, exact unit test at degBound D for a cached system: slimgb degBound D; {1} => unit (exact, D-bounded GB element 1 is a valid membership)."""
import sys, pickle, time, subprocess, sympy as sp
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
G = pickle.load(open(sys.argv[1], 'rb')); D = int(sys.argv[2])
vs = sorted({str(s) for e in G for s in e.free_symbols})
src = (f'ring R=0,({",".join(vs)}),dp; ideal J={",".join(str(sp.expand(e)).replace("**","^") for e in G)}; degBound={D}; '
       'ideal G=slimgb(J); print("D '+str(D)+' GB size "+string(ncols(G))+" deg(G[1]) "+string(deg(G[1]))); quit;')
t0 = time.time(); pr = subprocess.run(['timeout','-k','5','--foreground','280',SING,'-q'], input=src, capture_output=True, text=True)
print(sys.argv[1], pr.stdout.strip()[-300:], f'rc={pr.returncode} {time.time()-t0:.1f}s', flush=True)
