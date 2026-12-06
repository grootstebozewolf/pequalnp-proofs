"""Split a hard line-482 layer-B chart: replace sat by Rabinowitsch sub-charts z1*NA_i=1, z2*NB_j=1."""
import sympy as sp, pickle, subprocess, sys, time, os
from csL import system as sysA, reps, SING
from csL2 import nondeg
from csLB import sysB
ci, to, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]   # mode: AB or B
ch = reps[ci]; cf = f'csLBs_eqs{ci}.pkl'
if os.path.exists(cf): eA, eB = pickle.load(open(cf, 'rb'))
else: eA, eB = sysA(ch), sysB(ch); pickle.dump((eA, eB), open(cf, 'wb'))
NA, NB = nondeg(ch); z1, z2 = sp.symbols('z1 z2')
eqs = (eA if mode == 'AB' else []) + eB
res = {}
def solve(extra, to):
    allx = eqs + extra
    vs0 = sorted({str(s) for e in allx for s in e.free_symbols})
    ren = {sp.Symbol(nm): sp.Symbol(f'v{k+1}') for k, nm in enumerate(vs0)}
    S = ','.join(str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in allx)
    src = f'ring R=0,({",".join(f"v{k+1}" for k in range(len(vs0)))}),dp; ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;'
    pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    return 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT rc={pr.returncode}')
for i, a in enumerate(NA):
    done = []
    for j, b in enumerate(NB):
        t0 = time.time(); r = solve([z1*a - 1, z2*b - 1], to); res[(i, j)] = r
        print(ch, mode, 'NA', i, a, 'NB', j, b, r, f'{time.time()-t0:.0f}s', flush=True)
        if r == 'UNIT': done.append(j)
    for j, b in enumerate(NB):
        if res[(i, j)] != 'UNIT':
            ex = [NB[l] for l in done]
            t0 = time.time(); r = solve([z1*a - 1, z2*b - 1] + ex, 3*to); res[(i, j, 'd')] = r
            print(ch, mode, 'NA', i, 'NB', j, 'disjoint(+NB', done, '=0)', r, f'{time.time()-t0:.0f}s', flush=True)
pickle.dump(res, open(f'csLBs_res{ci}{mode}.pkl', 'wb'))
