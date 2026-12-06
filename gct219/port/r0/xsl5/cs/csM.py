"""rep0 (00,01|03,04), level forms {pQ,pR,yW} only. Good coordinates: iteratively eliminate variables that occur
linearly with a nonzero CONSTANT coefficient (exact substitution). Then slimgb (noND / ND), liftstd-slimgb certificate
verified in sympy on the reduced system, and proper-subset controls in the same coordinates."""
import pickle, sympy as sp, subprocess, time, sys
from csL import reps
from csL2 import nondeg
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
d = pickle.load(open('csLBc_eqs0.pkl', 'rb'))
groups = {k: list(d[k]) for k in ('pQ', 'pR', 'yW')}
NA, NB = nondeg(reps[0]); z1, z2 = sp.symbols('z1 z2')
pref = lambda s: (0 if str(s)[0] in 'lpq' else 1, str(s))
import os
def allq(): return [e for k in groups for e in groups[k]]
subs, groups, NAr, NBr = pickle.load(open('csM_red.pkl', 'rb'))
clr = lambda e: sp.Poly(e).clear_denoms()[1].as_expr() if not e.is_number else e
groups = {k: [clr(x) for x in groups[k]] for k in groups}; NAr = [clr(x) for x in NAr]; NBr = [clr(x) for x in NBr]
print('loaded reduction:', len(subs), 'eliminated; gens', {k: len(groups[k]) for k in groups}, flush=True)
def ring(gens):
    vs0 = sorted({str(s) for e in gens for s in e.free_symbols}); ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    return vs0, ren, f'ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp;', ','.join(str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in gens)
def run(src, to):
    return subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
def gb(gens, label, to):
    _, _, R, S = ring(gens); t0 = time.time(); o = run(R + f'ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;', to).stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else 'TIMEOUT'); print(label, len(gens), 'gens', r, f'{time.time()-t0:.0f}s', flush=True); return r
ND = [z1*NAr[0] - 1, z2*NBr[0] - 1]
base = allq()
r0 = gb(base, 'reduced {pQ,pR,yW} noND', 300)
r1 = gb(base + ND, 'reduced {pQ,pR,yW} +ND(0,0)', 300) if r0 != 'UNIT' else 'skip'
def cert(gens, label, to):
    vs0, ren, R, S = ring(gens); t0 = time.time()
    pr = run(R + f'ideal J={S}; matrix T; ideal G=liftstd(J,T,"slimgb"); poly g1=G[1]; if(deg(g1)!=0){{quit;}} int k; for(k=1;k<=nrows(T);k++){{print("C"+string(k)+"="+string(T[k,1]/g1));}} quit;', to)
    C = {}
    for ln in pr.stdout.replace('\n', '').split('C')[1:]:
        k, ex = ln.split('=', 1); C[int(k)] = ex
    if len(C) != len(gens): print(label, 'cert TIMEOUT/FAIL', pr.returncode, f'{time.time()-t0:.0f}s', flush=True); return None
    loc = {str(v): v for v in ren.values()}; tot = 0; nz = nt = mx = 0; prod = 0; dg = 0
    for k, e in enumerate(gens):
        c = sp.expand(sp.sympify(C[k+1].replace('^', '**'), locals=loc))
        if c != 0:
            t = len(sp.Add.make_args(c)); nz += 1; nt += t; mx = max(mx, t); prod += t*len(sp.Add.make_args(e)); dg = max(dg, sp.Poly(c).total_degree() if not c.is_number else 0)
        tot += c*e.xreplace(ren)
    ok = sp.expand(tot) == 1
    print(label, 'cert', 'VERIFIED (sympy, exact)' if ok else 'WRONG', f'{nz}/{len(gens)} used, {nt} cofactor terms, max {mx}, products {prod}, max cofactor deg {dg}', f'{time.time()-t0:.0f}s', flush=True)
    pickle.dump((gens, C, vs0), open(f'csM_cert_{label.replace(" ","_")}.pkl', 'wb')); return ok
gens = base if r0 == 'UNIT' else base + ND
if 'UNIT' in (r0, r1): cert(gens, 'pQpRyW' + ('' if r0 == 'UNIT' else '_ND'), 900)
# controls, same coordinates (drop one form group)
for drop in ('yW', 'pR', 'pQ'):
    g = [e for k in groups if k != drop for e in groups[k]] + ([] if r0 == 'UNIT' else ND)
    gb(g, f'control: reduced without {drop}', 240)
