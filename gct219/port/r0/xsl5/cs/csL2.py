"""Layer A + non-degeneracy (r{0,1,2}=r{3,4}=3) via saturation."""
import sympy as sp, pickle, subprocess, sys, time
from csL import mats, system, reps, SING, Ppos, Qpos
def nondeg(ch):
    pa, pb, qa, qb = ch; V, (A1, A2, B1, B2) = mats(*ch)
    NA = [1 - A1[p] - A2[p] for p in Ppos if p not in (pa, pb)]
    NB = [1 - B1[p] - B2[p] for p in Qpos if p not in (qa, qb)]
    return NA, NB
def run(ch, to):
    eqs = system(ch); NA, NB = nondeg(ch)
    allx = eqs + NA + NB
    vs0 = sorted({str(s) for e in allx for s in e.free_symbols})
    ren = {sp.Symbol(nm): sp.Symbol(f'v{i+1}') for i, nm in enumerate(vs0)}
    S = lambda L: ','.join(str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in L)
    src = (f'LIB "elim.lib"; option(redSB); ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp; '
           f'ideal I={S(eqs)}; ideal NA={S(NA)}; ideal NB={S(NB)}; '
           f'I=slimgb(I); def s1=sat(I,NA); ideal J; if(typeof(s1)=="list"){{J=s1[1];}}else{{J=s1;}} def s2=sat(J,NB); if(typeof(s2)=="list"){{J=s2[1];}}else{{J=s2;}}  J=slimgb(J); '
           f'print(size(J)==1 && J[1]==1); print(dim(J)); print(size(J)); quit;')
    t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]} ngens {o[2]}' if len(o) > 2 else f'TIMEOUT/FAIL rc={pr.returncode} {pr.stderr[-200:]}')
    print(ch, r, f'{time.time()-t0:.0f}s', flush=True); return r
if __name__ == '__main__':
    part, k, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); res = {}
    for ch in reps[part::k]: res[ch] = run(ch, to)
    pickle.dump(res, open(f'csL2_res{part}.pkl', 'wb'))
