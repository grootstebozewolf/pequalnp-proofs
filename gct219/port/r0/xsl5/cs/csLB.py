"""Line-482 layer B: level L (i=0) with U L 0 = U_eta (eta=(0,0,0,1,1)), dim L = 7.
L = rowZ(U_eta) + 4 lifts: bottom = cQ(v0_k) + lam_k*1 (v0 = m1A1+m2A2+n1B1+n2B2, aA coords), row0 = p_k e0 + q_k e3.
Level: cW = pQ = pR = yW = 0 identically in (m,n,mu). Plus layer-A eqs, saturated by N_A, N_B (r{0,1,2}=r{3,4}=3)."""
import sympy as sp, pickle, subprocess, sys, time
from csL import mats, system as sysA, reps, SING
from csL2 import nondeg
from csB import cWf, pQf, pRf, yWf, Ub
m = sp.symbols('m1 m2'); n = sp.symbols('n1 n2'); A4 = list(m) + list(n)
def sysB(ch):
    V, _ = mats(*ch)
    Z = [[V[r][j] - sum(V[r])/3 for j in range(5)] for r in range(3)]
    mu = sp.symbols('mu0:3'); lam = sp.symbols('lam0:4'); P = sp.symbols('p0:4'); Q = sp.symbols('q0:4')
    row0 = [sum(mu[i]*Ub[i][j] for i in range(3)) for j in range(5)]
    row0[0] += sum(A4[i]*P[i] for i in range(4)); row0[3] += sum(A4[i]*Q[i] for i in range(4))
    lt = sum(A4[i]*lam[i] for i in range(4))
    t = [row0] + [[Z[r][j] + lt for j in range(5)] for r in range(3)]
    eqs = set()
    for F in (cWf, pQf, pRf, yWf):
        d = sp.expand(F(t))
        if d != 0:
            for c in sp.Poly(d, *A4, *mu).coeffs():
                c = sp.expand(c)
                if c != 0: eqs.add(c)
    return sorted(eqs, key=sp.default_sort_key)
def run(ch, to, withA=True):
    eA = sysA(ch) if withA else []; eB = sysB(ch); NA, NB = nondeg(ch)
    eqs = eA + eB; allx = eqs + NA + NB
    vs0 = sorted({str(s) for e in allx for s in e.free_symbols})
    ren = {sp.Symbol(nm): sp.Symbol(f'v{i+1}') for i, nm in enumerate(vs0)}
    S = lambda L: ','.join(str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in L)
    sat2 = 'def s1=sat(J,NA); if(typeof(s1)=="list"){{J=s1[1];}}else{{J=s1;}} def s2=sat(J,NB); if(typeof(s2)=="list"){{J=s2[1];}}else{{J=s2;}} J=slimgb(J); '
    src = (f'LIB "elim.lib"; option(redSB); ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp; '
           f'ideal NA={S(NA)}; ideal NB={S(NB)}; ideal J={S(eA)}; J=slimgb(J); ' + sat2.replace('{{','{').replace('}}','}') +
           f'if(size(J)==1 && J[1]==1){{print(1);print(-1);print(1);quit;}} J=J,{S(eB)}; J=slimgb(J); '
           f'if(size(J)==1 && J[1]==1){{print(1);print(-2);print(1);quit;}} ' + sat2.replace('{{','{').replace('}}','}') +
           f'print(size(J)==1 && J[1]==1); print(dim(J)); print(size(J)); quit;')
    t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = (f'UNIT@{o[1]}' if len(o)>1 else 'UNIT') if o and o[0] == '1' else (f'dim {o[1]} ngens {o[2]}' if len(o) > 2 else f'TIMEOUT/FAIL rc={pr.returncode} {pr.stderr[-200:]}')
    print(ch, len(vs0), 'unk', len(eA), '+', len(eB), 'eqs', 'A+B' if withA else 'B-only', r, f'{time.time()-t0:.0f}s', flush=True); return r
if __name__ == '__main__':
    part, k, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); withA = sys.argv[4] == 'A' if len(sys.argv) > 4 else True
    res = {}
    for ch in reps[part::k]: res[ch] = run(ch, to, withA)
    pickle.dump(res, open(f'csLB_res{part}{"" if withA else "B"}.pkl', 'wb'))
