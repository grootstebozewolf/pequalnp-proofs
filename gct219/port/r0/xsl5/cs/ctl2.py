"""Sub-L controls on a chart: L' = rowZ(U_eta) + lifts of a SUBSET of the 4 complement directions (others set to 0).
Level eqs only (no layer A), with / without non-degeneracy (Rabinowitsch NA_i, NB_j). Proper subsets should be NON-unit."""
import sympy as sp, subprocess, sys, time, itertools
from csL import mats, reps, SING
from csL2 import nondeg
from csB import cWf, pQf, pRf, yWf, Ub
m = sp.symbols('m1 m2'); n = sp.symbols('n1 n2'); A4 = list(m) + list(n)
ci, i, j, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
ch = reps[ci]; V, _ = mats(*ch); NA, NB = nondeg(ch); z1, z2 = sp.symbols('z1 z2')
Z = [[V[r][c] - sum(V[r])/3 for c in range(5)] for r in range(3)]
mu = sp.symbols('mu0:3'); lam = sp.symbols('lam0:4'); P = sp.symbols('p0:4'); Q = sp.symbols('q0:4')
def eqs_for(keep):
    sub = {A4[k]: 0 for k in range(4) if k not in keep}
    row0 = [sum(mu[a]*Ub[a][c] for a in range(3)) for c in range(5)]
    row0[0] += sum(A4[k]*P[k] for k in keep); row0[3] += sum(A4[k]*Q[k] for k in keep)
    lt = sum(A4[k]*lam[k] for k in keep)
    t = [row0] + [[sp.expand(Z[r][c].xreplace(sub)) + lt for c in range(5)] for r in range(3)]
    out = set(); gens = [A4[k] for k in keep] + list(mu)
    for F in (cWf, pQf, pRf, yWf):
        d = sp.expand(F(t))
        if d != 0: out |= {sp.expand(c) for c in sp.Poly(d, *gens).coeffs()}
    return sorted(out - {0}, key=sp.default_sort_key)
def gb(eqs, to):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols}); ren = {sp.Symbol(nm): sp.Symbol(f'v{k+1}') for k, nm in enumerate(vs0)}
    S = ','.join(str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in eqs)
    pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=f'ring R=0,({",".join(f"v{k+1}" for k in range(len(vs0)))}),dp; ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;', capture_output=True, text=True)
    o = pr.stdout.split(); return 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT rc={pr.returncode}')
names = ['m1', 'm2', 'n1', 'n2']
keeps = [tuple(int(c) for c in k) for k in sys.argv[5].split(',')]
for keep in keeps:
    e = eqs_for(keep)
    for nd in ([False] if (len(sys.argv) < 7 or sys.argv[6] == 'noND') else [True]):
        t0 = time.time(); r = gb(e + ([z1*NA[i] - 1, z2*NB[j] - 1] if nd else []), to)
        print(ch, 'keep', [names[k] for k in keep], 'ND' if nd else 'noND', len(e), 'eqs', r, f'{time.time()-t0:.0f}s', flush=True)
