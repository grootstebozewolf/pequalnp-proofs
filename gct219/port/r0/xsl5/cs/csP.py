"""Line 482 vs P7sub. Part 1: is 'no SubLevel pair' (aV(.,0) = 0 on A) consistent with layer A + rank-3 (sat)? per chart.
Part 2: exact rational non-degenerate layer-A point (rational => Fourier hyp l of P7sub fails)."""
import sympy as sp, subprocess, time, random, itertools
from csL import mats, system, reps, SING, Ppos, Qpos
from csL2 import nondeg
def sing(src, to):
    return subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True).stdout.split()
def ser(L, ren): return ','.join(str(sp.Poly(sp.expand(e.xreplace(ren))).clear_denoms()[1].as_expr()).replace('**', '^') for e in L)
t00 = time.time()
for ch in reps:
    eA = system(ch); NA, NB = nondeg(ch); _, (A1, A2, B1, B2) = mats(*ch)
    aV0 = [sum(A1[(r, 0)] for r in range(3)), sum(A2[(r, 0)] for r in range(3))]
    aV0 = [x for x in aV0 if sp.sympify(x).free_symbols or x != 0]
    vs0 = sorted({str(s) for e in eA + NA + NB + aV0 for s in sp.sympify(e).free_symbols}); ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    const_bad = any(sp.sympify(x).is_number and x != 0 for x in [sum(A1[(r, 0)] for r in range(3)), sum(A2[(r, 0)] for r in range(3))])
    extra = ser(aV0, ren) if aV0 else '0'
    src = (f'LIB "elim.lib"; ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp; ideal I={ser(eA, ren)}; ideal NA={ser(NA, ren)}; ideal NB={ser(NB, ren)}; '
           f'I=slimgb(I+ideal({extra})); if(size(I)==1 && I[1]==1){{print(1);print(-1);quit;}} '
           f'def s1=sat(I,NA); ideal J; if(typeof(s1)=="list"){{J=s1[1];}}else{{J=s1;}} def s2=sat(J,NB); if(typeof(s2)=="list"){{J=s2[1];}}else{{J=s2;}} J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;')
    t0 = time.time(); o = sing(src, 90)
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else 'T')
    print('P1', ch, 'no-pair (aV(.,0)=0 on A) + layerA + rank3:', 'IMPOSSIBLE (aV pivot const)' if const_bad else r, f'{time.time()-t0:.0f}s', flush=True)
print('P1 done', f'{time.time()-t00:.0f}s', flush=True)
# Part 2: rational point on a dim-4 chart (rep6 (00,10|03,04)) by specialising free vars
random.seed(1)
for ci in (6, 12, 8):
    ch = reps[ci]; eA = system(ch); NA, NB = nondeg(ch)
    V = sorted({s for e in eA for s in e.free_symbols}, key=str)
    for trial in range(40):
        if time.time() - t00 > 1500: break
        fix = random.sample(V, len(V) - 4); sub = {v: sp.Integer(random.randint(-2, 2)) for v in fix}
        ee = [x for x in {sp.expand(e.xreplace(sub)) for e in eA} if x != 0]
        if any(x.is_number for x in ee): continue
        free = sorted({s for e in ee for s in e.free_symbols}, key=str)
        try: sols = sp.solve(ee, free, dict=True)
        except Exception: continue
        for s in sols:
            pt = {**sub, **s}
            if len({x for v in pt.values() for x in sp.sympify(v).free_symbols}) : continue
            pt.update({v: 0 for v in V if v not in pt})
            if not all(sp.sympify(v).is_rational for v in pt.values()): continue
            ok = all(sp.simplify(e.xreplace(pt)) == 0 for e in eA)
            nda = any(x.xreplace(pt) != 0 for x in NA); ndb = any(x.xreplace(pt) != 0 for x in NB)
            if ok and nda and ndb:
                _, (A1, A2, B1, B2) = mats(*ch)
                av = [sum(A1[(r, 0)] for r in range(3)).xreplace(pt), sum(A2[(r, 0)] for r in range(3)).xreplace(pt)]
                print('P2 WITNESS', ch, 'trial', trial, {str(k): v for k, v in pt.items()}, 'aV(A1,0), aV(A2,0) =', av, flush=True); raise SystemExit
    print('P2 no rational point found on', ch, flush=True)
