"""Controls for layer B on one chart: drop level forms."""
import cs, csB, sympy as sp, subprocess, time, pickle
key = ('www', 0, (1, 3), (2, 3), (0, 3)); p, k, ca, cb, cc = key
A4 = cs.A4
Aw, Zw = cs.build(p, k, ca, cb, cc)
mu = sp.symbols('mu0:3'); lam = sp.symbols('lam0:4'); P = sp.symbols('p0:4'); Q = sp.symbols('q0:4')
row0 = [sum(mu[i]*csB.Ub[i][j] for i in range(3)) for j in range(5)]
row0[0] += sum(A4[i]*P[i] for i in range(4)); row0[3] += sum(A4[i]*Q[i] for i in range(4))
lt = sum(A4[i]*lam[i] for i in range(4))
t = [row0] + [[Zw[r][j] + lt for j in range(5)] for r in range(3)]
tag = {}
for nm, F in (('cW', csB.cWf), ('pQ', csB.pQf), ('pR', csB.pRf), ('yW', csB.yWf)):
    d = sp.expand(F(t)); tag[nm] = []
    for c in sp.Poly(d, *A4, *mu).coeffs():
        c = sp.expand(sp.rem(sp.Poly(c, cs.w), sp.Poly(cs.w**2+cs.w+1, cs.w)).as_expr())
        if c != 0: tag[nm].append(c)
eqA = cs.system(*key)
pickle.dump((eqA, tag), open('csC_eqs.pkl', 'wb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
def run(eqs, label):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    polys = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
    src = f"ring R=0,(w,{','.join(f'v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(polys)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    t0 = time.time()
    pr = subprocess.run(['timeout', '-k', '5', '600', SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'FAIL/TIMEOUT rc={pr.returncode}')
    print(label, len(eqs), 'eqs', r, f'{time.time()-t0:.0f}s', flush=True)
for drop in ('yW', 'pR', 'pQ', 'cW'):
    run(eqA + [e for nm in tag if nm != drop for e in tag[nm]], f'A + level without {drop}')
run([e for nm in tag for e in tag[nm]], 'level only, NO layer A (gap/U/F dropped)')
