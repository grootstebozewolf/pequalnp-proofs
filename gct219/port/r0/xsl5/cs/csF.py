"""Sub-L test: level forms on rowZ(U_eta) + lifts of a SUBSET of {e, vs, g, f} only (any subspace of a level L is level-null).
Gap data free (no layer A, no chart on g, f unless used): e = Fourier cols 0..2 with x(e)_0 = 1, cols 3,4 of aA zero;
vs = Fourier cols 0..2 with x(vs)_0 = 0, aA cols 3,4 all 1.  Pattern www and wwW."""
import cs, csB, sympy as sp, subprocess, time, sys, itertools
w = cs.w; A4 = cs.A4
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
def gb(eqs, label, to=300):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    P = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
    src = f"ring R=0,(w{''.join(f',v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(P)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    t0 = time.time(); pr = subprocess.run(['timeout', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT/FAIL rc={pr.returncode}')
    print(label, len(eqs), 'eqs,', len(vs0), 'unknowns:', r, f'{time.time()-t0:.0f}s', flush=True)
def sysF(pat, which):
    cj = [w if pat[j] == 'w' else -1-w for j in range(3)]
    vecs = []
    for n in which:
        x = [sp.Integer(1) if n == 'e' else sp.Integer(0)] + [sp.Symbol(f'{n}x{j}') for j in (1, 2)]
        h = sp.Integer(0) if n == 'e' else sp.Integer(1)
        A = [[([1, cj[j], -1-cj[j]][r]*x[j] if j < 3 else h) for j in range(5)] for r in range(3)]
        vecs.append(A)
    a = A4[:len(which)]
    Acomb = [[sum(a[i]*vecs[i][r][j] for i in range(len(which))) for j in range(5)] for r in range(3)]
    Z = [[Acomb[r][j] - sum(Acomb[r])/3 for j in range(5)] for r in range(3)]
    mu = sp.symbols('mu0:3'); lam = sp.symbols(f'lam0:{len(which)}'); P = sp.symbols(f'p0:{len(which)}'); Q = sp.symbols(f'q0:{len(which)}')
    row0 = [sum(mu[i]*csB.Ub[i][j] for i in range(3)) for j in range(5)]
    row0[0] += sum(a[i]*P[i] for i in range(len(which))); row0[3] += sum(a[i]*Q[i] for i in range(len(which)))
    lt = sum(a[i]*lam[i] for i in range(len(which)))
    t = [row0] + [[Z[r][j] + lt for j in range(5)] for r in range(3)]
    eqs = {}
    for nm, F in (('cW', csB.cWf), ('pQ', csB.pQf), ('pR', csB.pRf), ('yW', csB.yWf)):
        d = sp.expand(F(t)); eqs[nm] = []
        for c in sp.Poly(d, *a, *mu).coeffs():
            c = sp.expand(sp.rem(sp.Poly(c, w), sp.Poly(w**2+w+1, w)).as_expr())
            if c != 0: eqs[nm].append(c)
    return eqs
for pat in ('www', 'wwW'):
    for which in (('e', 's'), ('s',), ('e',)):
        E = sysF(pat, which)
        gb([e for v in E.values() for e in v], f'{pat} lifts {which}: all level forms')
        if which == ('e', 's'):
            gb(E['cW'] + E['pQ'], f'{pat} lifts {which}: cW + pQ only')
            gb(E['pQ'], f'{pat} lifts {which}: pQ only')
