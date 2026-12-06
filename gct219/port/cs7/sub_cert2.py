import sympy as sp, re, subprocess, pickle, time, sys
coefgens = pickle.load(open('sub_coefgens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3'); x = sp.symbols('x0:3'); y = sp.symbols('y0:3')
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
allv = ['w','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
certs = {}
only = sys.argv[1:]  # optional filter like www:0
for pn, cv in pats.items():
    for kc in range(3):
        if only and f'{pn}:{kc}' not in only: continue
        t0 = time.time()
        sub = dict(zip(c, cv)); sub[x[kc]] = 1; sub[y[kc]] = 0
        G = [(k, a, sp.expand(Ca.subs(sub)), wts) for k, a, Ca, wts in coefgens]
        G = [g for g in G if g[2] != 0]
        vs = [v for v in allv if v not in (f'x{kc}', f'y{kc}')]
        syms = {n: sp.Symbol(n) for n in vs}
        P = [w**2 + w + 1] + [g[2] for g in G]
        scale = [sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]) for p in P]
        ps = ','.join(str(sp.expand(p*s)).replace('**', '^') for p, s in zip(P, scale))
        src = f"ring R=0,({','.join(vs)}),dp; option(redSB); ideal I={ps}; matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
        pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
        bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
        if not bl: print(pn, kc, 'FAIL/TIMEOUT', pr.returncode, flush=True); continue
        raw = {int(bl[i]) - 1: bl[i+1].strip() for i in range(0, len(bl), 2)}
        raw = {i: r for i, r in raw.items() if r != '0'}
        mlen = max(len(r) for r in raw.values())
        if mlen > 200000: print(pn, kc, 'certificate too large: max multiplier chars', mlen, flush=True); continue
        mult = {i: sp.expand(sp.sympify(r.replace('^', '**'), locals=syms) * scale[i]) for i, r in raw.items()}
        ok = sp.expand(sum(mult[i]*P[i] for i in mult) - 1) == 0
        terms = sum(len(sp.Add.make_args(m)) for m in mult.values())
        deg = max(sp.Poly(m, *[syms[v] for v in vs]).total_degree() for m in mult.values())
        digits = max(len(str(abs(t.as_coeff_Mul()[0]))) for m in mult.values() for t in sp.Add.make_args(m))
        print(pn, f'chart x{kc}=1,y{kc}=0 | exact:', ok, '| gens used', len(mult), '| mult terms', terms, '| mult deg', deg, '| max coeff chars', digits,
              '| used', [('w',) if i == 0 else (G[i-1][0], G[i-1][1]) for i in mult], f'{time.time()-t0:.0f}s', flush=True)
        certs[(pn, kc)] = {i: (('wpoly',) if i == 0 else (G[i-1][0], G[i-1][1], G[i-1][3]), str(mult[i])) for i in mult}
pickle.dump(certs, open('sub_certs2.pkl', 'wb'))
