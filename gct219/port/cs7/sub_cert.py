import sympy as sp, re, subprocess, pickle, time, sys
coefgens = pickle.load(open('sub_coefgens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3'); x = sp.symbols('x0:3')
d1, p1, q1 = sp.symbols('d1 p1 q1')
T1v = list(x) + [d1, p1, q1]
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
vs = ['w','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
syms = {n: sp.Symbol(n) for n in vs}
def t1deg(mono_expr):
    return sp.Poly(mono_expr, *T1v).total_degree() if mono_expr.free_symbols & set(T1v) else 0
certs = {}
for pn, cv in pats.items():
    G = [(k, a, sp.expand(Ca.subs(dict(zip(c, cv)))), wts) for k, a, Ca, wts in coefgens]
    G = [g for g in G if g[2] != 0]
    for kc in range(3):
        t0 = time.time()
        Gc = [sp.expand(g[2].subs(x[kc], 1)) for g in G]
        P = [w**2 + w + 1] + Gc
        scale = [sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]) for p in P]
        ps = ','.join(str(sp.expand(p*s)).replace('**', '^') for p, s in zip(P, scale))
        src = f"ring R=0,({','.join(vs)}),dp; ideal I={ps}; matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
        pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
        bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
        if not bl: print(pn, kc, 'FAIL/TIMEOUT', pr.returncode, flush=True); continue
        mult = {int(bl[i]) - 1: sp.expand(sp.sympify(bl[i+1].strip().replace('^', '**'), locals=syms) * scale[int(bl[i]) - 1]) for i in range(0, len(bl), 2)}
        mult = {i: m for i, m in mult.items() if m != 0}
        assert sp.expand(sum(mult[i]*P[i] for i in mult) - 1) == 0
        # homogenise in T1 variables with x_kc
        N = 0
        for i, m in mult.items():
            a = 0 if i == 0 else G[i-1][1]
            for t in sp.Add.make_args(m): N = max(N, a + t1deg(t))
        H = {}
        for i, m in mult.items():
            a = 0 if i == 0 else G[i-1][1]
            H[i] = sp.expand(sum(t * x[kc]**(N - a - t1deg(t)) for t in sp.Add.make_args(m)))
        Ph = [w**2 + w + 1] + [g[2] for g in G]
        ok = sp.expand(sum(H[i]*Ph[i] for i in H) - x[kc]**N) == 0
        terms = sum(len(sp.Add.make_args(H[i])) for i in H)
        print(pn, f'x{kc}', 'N =', N, '| homogenised identity exact:', ok, '| generators used', len(H), '| multiplier terms', terms,
              '| max gen terms', max(len(sp.Add.make_args(Ph[i])) for i in H), f'{time.time()-t0:.0f}s', flush=True)
        certs[(pn, kc)] = (N, [(('wpoly',) if i == 0 else (G[i-1][0], G[i-1][1], G[i-1][3]), str(H[i])) for i in H])
pickle.dump(certs, open('sub_certs.pkl', 'wb'))
