import sympy as sp, re, subprocess, pickle, time, sys
coefgens = pickle.load(open('sub_coefgens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3'); x = sp.symbols('x0:3'); y = sp.symbols('y0:3')
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
wp = sp.Poly(w**2 + w + 1, w)
for pn, cv in pats.items():
    for kc in range(3):
        t0 = time.time()
        sub = dict(zip(c, cv)); sub[x[kc]] = 1; sub[y[kc]] = 0
        G = []
        for k, a, Ca, wts in coefgens:
            g = sp.expand(Ca.subs(sub))
            g = sp.expand(sp.rem(sp.Poly(g, w), wp).as_expr()) if g != 0 else g
            if g != 0: G.append(g)
        rest = [f'x{j}' for j in range(3) if j != kc] + ['d1', 'd2', 'p1', 'p2', 'q1', 'q2'] + [f'y{j}' for j in range(3) if j != kc]
        P = [w**2 + w + 1] + G
        scale = [sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]) for p in P]
        ps = ','.join(str(sp.expand(p*s)).replace('**', '^') for p, s in zip(P, scale))
        src = f"ring R=0,(w,{','.join(rest)}),dp; option(redSB); ideal I={ps}; matrix T=lift(I,ideal(1)); int i; int tot; for(i=1;i<=ncols(I);i++){{ if(T[i,1]!=0){{ tot=tot+size(T[i,1]); print(string(i)+\":\"+string(size(T[i,1]))+\":\"+string(deg(T[i,1])));}} }} print(\"TOTAL \"+string(tot)); quit;"
        pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
        lines = pr.stdout.split()
        print(pn, kc, '| used', len(lines) - 2, '|', ' '.join(lines[-2:]), '| max', max((l for l in lines if ':' in l), key=lambda s: int(s.split(':')[1]), default=None), f'{time.time()-t0:.0f}s', flush=True)
