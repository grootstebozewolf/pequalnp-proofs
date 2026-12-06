import pickle, sympy as sp, subprocess, time, re
gens = pickle.load(open('sub_gens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3')
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
vs = ['w','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
syms = {n: sp.Symbol(n) for n in vs}
out = {}
for pn, cv in pats.items():
    G = [(k, sp.expand(g.subs(dict(zip(c, cv))))) for k, g in gens]
    G = [(k, g) for k, g in G if g != 0]
    P = [w**2+w+1] + [g for _, g in G]
    ps = ','.join(str(sp.expand(p*sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]))).replace('**', '^') for p in P)
    scale = [sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]) for p in P]
    n = 3 if pn == 'www' else 1
    for j in range(3):
        t = time.time()
        src = f"ring R=0,({','.join(vs)}),dp; ideal I={ps}; matrix T=lift(I,ideal(x{j}^{n})); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
        pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
        bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
        if not bl: print(pn, j, 'FAIL', pr.returncode, pr.stdout[:200]); continue
        coef = {int(bl[i]) - 1: sp.sympify(bl[i+1].strip().replace('^', '**'), locals=syms) * scale[int(bl[i]) - 1] for i in range(0, len(bl), 2)}
        tot = sp.expand(sum(coef[i]*P[i] for i in coef))
        used = [i for i in coef if coef[i] != 0]
        print(pn, f'x{j}^{n}', 'check', sp.expand(tot - sp.Symbol(f'x{j}')**n) == 0, '| used', len(used), [(('wpoly',) if i == 0 else G[i-1][0], len(sp.Add.make_args(P[i])), len(sp.Add.make_args(sp.expand(coef[i])))) for i in used], f'{time.time()-t:.0f}s', flush=True)
        out[(pn, j)] = (n, [(('wpoly',) if i == 0 else G[i-1][0], str(coef[i])) for i in used])
pickle.dump(out, open('sub_lift.pkl', 'wb'))
