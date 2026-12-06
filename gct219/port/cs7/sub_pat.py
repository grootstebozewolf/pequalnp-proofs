import pickle, sympy as sp, subprocess, time, sys
gens = pickle.load(open('sub_gens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3')
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w)}
vs = ['w','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
for pn, cv in pats.items():
    P = [w**2+w+1] + [sp.expand(sp.fraction(sp.together(g.subs(dict(zip(c, cv)))))[0]) for _, g in gens]
    P = [p for p in P if p != 0]
    ps = ','.join(str(p).replace('**', '^') for p in P)
    src = f"ring R=0,({','.join(vs)}),dp; ideal I={ps}; ideal G=slimgb(I); print(dim(G)); int n; int j; for(j=0;j<=2;j++){{ for(n=1;n<=8;n++){{ if(reduce(var(2+j)^n,G)==0){{print(\"x\"+string(j)+\"^\"+string(n)+\" in I\"); break;}} }} }} quit;"
    t = time.time()
    pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
    print(pn, len(P), 'gens |', pr.stdout.replace('\n', ' | '), 'rc', pr.returncode, f'{time.time()-t:.0f}s', flush=True)
