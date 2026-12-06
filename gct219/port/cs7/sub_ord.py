import sympy as sp, re, subprocess, pickle, time
coefgens = pickle.load(open('sub_coefgens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3'); x = sp.symbols('x0:3'); y = sp.symbols('y0:3')
S = {n: sp.Symbol(n) for n in ['x1','x2','y1','y2','d1','d2','p1','q1','p2','q2','sx1','sx2','lam']}
for label, sub2, order in [
    ('old order, k-coords', {}, ['x1','x2','d1','d2','p1','p2','q1','q2','y1','y2']),
    ('vs-coords (y = -sx/3 + ..)', {y[1]: -S['sx1']/3 + sp.Rational(1,3), y[2]: -S['sx2']/3 + sp.Rational(1,3)}, ['x1','x2','d1','d2','p1','p2','q1','q2','sx1','sx2'])]:
    t0 = time.time()
    sub = {c[0]: w, c[1]: w, c[2]: w, x[0]: 1, y[0]: 0}
    G = [sp.expand(Ca.subs(sub).subs(sub2)) for k, a, Ca, wts in coefgens]
    G = [g for g in G if g != 0]
    P = [w**2 + w + 1] + G
    scale = [sp.lcm([sp.fraction(t)[1] for t in sp.Add.make_args(p)]) for p in P]
    ps = ','.join(str(sp.expand(p*s)).replace('**', '^') for p, s in zip(P, scale))
    src = f"ring R=0,(w,{','.join(order)}),dp; option(redSB); ideal I={ps}; matrix T=lift(I,ideal(1)); int i; int n; for(i=1;i<=ncols(I);i++){{ if(T[i,1]!=0){{n++; print(string(i)+\":\"+string(size(T[i,1]))+\":\"+string(deg(T[i,1])));}} }} quit;"
    pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
    lines = pr.stdout.split()
    print(label, '| used', len(lines), '| (gen:terms:deg)', lines, f'{time.time()-t0:.0f}s', flush=True)
