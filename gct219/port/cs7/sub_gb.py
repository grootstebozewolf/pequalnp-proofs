import pickle, sympy as sp, subprocess, time
gens = pickle.load(open('sub_gens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
vs = ['c0','c1','c2','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
P = [sp.expand(sp.fraction(sp.together(g))[0]) for _, g in gens] + [sp.Symbol(f'c{j}')**2 + sp.Symbol(f'c{j}') + 1 for j in range(3)]
ps = ','.join(str(p).replace('**', '^') for p in P)
src = f"ring R=0,({','.join(vs)}),dp; ideal I={ps}; ideal G=slimgb(I); print(dim(G)); int n; int j; for(j=0;j<=2;j++){{ for(n=1;n<=6;n++){{ if(reduce(var(4+j)^n,G)==0){{print(\"x\"+string(j)+\"^\"+string(n)+\" in I\"); break;}} }} }} print(reduce(x0,G)==0); quit;"
t = time.time()
pr = subprocess.run(['timeout', '-k', '5', '700', SING, '-q'], input=src, capture_output=True, text=True)
print(pr.stdout, pr.stderr[:500], 'rc', pr.returncode, f'{time.time()-t:.0f}s')
