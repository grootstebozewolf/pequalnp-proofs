import sys, re, pickle, sympy as sp, subprocess, time
sys.argv = ['x']; exec(open('csF2.py').read())
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
pats = {'www': 'www', 'wwW': 'wwW', 'wWw': 'wWw', 'Www': 'Www'}
out = {}
for pat in pats:
    for k in range(3):
        t0 = time.time()
        E = sysF(pat, ('e', 's'), k); eqs = [e for v in E.values() for e in v]
        vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
        ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
        P = [w**2+w+1] + [sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0]) for e in eqs]
        src = f"ring R=0,(w{''.join(f',v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(str(p).replace('**','^') for p in P)}; matrix T=lift(I,ideal(1)); int i; int tot; int gt; for(i=1;i<=ncols(I);i++){{ if(T[i,1]!=0){{ tot=tot+size(T[i,1]); gt=gt+size(T[i,1])*size(I[i]); }} }} print(\"TOTAL \"+string(tot)+\" PRODUCTS \"+string(gt)); int n; for(i=1;i<=ncols(I);i++){{ if(T[i,1]!=0){{n++;}} }} print(\"USED \"+string(n)+\" of \"+string(ncols(I))); quit;"
        pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
        print(pat, k, pr.stdout.replace('\n', ' '), f'{time.time()-t0:.0f}s', flush=True)
