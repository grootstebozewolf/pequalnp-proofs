import sys, re, pickle, sympy as sp, subprocess
sys.argv = ['x']; exec(open('csF2.py').read())
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
out = {}
for pat, k in (('www', 0), ('wwW', 0), ('wwW', 2)):
    E = sysF(pat, ('e', 's'), k); eqs = [e for v in E.values() for e in v]
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    P = [w**2+w+1] + [sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0]) for e in eqs]
    src = f"ring R=0,(w{''.join(f',v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(str(p).replace('**','^') for p in P)}; matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
    pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
    bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
    syms = {f'v{i+1}': sp.Symbol(f'v{i+1}') for i in range(len(vs0))}; syms['w'] = w
    coef = {int(bl[i]): sp.sympify(bl[i+1].strip().replace('^', '**'), locals=syms) for i in range(0, len(bl), 2)}
    tot = sp.expand(sum(coef[i+1]*P[i] for i in range(len(P))))
    used = {nm: sum(1 for j, e in enumerate(eqs) if coef[j+2] != 0 and e in E[nm]) for nm in E}
    print(pat, 'k =', k, '| vars', vs0, '| sum T_i f_i =', tot, '| nonzero mult', sum(1 for c in coef.values() if c != 0), 'of', len(P), '| by form', used, '| uses w^2+w+1:', coef[1] != 0, flush=True)
    out[(pat, k)] = (vs0, [str(p) for p in P], {a: str(b) for a, b in coef.items()})
pickle.dump(out, open('csG_certs.pkl', 'wb'))
