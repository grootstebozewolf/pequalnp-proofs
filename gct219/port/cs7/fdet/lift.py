import sys, time, pickle, re, subprocess, sympy as sp
from model import *
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
pat, k = sys.argv[1], int(sys.argv[2]); order = sys.argv[3] if len(sys.argv) > 3 else None
t0 = time.time(); G = [g for g in coeffgens(pat, k) if g[2] != 0]
vs = [str(v) for v in ([f'e{j}' for j in range(3) if j != k] + [f's{j}' for j in range(3) if j != k] + ['l0', 'l1', 'p0', 'q0', 'p1', 'q1'])]
if order: vs = order.split(',')
P = [w**2 + w + 1] + [g[2] for g in G]
scale = [sp.lcm([sp.fraction(tm)[1] for tm in sp.Add.make_args(p)]) for p in P]
ps = ','.join(str(sp.expand(p*s_)).replace('**', '^') for p, s_ in zip(P, scale))
src = f"ring R=0,(w,{','.join(vs)}),dp; ideal I={ps}; matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
pr = subprocess.run([SING, '-q'], input=src, capture_output=True, text=True)
bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
if not bl: print(pat, k, 'FAIL', pr.returncode, pr.stderr[:300]); sys.exit(1)
raw = {int(bl[i]) - 1: bl[i+1].strip() for i in range(0, len(bl), 2)}; raw = {i: r for i, r in raw.items() if r != '0'}
mlen = max(len(r) for r in raw.values())
if mlen > 300000: print(pat, k, 'too large', mlen); sys.exit(2)
syms = {n: sp.Symbol(n) for n in vs + ['w']}
mult = {i: sp.expand(sp.sympify(r.replace('^', '**'), locals=syms) * scale[i]) for i, r in raw.items()}
ok = sp.expand(sum(mult[i]*P[i] for i in mult) - 1) == 0
prods = sum(len(sp.Add.make_args(mult[i]))*len(sp.Add.make_args(P[i])) for i in mult)
terms = sum(len(sp.Add.make_args(m)) for m in mult.values())
print(pat, k, 'exact', ok, 'gens', len(mult), 'terms', terms, 'products', prods, 'maxgen', max(len(sp.Add.make_args(g[2])) for g in G), f'{time.time()-t0:.0f}s', flush=True)
pickle.dump({'pat': pat, 'k': k, 'G': G, 'mult': {i: str(m) for i, m in mult.items()}, 'ok': ok}, open(f'cert_{pat}{k}.pkl', 'wb'))
