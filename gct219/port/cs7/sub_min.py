import pickle, sympy as sp, subprocess, time, sys
gens = pickle.load(open('sub_gens.pkl', 'rb'))
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
w = sp.Symbol('w'); c = sp.symbols('c0:3')
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
vs = ['w','x0','x1','x2','y0','y1','y2','d1','d2','p1','q1','p2','q2']
def test(P, ns):
    ps = ','.join(str(p).replace('**', '^') for p in [w**2+w+1] + P)
    chk = ' && '.join(f'reduce(var({2+j})^{ns[j]},G)==0' for j in range(3))
    src = f"ring R=0,({','.join(vs)}),dp; ideal I={ps}; ideal G=slimgb(I); print({chk}); quit;"
    pr = subprocess.run(['timeout', '-k', '5', '120', SING, '-q'], input=src, capture_output=True, text=True)
    return pr.stdout.strip() == '1'
res = {}
for pn, cv in pats.items():
    G = [(k, sp.expand(sp.fraction(sp.together(g.subs(dict(zip(c, cv)))))[0])) for k, g in gens]
    G = [(k, g) for k, g in G if g != 0]
    ns = (3, 3, 3) if pn == 'www' else (1, 1, 1)
    assert test([g for _, g in G], ns), pn
    G.sort(key=lambda kg: -len(sp.Add.make_args(kg[1])))
    keep = list(G); i = 0
    while i < len(keep):
        trial = keep[:i] + keep[i+1:]
        if test([g for _, g in trial], ns): keep = trial
        else: i += 1
    res[pn] = (ns, keep)
    print(pn, 'kept', len(keep), [(k, len(sp.Add.make_args(g))) for k, g in keep], flush=True)
pickle.dump(res, open('sub_min.pkl', 'wb'))
