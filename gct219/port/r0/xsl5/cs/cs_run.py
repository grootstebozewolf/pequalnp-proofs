import itertools, pickle, sys, sympy as sp, subprocess
import cs
coords = cs.coords
G = []
for rp in itertools.permutations(range(3)):
    for cp in ({3: 3, 4: 4}, {3: 4, 4: 3}):
        G.append(lambda d, rp=rp, cp=cp: (rp[d[0]], cp[d[1]]))
charts = [(ca, cb, cc) for cc in coords for ca, cb in itertools.combinations([d for d in coords if d != cc], 2)]
seen, reps = set(), []
for ca, cb, cc in charts:
    key = (frozenset([ca, cb]), cc)
    if key in seen: continue
    reps.append((ca, cb, cc))
    for g in G: seen.add((frozenset([g(ca), g(cb)]), g(cc)))
print(len(charts), 'charts ->', len(reps), 'orbit reps', flush=True)
jobs = [('www', 0)] + [('wwW', 0), ('wwW', 2)]
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
part = int(sys.argv[1]); allj = [(p, k, ch) for p, k in jobs for ch in reps]; mine = allj[part::2]
res = {}
for p, k, ch in mine:
    eqs = cs.system(p, k, *ch)
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
    ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
    vs = ['w'] + [f'v{i+1}' for i in range(len(vs0))]
    polys = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
    src = f"ring R=0,({','.join(vs)}),dp; ideal I={','.join(polys)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    pr = subprocess.run(['timeout', '-k', '5', '300', SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    res[(p, k) + ch] = (eqs, 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'FAIL rc={pr.returncode}'))
    print((p, k) + ch, len(vs) - 1, 'unknowns', len(eqs), 'eqs', res[(p, k) + ch][1], flush=True)
pickle.dump(res, open(f'cs_res{part}.pkl', 'wb'))
