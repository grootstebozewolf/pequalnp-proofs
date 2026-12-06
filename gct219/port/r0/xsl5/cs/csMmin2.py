"""Low-degree-first minimal UNIT subset of reduced {pQ,pR,yW}+ND(0,0) (rep0); controls = minimal subset minus one gen
(non-unit dim reported = genuine non-trivial control); then liftstd-slimgb cert (sympy-verified)."""
import pickle, sympy as sp, time
src = open('csM.py').read()
exec(src[:src.index("ND = [z1*NAr[0]")]); exec(src[src.index('def cert('):src.index('gens = base if')])
ND = [z1*NAr[0] - 1, z2*NBr[0] - 1]
deg = lambda e: sp.Poly(e).total_degree()
gens = [(k, e) for k in groups for e in groups[k]]
gens.sort(key=lambda t: (-deg(t[1]), -len(sp.Add.make_args(t[1]))))   # try dropping highest degree first
def test(gs, to):
    _, _, R, S = ring(gs); o = run(R + f'ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;', to).stdout.split()
    return 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else 'T')
keep = list(gens); t0 = time.time()
for g in gens:
    trial = [x for x in keep if x is not g]
    if test([e for _, e in trial] + ND, 10) == 'UNIT': keep = trial
print('minimal subset:', len(keep), {k: sum(1 for kk, _ in keep if kk == k) for k in groups}, 'deg', [deg(e) for _, e in keep], 'terms', [len(sp.Add.make_args(e)) for _, e in keep], f'{time.time()-t0:.0f}s', flush=True)
pickle.dump(keep, open('csMmin2_keep.pkl', 'wb'))
ctl = 0
for g in sorted(keep, key=lambda t: deg(t[1])):
    t1 = time.time(); r = test([e for _, e in keep if _ is not g[0] or e is not g[1]] + ND, 120)
    print('control: minimal minus one', g[0], 'deg', deg(g[1]), '->', r, f'{time.time()-t1:.0f}s', flush=True)
    if r.startswith('dim'): ctl += 1
    if ctl >= 2: break
cert([e for _, e in keep] + ND, 'min2_ND', 900)
