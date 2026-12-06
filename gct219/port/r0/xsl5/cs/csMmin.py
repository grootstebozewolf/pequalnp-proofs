"""Greedy minimal UNIT subset of reduced {pQ,pR,yW}+ND(0,0) on rep0, then liftstd-slimgb cert verified in sympy."""
import sys, pickle, sympy as sp, time
src = open('csM.py').read(); src = src[:src.index("ND = [z1*NAr[0]")]
exec(src)
ND = [z1*NAr[0] - 1, z2*NBr[0] - 1]
gens = [(k, e) for k in groups for e in groups[k]]
gens.sort(key=lambda t: -len(sp.Add.make_args(t[1])))   # try dropping big ones first
def unit(gs):
    _, _, R, S = ring(gs); o = run(R + f'ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); quit;', 10).stdout.split()
    return bool(o) and o[0] == '1'
keep = list(gens); t0 = time.time()
for g in gens:
    trial = [x for x in keep if x is not g]
    if unit([e for _, e in trial] + ND): keep = trial
print('minimal subset:', len(keep), 'gens', {k: sum(1 for kk, _ in keep if kk == k) for k in groups}, 'terms', [len(sp.Add.make_args(e)) for _, e in keep], f'{time.time()-t0:.0f}s', flush=True)
pickle.dump(keep, open('csMmin_keep.pkl', 'wb'))
exec(src[src.index('def cert('):src.index('gens = base if')])
cert([e for _, e in keep] + ND, 'min_ND', 900)
