import sys, itertools, pickle
sys.argv = ['x', '0', '0', '0', '60']
exec(open('ctl2.py').read().split('names = ')[0])
found = {}
for keep in [(0,), (2,), (0, 1), (0, 2), (2, 3)]:
    e = eqs_for(keep)
    chart = sorted({s for x in e for s in x.free_symbols if str(s)[0] in 'abcd'}, key=str)
    rest = sorted({s for x in e for s in x.free_symbols} - set(chart), key=str)
    hit = None
    for vals in itertools.product((0, 1, -1, 2), repeat=len(chart)):
        sub = dict(zip(chart, vals)); ee = [sp.expand(x.xreplace(sub)) for x in e]; ee = [x for x in ee if x != 0]
        if any(x.is_number for x in ee): continue
        sols = sp.solve(ee, rest, dict=True) if ee else [{}]
        for s in sols:
            full = {**sub, **{k: v for k, v in s.items()}}
            full = {**full, **{r: 0 for r in rest if r not in full}}
            if all(v.is_rational for v in full.values() if hasattr(v, 'is_rational')) and all(sp.expand(x.xreplace(full)) == 0 for x in e):
                hit = full; break
        if hit: break
    print('keep', keep, len(e), 'eqs', 'POINT' if hit else 'none found', hit, flush=True); found[keep] = hit
pickle.dump(found, open('ctlpt.pkl', 'wb'))
