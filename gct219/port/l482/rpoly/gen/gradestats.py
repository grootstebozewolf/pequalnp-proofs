#!/usr/bin/env python3
"""t553u: stats of a global grading set S over facts: per fact components, max support (bound on partial sums), max products per component,
#(cofactor piece, generator piece) pairs (compPairs work), literal bytes (cofactor pieces). Usage: gradestats.py LEAF v1,v2,... [facts]"""
import sys, json
from collections import Counter, defaultdict
leaf = sys.argv[1]; Sn = sys.argv[2].split(',')
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
S = [c['vars'].index(v) for v in Sn]
gl = {i: [m for m, a in g['terms']] for i, g in enumerate(d['gens'])}
for g in c['cone']: gl[g] = [m for m, v in c['facts'][str(g)]]
gr = lambda m: tuple(m[v] for v in S)
gpieces = {i: Counter(gr(m) for m in ms) for i, ms in gl.items()}
def st(j):
    sup = defaultdict(set); pr = Counter(); cp = defaultdict(set); cofterms = 0
    for e in c['cofs'][str(j)]:
        cofterms += 1; cp[e[0]].add(gr(e[1]))
        for mm in gl[e[0]]:
            k = tuple(a + b for a, b in zip(e[1], mm)); g = gr(k); sup[g].add(k); pr[g] += 1
    pairs = sum(len(cp[i]) * len(gpieces[i]) for i in cp)
    return dict(fact=j, comps=len(sup), maxsup=max(len(v) for v in sup.values()), maxprod=max(pr.values()), prods=sum(pr.values()),
                pairs=pairs, cofpieces=sum(len(v) for v in cp.values()), gens=len(cp))
js = [int(a) for a in sys.argv[3:]] or c['cone']
R = [st(j) for j in js]
for r in sorted(R, key=lambda r: -r['prods'])[:8]: print(r)
print('ALL: max maxsup', max(r['maxsup'] for r in R), 'max maxprod', max(r['maxprod'] for r in R), 'total comps', sum(r['comps'] for r in R),
      'total pairs', sum(r['pairs'] for r in R), 'max pairs', max(r['pairs'] for r in R), 'sum pairs*comps', sum(r['pairs'] * r['comps'] for r in R))
