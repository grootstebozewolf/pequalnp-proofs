#!/usr/bin/env python3
"""t553u: choose a grading variable set S for a fact (grade = exponent vector on S, multiplicative).
Per component k: products = #(cofactor term x generator term) whose product key has grade k; support = #distinct product keys of grade k
(an upper bound for every partial sum inside that component's merge). Greedy over S (add the var minimising the largest support).
Usage: gradesearch.py LEAF J [MAXS]"""
import sys, json
from fractions import Fraction
from collections import Counter, defaultdict
leaf, J = sys.argv[1], int(sys.argv[2]); MAXS = int(sys.argv[3]) if len(sys.argv) > 3 else 6
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
NV = 26
gl = {i: [m for m, a in g['terms']] for i, g in enumerate(d['gens'])}
for g in c['cone']: gl[g] = [m for m, v in c['facts'][str(g)]]
prods = []   # exponent vectors of every product
for e in c['cofs'][str(J)]:
    m = e[1]
    for mm in gl[e[0]]: prods.append(tuple(a + b for a, b in zip(m, mm)))
uniq = Counter(prods)
print('fact', J, 'products', len(prods), 'distinct product monomials', len(uniq), 'fact terms', len(gl[J]))
def stats(S):
    sup = Counter(); pr = Counter()
    for k, n in uniq.items():
        g = tuple(k[v] for v in S); sup[g] += 1; pr[g] += n
    return max(sup.values()), max(pr.values()), len(sup), sup, pr
S = []
for step in range(MAXS):
    best = None
    for v in range(NV):
        if v in S: continue
        ms, mp, nc, _, _ = stats(S + [v])
        if best is None or (ms, mp) < best[:2]: best = (ms, mp, nc, v)
    S.append(best[3])
    print('S', [c['vars'][v] if 'vars' in c and isinstance(c['vars'], list) else v for v in S], 'max support', best[0], 'max products', best[1], 'components', best[2])
