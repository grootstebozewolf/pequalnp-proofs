"""Macaulay certificate in the linearly-eliminated coordinates of probe2 (subs from sub_*.pkl), gens of degree <= D only."""
import sys, pickle, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
import csLBc
from mac import macaulay
ci, nd, groups, D, subf = int(sys.argv[1]), sys.argv[2], sys.argv[3].split(','), int(sys.argv[4]), sys.argv[5]
subs, _ = pickle.load(open(subf, 'rb'))
d = csLBc.load(ci); NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
gens = [e for g in groups for e in d[g]]
if nd != 'noND': ia, ib = map(int, nd.split('.')); gens += [z1*NA[ia]-1, z2*NB[ib]-1]
gens = [e for e in gens if sp.Poly(e).total_degree() <= D]
for v, ex in subs: gens = [sp.expand(g.subs(v, ex)) for g in gens]
clr = lambda e: sp.Poly(e).clear_denoms()[1].as_expr() if not e.is_number else e
gens = sorted({clr(g) for g in gens if g != 0}, key=sp.default_sort_key)
r = macaulay(gens, D, f'{ci} {nd} elim{len(subs)}')
if r: pickle.dump((r, subs), open(f'mac2_{ci}_{nd}_{D}.pkl', 'wb'))
