"""Sub-chart cross-check: Lean S482 leaves (generated names / hNA, hNB text in L482Stubs.lean) vs CAS sub-charts
(csLBc: gens + z1*NA[i]-1, z2*NB[j]-1, NA/NB from csL2.nondeg). Span of the chart part is crossl482's; here: Rabinowitsch gens exact."""
import sys, re, sympy as sp
import os as _os
PORT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # .../gct219/port (repo-relative)
sys.path.insert(0, PORT + '/r0/xsl5/cs')
from csL import reps, Ppos, Qpos
from csL2 import nondeg
src = open(PORT + '/l482/olean/L482Stubs.lean').read()
z1, z2 = sp.symbols('z1 z2'); bad = 0; tot = 0
for ci in (1, 13, 14):
    ch = reps[ci]; NA, NB = nondeg(ch); cn = '_'.join(f'{p[0]}{p[1]}' for p in ch)
    npa = [p for p in Ppos if p not in ch[:2]]; npb = [p for p in Qpos if p not in ch[2:]]
    leaves = re.findall(rf'lemma (S482_{cn}__(\d)(\d)_(\d)(\d)) [^\n]*\n(?:.*\n)*?  \(hNA : 1 - A1 (\d) (\d) - A2 \6 \7 ≠ 0\)\n  \(hNB : 1 - B1 (\d) (\d) - B2 \8 \9 ≠ 0\)', src)
    A = {}
    for r in range(3):
        for c in range(3): A[(r,c)] = (sp.Symbol(f'a_{r}{c}'), sp.Symbol(f'b_{r}{c}'))
    for (ra, ca), (rb, cb) in [ch[:2]]: pass
    piv = {ch[0]: (1, 0), ch[1]: (0, 1)}; pivB = {ch[2]: (1, 0), ch[3]: (0, 1)}
    for (nm, r1, c1, r2, c2, hr, hc, br, bc) in leaves:
        tot += 1; pa = (int(hr), int(hc)); pb = (int(br), int(bc) + 3)
        a1, a2 = piv.get(pa, (sp.Symbol(f'a_{pa[0]}{pa[1]}'), sp.Symbol(f'b_{pa[0]}{pa[1]}')))
        b1, b2 = pivB.get(pb, (sp.Symbol(f'c_{pb[0]}{pb[1]}'), sp.Symbol(f'd_{pb[0]}{pb[1]}')))
        leanA, leanB = sp.expand(1 - a1 - a2), sp.expand(1 - b1 - b2)
        ia, ib = npa.index(pa), npb.index(pb)
        ok = (int(r1), int(c1)) == pa and (int(r2), int(c2)) == pb and sp.expand(leanA - NA[ia]) == 0 and sp.expand(leanB - NB[ib]) == 0
        bad += not ok
        print(ci, nm, f'CAS sub ({ia},{ib})', 'z-gens', f'z1*({leanA})-1', f'z2*({leanB})-1', 'MATCH' if ok else 'QEX-MISMATCH')
    print(ci, 'leaves', len(leaves), 'expected', len(npa)*len(npb))
print('total', tot, 'mismatches', bad)
