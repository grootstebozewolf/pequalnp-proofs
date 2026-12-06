"""Staged search: after the same linear elimination as probe2, compute a degree-bounded std basis (degBound=D) and list
low-degree / short elements not already among the generators (candidate intermediate lemmas)."""
import sys, pickle, time, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
import csLBc
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci, nd, groups, D, to = int(sys.argv[1]), sys.argv[2], sys.argv[3].split(','), int(sys.argv[4]), int(sys.argv[5])
d = csLBc.load(ci); NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
gens = [e for g in groups for e in d[g]]
if nd != 'noND': ia, ib = map(int, nd.split('.')); gens += [z1*NA[ia]-1, z2*NB[ib]-1]
small = [e for e in gens if len(sp.Add.make_args(e)) <= 120]; subs = []
while True:
    hit = None
    for e in sorted(small, key=lambda e: (len(sp.Add.make_args(e)), sp.default_sort_key(e))):
        for v in sorted(e.free_symbols, key=lambda s: (str(s)[0] not in 'lpq', str(s))):
            if str(v)[0] == 'z': continue
            P = sp.Poly(e, v)
            if P.degree() == 1 and P.coeff_monomial(v).is_number: hit = (v, sp.expand(-P.coeff_monomial(1)/P.coeff_monomial(v))); break
        if hit: break
    if not hit: break
    subs.append(hit); small = [x for x in (sp.expand(s.subs(*hit)) for s in small) if x != 0]
vs0 = sorted({str(s) for e in gens for s in e.free_symbols})
src = f'ring R=0,({",".join(vs0)}),dp; option(redSB); ideal J={",".join(str(sp.expand(e)).replace("**","^") for e in gens)}; '
for v, ex in subs: src += f'J=subst(J,{v},{str(ex).replace("**","^")}); '
src += ('J=simplify(J,2+4+8); int D=3; int s; int k; int lin; int nl=0; poly h; poly v; ideal G; '
 'for(s=1;s<=60;s++){ degBound=D; G=slimgb(J); if(deg(G[1])==0){print("UNIT at stage "+string(s)+" D "+string(D)+" after "+string(nl)+" linear elims"); break;} '
 ' lin=0; for(k=1;k<=ncols(G);k++){ if(deg(G[k])==1){ h=G[k]; v=leadmonom(h); J=subst(J,v,v-h/leadcoef(h)); J=simplify(J,2+4+8); lin++; nl++; break; } } '
 ' if(lin==0){ D++; print("stage "+string(s)+": no linear element, D -> "+string(D)); if(D>5){break;} } else { print("stage "+string(s)+" D "+string(D)+": eliminated "+string(v)); } } quit;')
t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
print(pr.stdout[:6000], pr.stderr[-300:], f'rc={pr.returncode} {time.time()-t0:.0f}s', flush=True)
