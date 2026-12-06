"""tr.py — chart-0 trace replay (t484u). Same input as probe5 (10 sympy constant-pivot elims, a_20 via degBound-3 slimgb),
but NO simplify (keeps generator indices). mode lin: liftstd degBound 3, cert of the linear element; mode main: subst a_20, liftstd slimgb degBound 4, cert of 1.
Writes tr_<mode>.txt: J gens, ####, cofactors (one per line).
Old: Staged search: after the same linear elimination as probe2, compute a degree-bounded std basis (degBound=D) and list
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
mode = sys.argv[6]
src += ('int k; int n=ncols(J); degBound=3; ideal G=slimgb(J); poly h; for(k=1;k<=ncols(G);k++){ if(deg(G[k])==1){h=G[k];break;} } print("H "+string(h)); ')
if mode == 'prot':
    src += ('poly v=leadmonom(h); J=subst(J,v,v-h/leadcoef(h)); degBound=4; option(prot); int t0=timer; ideal G2=slimgb(J); option(noprot); print(""); print("GB "+string(G2[1])+" ncols "+string(ncols(G2))+" t "+string(timer-t0)+" mem "+string(memory(1))+" maxmem "+string(memory(2))); quit;')
elif mode == 'protlift':
    src += ('poly v=leadmonom(h); J=subst(J,v,v-h/leadcoef(h)); degBound=4; option(prot); matrix T; ideal G2=liftstd(J,T,"slimgb"); quit;')
elif mode == 'lin':
    src += ('int t0=timer; matrix T; ideal G2=liftstd(J,T,"slimgb"); int j; for(j=1;j<=ncols(G2);j++){ if(deg(G2[j])==1){break;} } '
            'poly g=G2[j]; print("G2 "+string(g)); write(":w tr_lin.txt", g); write(":a tr_lin.txt", "####"); '
            'for(k=1;k<=n;k++){write(":a tr_lin.txt", J[k]);} write(":a tr_lin.txt", "####"); for(k=1;k<=n;k++){write(":a tr_lin.txt", T[k,j]);} print("T "+string(timer-t0)); quit;')
else:
    src += ('poly v=leadmonom(h); J=subst(J,v,v-h/leadcoef(h)); print("SUBST "+string(v)+" := "+string(v-h/leadcoef(h))); degBound=4; int t0=timer; '
            'matrix T; ideal G2=liftstd(J,T,"slimgb"); poly g1=G2[1]; print("G1 "+string(g1)+" deg "+string(deg(g1))); if(deg(g1)!=0){quit;} '
            'write(":w tr_main.txt", g1); write(":a tr_main.txt", "####"); for(k=1;k<=n;k++){write(":a tr_main.txt", J[k]);} write(":a tr_main.txt", "####"); '
            'for(k=1;k<=n;k++){write(":a tr_main.txt", T[k,1]);} print("T "+string(timer-t0)); quit;')
pickle.dump(subs, open('tr_subs.pkl', 'wb'))
t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
open(f'tr_{mode}.log','w').write(pr.stdout+pr.stderr); print(pr.stdout[-3000:], pr.stderr[-300:], f'rc={pr.returncode} {time.time()-t0:.0f}s', flush=True)
