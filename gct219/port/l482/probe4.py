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
src += ('J=simplify(J,2+4+8); degBound=3; ideal G=slimgb(J); poly h; int k; int n=ncols(J); '
 'for(k=1;k<=ncols(G);k++){ if(deg(G[k])==1){h=G[k];break;} } print("H "+string(h)); '
 'int t0=timer; matrix T; ideal G2=liftstd(J,T,"slimgb"); int j; for(j=1;j<=ncols(G2);j++){ if(deg(G2[j])==1){h=G2[j];break;} } print("FOUND "+string(j)+"/"+string(ncols(G2))); '
 'poly chk=0; for(k=1;k<=n;k++){chk=chk+J[k]*T[k,j];} print("CHK "+string(chk==h)); '
 'int nt=0; int nz=0; int md=0; for(k=1;k<=n;k++){ if(T[k,j]!=0){nz++; nt=nt+size(T[k,j]); if(deg(T[k,j])>md){md=deg(T[k,j]);}} } '
'print("LIFT nz "+string(nz)+" terms "+string(nt)+" maxdeg "+string(md)+" t "+string(timer-t0)); quit;')
t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
print(pr.stdout[:6000], pr.stderr[-300:], f'rc={pr.returncode} {time.time()-t0:.0f}s', flush=True)
