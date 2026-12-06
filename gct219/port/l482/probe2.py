"""Probe: chart ci sub (ia,ib) or noND; groups; linear-constant elimination found on small gens (cW,pQ) in sympy, applied in Singular via subst;
then slimgb timing (gb) or liftstd certificate with in-Singular check (cert). Writes the certificate to a file for sympy verification."""
import sys, pickle, time, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
import csLBc
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci, nd, groups, mode, to = int(sys.argv[1]), sys.argv[2], sys.argv[3].split(','), sys.argv[4], int(sys.argv[5]); DB = int(sys.argv[6]) if len(sys.argv) > 6 else 0
tag = f'{ci}_{nd}_{"".join(groups)}_{mode}' + (f'_D{DB}' if DB else '')
d = csLBc.load(ci); NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
gens = [e for g in groups for e in d[g]]
if nd != 'noND': ia, ib = map(int, nd.split('.')); gens += [z1*NA[ia]-1, z2*NB[ib]-1]
small = [e for e in gens if len(sp.Add.make_args(e)) <= 120]
subs = []
while True:
    hit = None
    for e in sorted(small, key=lambda e: (len(sp.Add.make_args(e)), sp.default_sort_key(e))):
        for v in sorted(e.free_symbols, key=lambda s: (str(s)[0] not in 'lpq', str(s))):
            if str(v)[0] == 'z': continue
            P = sp.Poly(e, v)
            if P.degree() == 1 and P.coeff_monomial(v).is_number:
                hit = (v, sp.expand(-P.coeff_monomial(1)/P.coeff_monomial(v))); break
        if hit: break
    if not hit: break
    subs.append(hit); small = [x for x in (sp.expand(s.subs(*hit)) for s in small) if x != 0]
vs0 = sorted({str(s) for e in gens for s in e.free_symbols}); ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
st = lambda e: str(sp.expand(e.xreplace(ren))).replace('**', '^')
src = f'ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp; option(redSB); ideal J={",".join(st(e) for e in gens)}; '
for v, ex in subs: src += f'J=subst(J,{st(v)},{st(ex)}); '
src += 'J=simplify(J,2+4+8); int n=ncols(J); print("NG "+string(n)); '
if mode == 'gb': src += 'J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;'
else:
    src += (f'degBound={DB}; ' if DB else '') + (f'matrix T; ideal G=liftstd(J,T,"{mode}"); poly g1=G[1]; if(deg(g1)!=0){{print("NONUNIT");quit;}} '
            'poly chk=0; int k; for(k=1;k<=n;k++){chk=chk+J[k]*T[k,1];} print("CHK "+string(chk==g1)); '
            'int nt=0; for(k=1;k<=n;k++){nt=nt+size(T[k,1]);} print("TERMS "+string(nt)); '
            f'write(":w cert_{tag}.txt", J); write(":a cert_{tag}.txt", "####"); for(k=1;k<=n;k++){{write(":a cert_{tag}.txt", T[k,1]/g1);}} quit;')
print(f'{tag}: {len(gens)} gens, {len(vs0)} vars, eliminated {len(subs)}: {[str(v) for v,_ in subs]}', flush=True)
t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
print(pr.stdout.strip().replace('\n', ' | ')[:500], f'rc={pr.returncode}', f'{time.time()-t0:.0f}s', flush=True)
pickle.dump((subs, vs0), open(f'sub_{tag}.pkl', 'wb'))
