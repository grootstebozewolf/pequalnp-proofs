"""t487u capped cofactor run: chart ci, Rabinowitsch sub-chart (ia,ib): gens = csLBc cW,pQ,pR,yW + z1*NA[ia]-1, z2*NB[ib]-1;
sympy constant-pivot elimination (z excluded), Singular subst, NO simplify (indices kept), degBound 4.
mode cert: liftstd(slimgb) -> cof_<tag>.txt ; mode prot: plain slimgb with option(prot) (baseline)."""
import sys, json, time, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
import csLBc
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci, ia, ib, mode, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
tag = f'{ci}_{ia}{ib}'
d = csLBc.load(ci); NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
gens = [e for g in ('cW', 'pQ', 'pR', 'yW') for e in d[g]] + [z1*NA[ia]-1, z2*NB[ib]-1]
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
json.dump({'gens': [str(e) for e in gens], 'subs': [[str(v), str(e)] for v, e in subs]}, open(f'cof_{tag}_in.json', 'w'))
vs0 = sorted({str(s) for e in gens for s in e.free_symbols})
src = f'ring R=0,({",".join(vs0)}),dp; option(redSB); ideal J={",".join(str(sp.expand(e)).replace("**","^") for e in gens)}; '
for v, ex in subs: src += f'J=subst(J,{v},{str(ex).replace("**","^")}); '
src += 'int k; int n=ncols(J); degBound=4; int t0=timer; '
if mode == 'prot':
    src += 'option(prot); ideal G=slimgb(J); option(noprot); print(""); print("GB "+string(G[1])+" deg "+string(deg(G[1]))+" t "+string(timer-t0)+" maxmem "+string(memory(2))); quit;'
else:
    src += ('option(prot); matrix T; ideal G=liftstd(J,T,"slimgb"); option(noprot); print(""); poly g1=G[1]; print("G1 "+string(g1)+" deg "+string(deg(g1))+" t "+string(timer-t0)+" maxmem "+string(memory(2))); if(deg(g1)!=0){quit;} '
            f'write(":w cof_{tag}.txt", g1); write(":a cof_{tag}.txt", "####"); for(k=1;k<=n;k++){{write(":a cof_{tag}.txt", J[k]);}} write(":a cof_{tag}.txt", "####"); '
            f'for(k=1;k<=n;k++){{write(":a cof_{tag}.txt", T[k,1]);}} quit;')
print(f'{tag} {mode}: {len(gens)} gens, {len(vs0)} vars, {len(subs)} elims {[str(v) for v,_ in subs]}', flush=True)
open(f'cof_{tag}_{mode}.sing', 'w').write(src)
if len(sys.argv) > 6: sys.exit(0)
t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
open(f'cof_{tag}_{mode}.log', 'w').write(pr.stdout + pr.stderr)
print(pr.stdout[-1500:], pr.stderr[-300:], f'rc={pr.returncode} {time.time()-t0:.1f}s', flush=True)
