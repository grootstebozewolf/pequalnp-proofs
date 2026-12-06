"""line-482 GREEN probes on rep0 sub-chart (N_A,0, N_B,0): include cW, eliminate constant-coefficient linear vars, then slimgb + liftstd cert."""
import sys, pickle, time, subprocess, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ci = int(sys.argv[1]); ia, ib = int(sys.argv[2]), int(sys.argv[3]); groups = sys.argv[4].split(','); mode = sys.argv[5]; to = int(sys.argv[6])
d = pickle.load(open(f'/workspace/pequalnp/gct219/port/r0/xsl5/cs/csLBc_eqs{ci}.pkl', 'rb'))
NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
gens = [e for g in groups for e in d[g]] + [z1*NA[ia] - 1, z2*NB[ib] - 1]
subs = {}
def lin_elim(gens):
    changed = True
    while changed:
        changed = False
        for e in sorted(gens, key=lambda e: len(sp.Add.make_args(e))):
            for v in sorted(e.free_symbols, key=str):
                if str(v)[0] == 'z': continue
                P = sp.Poly(e, v)
                if P.degree() == 1 and P.coeff_monomial(v).is_number and P.coeff_monomial(v) != 0:
                    sol = sp.expand(-P.coeff_monomial(1)/P.coeff_monomial(v))
                    subs[v] = sol
                    for k in subs: subs[k] = sp.expand(subs[k].subs(v, sol))
                    gens = [sp.expand(g.subs(v, sol)) for g in gens]
                    gens = [g for g in gens if g != 0]
                    changed = True; break
            if changed: break
    return gens
t0 = time.time(); g2 = lin_elim(gens)
clr = lambda e: sp.Poly(e).clear_denoms()[1].as_expr() if not e.is_number else e
g2 = sorted({clr(e) for e in g2}, key=sp.default_sort_key)
vs0 = sorted({str(s) for e in g2 for s in e.free_symbols}); ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
print(f'chart {reps[ci]} sub ({ia},{ib}) groups {groups}: {len(gens)} gens -> {len(g2)} after eliminating {len(subs)} ({sorted(map(str,subs))}); {len(vs0)} vars; maxdeg {max(sp.Poly(e).total_degree() for e in g2)}; {time.time()-t0:.0f}s', flush=True)
pickle.dump((subs, g2, vs0), open(f'red_{ci}_{ia}{ib}_{"".join(groups)}.pkl', 'wb'))
R = f'ring R=0,({",".join(f"v{i+1}" for i in range(len(vs0)))}),dp;'
S = ','.join(str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in g2)
t0 = time.time()
if mode == 'gb':
    o = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=R + f'ideal J={S}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;', capture_output=True, text=True).stdout.split()
    print('GB', 'UNIT' if o and o[0] == '1' else (o or 'TIMEOUT'), f'{time.time()-t0:.0f}s', flush=True)
else:
    pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=R + f'ideal J={S}; matrix T; ideal G=liftstd(J,T,"{mode}"); poly g1=G[1]; if(deg(g1)!=0){{print("NONUNIT");quit;}} int k; for(k=1;k<=nrows(T);k++){{print("C"+string(k)+"="+string(T[k,1]/g1));}} quit;', capture_output=True, text=True)
    C = {}
    for ln in pr.stdout.replace('\n', '').split('C')[1:]:
        k, ex = ln.split('=', 1); C[int(k)] = ex
    if len(C) != len(g2): print('cert TIMEOUT/FAIL rc', pr.returncode, f'{time.time()-t0:.0f}s', pr.stdout[:100], flush=True); sys.exit(1)
    loc = {str(v): v for v in ren.values()}; tot = 0; nt = 0; prod = 0
    for k, e in enumerate(g2):
        c = sp.expand(sp.sympify(C[k+1].replace('^', '**'), locals=loc)); n_ = len(sp.Add.make_args(c)) if c != 0 else 0
        nt += n_; prod += n_*len(sp.Add.make_args(e)); tot += c*e.xreplace(ren)
    ok = sp.expand(tot) == 1
    print('cert', 'VERIFIED' if ok else 'WRONG', 'terms', nt, 'products', prod, f'{time.time()-t0:.0f}s', flush=True)
    pickle.dump((g2, C, vs0, subs), open(f'cert_{ci}_{ia}{ib}_{"".join(groups)}.pkl', 'wb'))
