"""Certificates / controls for line-482 layer B on one Rabinowitsch sub-chart.
mode: cert  -> lift 1 over (eqs + z1*NA_i-1 + z2*NB_j-1), verify exactly in sympy, report size
      ctl:<drop> -> GB with a subset of forms dropped (drop in {A,cW,pQ,pR,yW,ND}), report UNIT/dim"""
import sympy as sp, pickle, subprocess, sys, time, os, re
from csL import system as sysA, reps, SING, mats
from csL2 import nondeg
import csLB
from csB import cWf, pQf, pRf, yWf, Ub
def sysB_by(ch):
    V, _ = mats(*ch); A4 = csLB.A4
    Z = [[V[r][j] - sum(V[r])/3 for j in range(5)] for r in range(3)]
    mu = sp.symbols('mu0:3'); lam = sp.symbols('lam0:4'); P = sp.symbols('p0:4'); Q = sp.symbols('q0:4')
    row0 = [sum(mu[i]*Ub[i][j] for i in range(3)) for j in range(5)]
    row0[0] += sum(A4[i]*P[i] for i in range(4)); row0[3] += sum(A4[i]*Q[i] for i in range(4))
    lt = sum(A4[i]*lam[i] for i in range(4))
    t = [row0] + [[Z[r][j] + lt for j in range(5)] for r in range(3)]
    out = {}
    for nm, F in (('cW', cWf), ('pQ', pQf), ('pR', pRf), ('yW', yWf)):
        d = sp.expand(F(t)); out[nm] = sorted({sp.expand(c) for c in sp.Poly(d, *A4, *mu).coeffs()} - {0}, key=sp.default_sort_key) if d != 0 else []
    return out
EQDIR = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'l482'))  # .../port/l482
def _parse(txt):
    # exact: sympy str() of a polynomial with rational coefficients; every free name is mapped to a plain Symbol
    names = set(re.findall(r'[A-Za-z_][A-Za-z_0-9]*', txt))
    return sp.sympify(txt, locals={n: sp.Symbol(n) for n in names})
def load_json(path):
    import json
    raw = json.load(open(path))
    assert raw.get('format') == 'csLBc-eqs/1', path
    return {k: [_parse(t) for t in v] for k, v in raw['eqs'].items()}
def dump_json(d, path, ci):
    import json
    json.dump({'format': 'csLBc-eqs/1', 'chart': ci, 'note': 'exact Q polynomials as sympy str(); load with csLBc.load_json',
               'eqs': {k: [str(e) for e in d[k]] for k in sorted(d)}}, open(path, 'w'), indent=0, sort_keys=True)
def load(ci):
    cf = os.path.join(EQDIR, f'csLBc_eqs{ci}.json')
    if os.path.exists(cf): return load_json(cf)
    ch = reps[ci]; d = sysB_by(ch); d['A'] = sysA(ch); dump_json(d, cf, ci); return d
def sing(src, to):
    pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True); return pr
if __name__ == '__main__':
    ci, i, j, mode, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    ch = reps[ci]; d = load(ci); NA, NB = nondeg(ch); z1, z2 = sp.symbols('z1 z2')
    drop = set(mode.split(':')[1].split(',')) if mode.startswith('ctl') else set(sys.argv[6].split(',')) if len(sys.argv) > 6 else {'A'}
    gens = [e for k in ('cW', 'pQ', 'pR', 'yW', 'A') if k not in drop for e in d[k]]
    if 'ND' not in drop: gens += [z1*NA[i] - 1, z2*NB[j] - 1]
    vs0 = sorted({str(s) for e in gens for s in e.free_symbols}); ren = {sp.Symbol(nm): sp.Symbol(f'v{k+1}') for k, nm in enumerate(vs0)}
    back = {v: k for k, v in ren.items()}
    P = [str(sp.expand(e.xreplace(ren))).replace('**', '^') for e in gens]
    ring = f'ring R=0,({",".join(f"v{k+1}" for k in range(len(vs0)))}),dp;'
    t0 = time.time()
    if mode.startswith('ctl'):
        pr = sing(ring + f'ideal J={",".join(P)}; J=slimgb(J); print(size(J)==1 && J[1]==1); print(dim(J)); quit;', to); o = pr.stdout.split()
        r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT rc={pr.returncode}')
        print(ch, (i, j), 'drop', sorted(drop), len(gens), 'gens', r, f'{time.time()-t0:.0f}s', flush=True)
    else:
        pr = sing(ring + f'ideal J={",".join(P)}; matrix T; ideal G=liftstd(J,T,"slimgb"); poly g1=G[1]; if(deg(g1)!=0){{quit;}} int k; for(k=1;k<=nrows(T);k++){{print("C"+string(k)+"="+string(T[k,1]/g1));}} quit;', to)
        C = {}
        for ln in pr.stdout.replace('\n', '').split('C')[1:]:
            k, ex = ln.split('=', 1); C[int(k)] = ex
        if len(C) != len(gens): print(ch, (i, j), 'cert FAIL/TIMEOUT', pr.returncode, f'{time.time()-t0:.0f}s', flush=True); sys.exit()
        loc = {str(v): v for v in ren.values()}
        tot = 0; nt = 0; nz = 0; mx = 0
        for k, e in enumerate(gens):
            c = sp.sympify(C[k+1].replace('^', '**'), locals=loc)
            if c != 0: nz += 1; terms = len(sp.Add.make_args(sp.expand(c))); nt += terms; mx = max(mx, terms)
            tot += c*e.xreplace(ren)
        ok = sp.expand(tot) == 1
        print(ch, (i, j), 'drop', sorted(drop), 'cert verified' if ok else 'cert WRONG', f'{nz}/{len(gens)} nonzero, {nt} terms, max {mx}', f'{time.time()-t0:.0f}s', flush=True)
        import json; json.dump({'gens': [str(e) for e in gens], 'C': C, 'vars': vs0}, open(f'csLBc_cert{ci}_{i}{j}_{"".join(sorted(drop))}.json', 'w'))
