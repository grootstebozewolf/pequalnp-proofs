"""Layer B: level extension of the layer-A gap configuration (i = 0 after transport).
L = rowZ(U_eta) (eta = (0,0,0,1,1), u = 3) + <L_k>, k = e,s,g,f:  bottom(L_k) = v0_k + lam_k * 1 (v0_k = cQ of the layer-A aA data),
row0(L_k) = p_k e0 + q_k e3 (complement of U_eta).  Level (cT): cW = pQ = pR = yW = 0 identically on L."""
import cs, sympy as sp, itertools, sys, ast, pickle
def comb(n, gens):
    return [sp.Symbol(f'{n}{i}') for i in range(gens)]
Ub = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
def cWf(t): return sum(t[i][j] for i in range(4) for j in range(5))
def pQf(t): return sum(t[a][j]*t[b][l] for j in range(5) for l in range(5) if j != l for a in range(4) for b in range(4) if a < b)
def pRf(t): return sum(t[a][j]*t[b][l]*t[c][m] for j in range(5) for l in range(5) for m in range(5) if len({j,l,m}) == 3
                      for a in range(4) for b in range(4) for c in range(4) if a < b < c)
def yWf(t): return sum(t[0][j]*t[1][l]*t[2][m]*t[3][n] for j in range(5) for l in range(5) for m in range(5) for n in range(5) if len({j,l,m,n}) == 4)
def system(key):
    p, k, ca, cb, cc = key
    A4 = cs.A4
    Aw, Zw = cs.build(cs_pat[p], k, ca, cb, cc)        # aA of v0 = sum A4[i] * basis_i ; Zw = cQ (entries)
    mu = sp.symbols('mu0:3'); lam = sp.symbols('lam0:4'); P = sp.symbols('p0:4'); Q = sp.symbols('q0:4')
    row0 = [sum(mu[i]*Ub[i][j] for i in range(3)) for j in range(5)]
    row0[0] += sum(A4[i]*P[i] for i in range(4)); row0[3] += sum(A4[i]*Q[i] for i in range(4))
    lt = sum(A4[i]*lam[i] for i in range(4))
    t = [row0] + [[Zw[r][j] + lt for j in range(5)] for r in range(3)]
    eqs = []
    for nm, F in (('cW', cWf), ('pQ', pQf), ('pR', pRf), ('yW', yWf)):
        d = sp.expand(F(t))
        if d != 0:
            for c in sp.Poly(d, *A4, *mu).coeffs():
                c = sp.expand(sp.rem(sp.Poly(c, cs.w), sp.Poly(cs.w**2+cs.w+1, cs.w)).as_expr())
                if c != 0: eqs.append(c)
    return sorted(set(eqs), key=sp.default_sort_key)
cs_pat = {'www': 'www', 'wwW': 'wwW'}
if __name__ == '__main__':
    SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
    import subprocess, time
    keys = [ast.literal_eval(l.split(' 14 ')[0]) for l in open(sys.argv[1]) if 'dim 0' in l]
    res = {}
    for key in keys[int(sys.argv[2])::2]:
        t0 = time.time()
        eqA = cs.system(*key); eqB = system(key); eqs = eqA + eqB
        vs0 = sorted({str(s) for e in eqs for s in e.free_symbols} - {'w'})
        ren = {sp.Symbol(n): sp.Symbol(f'v{i+1}') for i, n in enumerate(vs0)}
        polys = ['w^2+w+1'] + [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
        src = f"ring R=0,(w,{','.join(f'v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(polys)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
        pr = subprocess.run(['timeout', '-k', '5', '600', SING, '-q'], input=src, capture_output=True, text=True)
        o = pr.stdout.split()
        r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'FAIL rc={pr.returncode} {pr.stdout[:200]}')
        res[key] = (eqA, eqB, r)
        print(key, len(vs0), 'unknowns', len(eqA), '+', len(eqB), 'eqs', r, f'{time.time()-t0:.0f}s', flush=True)
    pickle.dump(res, open(f'csB_res{sys.argv[2]}.pkl', 'wb'))
