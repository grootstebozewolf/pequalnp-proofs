import sys, re, pickle, subprocess, time, sympy as sp
from model import *
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
C = pickle.load(open('coeffs.pkl', 'rb'))
CAS = pickle.load(open('../r0/xsl5/ak1/ak1_eqs.pkl', 'rb'))
pat = sys.argv[1]
nu = sp.symbols('nu0:3'); sg = sp.symbols('sg0:3'); al = sp.symbols('al0:3'); be = sp.symbols('be0:3')
def qspan(gs, vs):
    rows = []
    for g in gs:
        for h in (g, redQ(w*g)):
            rows.append(sp.Poly(h, w, *vs).as_dict())
    keys = sorted({k for r in rows for k in r})
    return sp.Matrix([[r.get(k, 0) for k in keys] for r in rows]), keys
for m in range(4):
    for n in ([0, 2] if CH2 else range(3)):
        t = time.time(); sub = chart(m, n)
        G = []   # (k, alpha, unreduced specialised, reduced)
        for k in (1, 2, 3):
            for a, e in C[(pat, k)].items():
                if e == 0: continue
                es = sp.expand(e.subs(sub)); er = redQ(es)
                if er != 0: G.append((k, a, es, er))
        # cross-check vs CAS (rename Y_{i,m} -> nu_i etc.)
        ren = {Y[i][m]: nu[i] for i in range(3)} | {sx[i]: sg[i] for i in range(3)} | {ax[i]: al[i] for i in range(3)} | {bx[i]: be[i] for i in range(3)}
        L = [sp.expand(g[3].subs(ren)) for g in G]; Cc = list(CAS[(pat, m, n)])
        vs = sorted({s for e in L + Cc for s in e.free_symbols} - {w}, key=str)
        ML, kl = qspan(L, vs); MC, kc = qspan(Cc, vs)
        keys = sorted(set(kl) | set(kc))
        def full(M, kk): return sp.Matrix([[M[i, kk.index(k)] if k in kk else 0 for k in keys] for i in range(M.rows)])
        A, B = full(ML, kl), full(MC, kc)
        rA, rB, rAB = A.rank(), B.rank(), A.col_join(B).rank()
        span = 'n/a' if CH2 else 'EQUAL' if rA == rB == rAB else f'DIFF {rA} {rB} {rAB}'
        # lift
        uv = sorted({s for g in G for s in g[3].free_symbols} - {w}, key=str)
        P = [w**2 + w + 1] + [g[3] for g in G]
        scale = [sp.lcm([sp.fraction(tm)[1] for tm in sp.Add.make_args(p)]) for p in P]
        ps = ','.join(str(sp.expand(p*s_)).replace('**', '^') for p, s_ in zip(P, scale))
        src = f"ring R=0,(w,{','.join(map(str, uv))}),dp; ideal I={ps}; matrix T=lift(I,ideal(1)); int i; for(i=1;i<=ncols(I);i++){{print(\"@\"+string(i)); print(T[i,1]);}} quit;"
        pr = subprocess.run(['timeout', '-k', '5', '600', SING, '-q'], input=src, capture_output=True, text=True)
        bl = re.split(r'@(\d+)\n', pr.stdout)[1:]
        if not bl: print(pat, m, n, 'LIFT FAIL', pr.stderr[:200], flush=True); continue
        raw = {int(bl[i]) - 1: bl[i+1].strip() for i in range(0, len(bl), 2)}
        loc = {str(s): s for s in uv} | {'w': w}
        mult = {i: sp.expand(sp.sympify(r.replace('^', '**'), locals=loc)*scale[i]) for i, r in raw.items() if r != '0'}
        ok = sp.expand(sum(mult[i]*P[i] for i in mult) - 1) == 0
        # unreduced: sum mult_i*es_i + qtot*Q = 1
        lin = sum(mult[i]*G[i-1][2] for i in mult if i > 0)
        q, rr = sp.div(sp.Poly(sp.expand(1 - lin), w), sp.Poly(w**2 + w + 1, w))
        ok2 = sp.expand(rr.as_expr()) == 0
        qtot = sp.expand(q.as_expr())
        terms = sum(len(sp.Add.make_args(v)) for i, v in mult.items() if i > 0)
        prods = sum(len(sp.Add.make_args(mult[i]))*len(sp.Add.make_args(G[i-1][2])) for i in mult if i > 0)
        print(pat, m, n, 'span', span, 'gens', len(G), 'used', len(mult) - (0 in mult), 'terms', terms, 'prods', prods, 'exact', ok, ok2, f'{time.time()-t:.0f}s', flush=True)
        pickle.dump({'G': [(g[0], g[1], str(g[2])) for g in G], 'mult': {i: str(v) for i, v in mult.items() if i > 0}, 'qtot': str(qtot), 'ok': ok and ok2}, open(f'cert{"2" if CH2 else ""}_{pat}_{m}{n}.pkl', 'wb'))
