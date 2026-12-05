"""Kernel-0 certificate: monomial-coefficient lift (small) -> exact point-form via finite differences.
Final identity checked in sympy:  sum_p cof_p * Phi_{k_p}(p) + cofB * (w^2+w+1) == 1."""
import sympy as sp, itertools, subprocess, json, time
exec(open('ak0pt.py').read().split("pts = []")[0])
t = sp.symbols('t0:4'); B = w**2 + w + 1
SING = '/workspace/pequalnp/gct219/port/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular'
ren = {s: sp.Symbol(f'v{i+1}') for i, s in enumerate(UNK)}
def ser(L): return ','.join(str(sp.Poly(sp.expand(e.xreplace(ren)), *ren.values()).clear_denoms()[1].as_expr()).replace('**', '^') for e in L)
ring = f'ring R=0,({",".join(str(v) for v in ren.values())}),dp;'
def run(src, to=120): return subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True).stdout
def fd(mono):  # exponent tuple -> {point: lambda}
    idx = [i for i in range(4) for _ in range(mono[i])]; S = sorted(set(idx))
    E = lambda *pairs: tuple(sum(c for (j, c) in pairs if j == i) for i in range(4))
    if len(S) == 1: return {E((S[0], 1)): sp.Integer(1)}
    if len(S) == 3:
        out = {}
        for r in (1, 2, 3):
            for sub in itertools.combinations(S, r): out[E(*[(j, 1) for j in sub])] = sp.Integer((-1)**(3-r))
        return out
    a = [i for i in S if mono[i] == 2][0]; b = [i for i in S if mono[i] == 1][0]
    return {E((a, 1), (b, 1)): sp.Rational(1, 2), E((a, 1), (b, -1)): sp.Rational(-1, 2), E((b, 1)): sp.Integer(-1)}
res = {}
for name, pat in pats.items():
    t0_ = time.time()
    gens, lab, q = [B], ['B'], [0]
    for k in (1, 2, 3):
        S, X, Y = coldata(pat, t); p = perm(k)
        F = Phi([S[p[j]] for j in range(5)], [X[p[j]] for j in range(5)], [Y[p[j]] for j in range(5)])
        P = sp.Poly(F, *t)
        for mono, c in zip(P.monoms(), P.coeffs()):
            qq, rr = sp.div(sp.Poly(sp.expand(c), w), sp.Poly(B, w))
            rr = sp.expand(rr.as_expr())
            if rr != 0: gens.append(rr); lab.append((k, mono)); q.append(sp.expand(qq.as_expr()))
    o = run(ring + f'ideal J={ser(gens)}; matrix T=lift(J,ideal(1)); int k; for(k=1;k<=nrows(T);k++){{print("C"+string(k)+"="+string(T[k,1]));}} quit;')
    C = {}
    for ln in o.replace('\n', '').split('C')[1:]:
        kk, ex = ln.split('=', 1); C[int(kk)] = sp.sympify(ex.replace('^', '**'), locals={str(v): v for v in ren.values()}).xreplace({v: s for s, v in ren.items()})
    if len(C) != len(gens): print(name, 'lift FAIL', o[-300:], flush=True); continue
    scl = [sp.Poly(sp.expand(g), *UNK).clear_denoms()[0] for g in gens]
    cof = [sp.expand(C[i+1]*scl[i]) for i in range(len(gens))]
    assert sp.expand(sum(c*g for c, g in zip(cof, gens))) == 1
    used = [i for i in range(1, len(gens)) if cof[i] != 0]
    # point form
    pc = {}; cofB = cof[0] - sum(cof[i]*q[i] for i in used)
    for i in used:
        k, mono = lab[i]
        for pt, lmb in fd(mono).items(): pc[(k, pt)] = sp.expand(pc.get((k, pt), 0) + cof[i]*lmb)
    pc = {kp: c for kp, c in pc.items() if c != 0}
    tot = sp.expand(sum(c*eq(pat, kp[1], kp[0]) for kp, c in pc.items()) + cofB*B)
    print(name, 'monomial gens used', len(used), [lab[i] for i in used], '| point eqs', len(pc), '| point-form check =', tot,
          '| cofactor terms', sum(len(sp.Add.make_args(c)) for c in pc.values()), 'max deg', max(sp.Poly(c, *UNK).total_degree() for c in pc.values()), f'{time.time()-t0_:.0f}s', flush=True)
    res[name] = {'pts': [[kp[0], list(kp[1]), str(c)] for kp, c in sorted(pc.items())], 'cofB': str(sp.expand(cofB)), 'ok': tot == 1}
json.dump(res, open('ak0pt2.json', 'w'), indent=1)
