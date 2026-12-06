"""Line-482 gap, layer A (W-only).  aA coordinates; v0 = m1*A1 + m2*A2 + n1*B1 + n2*B2, A_i supported on cols 0..2, B_i on cols 3,4.
Conditions identically in (m, n): aV, e2 (q) constant on P and Q; S1, Q2, G3 of cQ(v0) constant on P and Q."""
import sympy as sp, itertools, pickle, subprocess, sys, time
m = sp.symbols('m1 m2'); n = sp.symbols('n1 n2')
Ppos = [(r, j) for r in range(3) for j in range(3)]; Qpos = [(r, j) for r in range(3) for j in (3, 4)]
def mats(pa, pb, qa, qb):
    def ech(name, pos, piv, one):
        M = {}
        for p in pos:
            if p in piv: M[p] = sp.Integer(1 if p == one else 0)
            else: M[p] = sp.Symbol(f'{name}_{p[0]}{p[1]}')
        return M
    A1 = ech('a', Ppos, (pa, pb), pa); A2 = ech('b', Ppos, (pa, pb), pb)
    B1 = ech('c', Qpos, (qa, qb), qa); B2 = ech('d', Qpos, (qa, qb), qb)
    V = [[0]*5 for _ in range(3)]
    for (r, j) in Ppos: V[r][j] = m[0]*A1[(r, j)] + m[1]*A2[(r, j)]
    for (r, j) in Qpos: V[r][j] = n[0]*B1[(r, j)] + n[1]*B2[(r, j)]
    return V, (A1, A2, B1, B2)
def forms(Z, j):
    x, yy, zz = Z; tot = lambda v: sum(v)
    X, Y, ZZ = tot(x)-x[j], tot(yy)-yy[j], tot(zz)-zz[j]
    S1 = X + Y + ZZ
    XY = tot([x[l]*yy[l] for l in range(5)]) - x[j]*yy[j]
    XZ = tot([x[l]*zz[l] for l in range(5)]) - x[j]*zz[j]
    YZ = tot([yy[l]*zz[l] for l in range(5)]) - yy[j]*zz[j]
    Q2 = X*Y + X*ZZ + Y*ZZ - (XY + XZ + YZ)
    G3 = sum(x[l]*yy[mm]*zz[nn] for l in range(5) for mm in range(5) for nn in range(5) if len({j,l,mm,nn}) == 4)
    return [S1, Q2, G3]
def system(ch):
    V, _ = mats(*ch)
    Z = [[V[r][j] - sum(V[r])/3 for j in range(5)] for r in range(3)]
    aV = lambda j: V[0][j] + V[1][j] + V[2][j]
    e2 = lambda j: V[0][j]*V[1][j] + V[0][j]*V[2][j] + V[1][j]*V[2][j]
    diffs = [aV(1)-aV(0), aV(2)-aV(0), aV(4)-aV(3), e2(1)-e2(0), e2(2)-e2(0), e2(4)-e2(3)]
    F = {j: forms(Z, j) for j in range(5)}
    for i in range(3): diffs += [F[1][i]-F[0][i], F[2][i]-F[0][i], F[4][i]-F[3][i]]
    eqs = set()
    for d in diffs:
        d = sp.expand(d)
        if d != 0:
            for c in sp.Poly(d, *m, *n).coeffs(): eqs.add(sp.expand(c))
    return sorted(eqs - {0}, key=sp.default_sort_key)
# orbit reps of chart (unordered P pair, unordered Q pair)
G = []
for rp in itertools.permutations(range(3)):
    for cp in itertools.permutations(range(3)):
        for qp in ({3: 3, 4: 4}, {3: 4, 4: 3}):
            G.append(lambda p, rp=rp, cp=cp, qp=qp: (rp[p[0]], cp[p[1]] if p[1] < 3 else qp[p[1]]))
seen, reps = set(), []
for pa, pb in itertools.combinations(Ppos, 2):
    for qa, qb in itertools.combinations(Qpos, 2):
        key = (frozenset([pa, pb]), frozenset([qa, qb]))
        if key in seen: continue
        reps.append((pa, pb, qa, qb))
        for g in G: seen.add((frozenset([g(pa), g(pb)]), frozenset([g(qa), g(qb)])))
import os as _os
PORT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))  # .../gct219/port
SING = _os.environ.get('SING', PORT + '/venv-sing/lib/python3.13/site-packages/sage_wheels/bin/Singular')
def gb(eqs, label, to=300, extra=''):
    vs0 = sorted({str(s) for e in eqs for s in e.free_symbols})
    ren = {sp.Symbol(nm): sp.Symbol(f'v{i+1}') for i, nm in enumerate(vs0)}
    P = [str(sp.expand(sp.fraction(sp.together(e.xreplace(ren)))[0])).replace('**', '^') for e in eqs]
    src = f"ring R=0,({','.join(f'v{i+1}' for i in range(len(vs0)))}),dp; ideal I={','.join(P)}; ideal G=slimgb(I); print(size(G)==1 && G[1]==1); print(dim(G)); quit;"
    t0 = time.time(); pr = subprocess.run(['timeout', '--foreground', '-k', '5', str(to), SING, '-q'], input=src, capture_output=True, text=True)
    o = pr.stdout.split()
    r = 'UNIT' if o and o[0] == '1' else (f'dim {o[1]}' if len(o) > 1 else f'TIMEOUT/FAIL rc={pr.returncode}')
    print(label, len(eqs), 'eqs,', len(vs0), 'unknowns:', r, f'{time.time()-t0:.0f}s', flush=True)
    return r
if __name__ == '__main__':
    print(len(reps), 'chart orbit reps', flush=True)
    part = int(sys.argv[1]); res = {}
    for ch in reps[part::2]:
        eqs = system(ch); res[ch] = (eqs, gb(eqs, str(ch)))
    pickle.dump(res, open(f'csL_res{part}.pkl', 'wb'))
