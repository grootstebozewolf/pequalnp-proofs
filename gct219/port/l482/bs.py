"""Back-substitution for the chart-0 trace replay: from tr_lin.txt (a_20 linear element h = sum t_i J10_i) and tr_main.txt
(1 = sum c_i J11_i) build C_i with 1 = sum C_i g_i over the ORIGINAL generators (csLBc_eqs0 cW,pQ,pR,yW), verify in sympy exactly."""
import sys, pickle, time, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
import csLBc
t0 = time.time()
d = csLBc.load(0); G = [e for g in ('cW','pQ','pR','yW') for e in d[g]]; N = len(G)
syms = sorted({s for e in G for s in e.free_symbols}, key=str); loc = {str(s): s for s in syms}
P = lambda x: sp.expand(sp.sympify(x.replace('^', '**'), locals=loc))
# replay the pivot loop with indices
small = [(i, e) for i, e in enumerate(G) if len(sp.Add.make_args(e)) <= 120]; piv = []
while True:
    hit = None
    for i, e in sorted(small, key=lambda t: (len(sp.Add.make_args(t[1])), sp.default_sort_key(t[1]))):
        for v in sorted(e.free_symbols, key=lambda s: (str(s)[0] not in 'lpq', str(s))):
            Pp = sp.Poly(e, v)
            if Pp.degree() == 1 and Pp.coeff_monomial(v).is_number: hit = (i, v, Pp.coeff_monomial(v), sp.expand(-Pp.coeff_monomial(1)/Pp.coeff_monomial(v))); break
        if hit: break
    if not hit: break
    piv.append(hit); i0, v, c, ex = hit; small = [(i, x) for i, x in ((i, sp.expand(s.subs(v, ex))) for i, s in small) if x != 0]
subs = pickle.load(open('tr_subs.pkl', 'rb'))
assert [(v, ex) for _, v, _, ex in piv] == subs, 'pivot replay differs'
print('pivots', [(i, str(v), c) for i, v, c, _ in piv], flush=True)
def rd(fn):
    parts = open(fn).read().split('####\n'); return parts[0].strip(), [P(x) for x in parts[1].split('\n') if x.strip()], [P(x) for x in parts[2].split('\n') if x.strip()]
hs, J10, T = rd('tr_lin.txt'); h = P(hs)
g1s, J11, Cm = rd('tr_main.txt'); g1 = P(g1s)
assert len(J10) == N == len(J11)
ell = []  # (v, e) in order; ell_k = v - e
def divseq(f, upto):
    qs = []
    for v, e in ell[:upto]:
        f2 = sp.expand(f.subs(v, e)); diff = sp.expand(f - f2)
        q, r = sp.div(diff, v - e, v) if diff != 0 else (0, 0)
        assert sp.expand(r) == 0; qs.append(sp.expand(q)); f = f2
    return f, qs
L = []  # L[k]: dict gen-index -> cofactor, ell_k = sum L[k][i] G[i]
def addto(acc, Lk, m):
    for i, c in Lk.items(): acc[i] = sp.expand(acc.get(i, 0) + m*c)
for k, (i0, v, c, ex) in enumerate(piv):
    f, qs = divseq(G[i0], k)
    assert sp.expand(f - c*(v - ex)) == 0
    acc = {i0: sp.Rational(1)/c}
    for j, q in enumerate(qs):
        if q != 0: addto(acc, L[j], -q/c)
    L.append(acc); ell.append((v, ex))
print('ell_1..10 done', f'{time.time()-t0:.0f}s', flush=True)
# J10 check and quotients
Q10 = []
for i in range(N):
    f, qs = divseq(G[i], 10); assert sp.expand(f - J10[i]) == 0, f'J10 mismatch {i}'; Q10.append(qs)
lc = sp.Poly(h).coeffs()[0]; v11 = sp.Symbol('a_20'); e11 = sp.expand(v11 - h/lc)
assert sp.Poly(h, v11).degree() == 1 and sp.Poly(h, v11).coeff_monomial(v11) == lc
acc = {}
for i in range(N):
    if T[i] != 0:
        acc[i] = sp.expand(acc.get(i, 0) + T[i]/lc)
        for j, q in enumerate(Q10[i]):
            if q != 0: addto(acc, L[j], -T[i]*q/lc)
L.append(acc); ell.append((v11, e11))
print('ell_11 done', f'{time.time()-t0:.0f}s', flush=True)
C = {}
for i in range(N):
    if Cm[i] == 0: continue
    f, qs = divseq(G[i], 11); assert sp.expand(f - J11[i]) == 0, f'J11 mismatch {i}'
    m = Cm[i]/g1; C[i] = sp.expand(C.get(i, 0) + m)
    for j, q in enumerate(qs):
        if q != 0: addto(C, L[j], -m*q)
print('assembled', f'{time.time()-t0:.0f}s', flush=True)
tot = sp.expand(sum(C[i]*G[i] for i in C) - 1)
nz = {i: c for i, c in C.items() if c != 0}
nt = sum(len(sp.Add.make_args(c)) for c in nz.values()); md = max(sp.Poly(c, *syms).total_degree() for c in nz.values())
prod = sum(len(sp.Add.make_args(c))*len(sp.Add.make_args(G[i])) for i, c in nz.items())
print('CHECK expand(sum C_i g_i - 1) == 0:', tot == 0, f'| {len(nz)}/{N} gens used, {nt} cofactor terms, max cofactor deg {md}, products {prod}, {time.time()-t0:.0f}s', flush=True)
used_z = any(str(s).startswith('z') for c in nz.values() for s in c.free_symbols)
print('rank/ND variables used:', used_z)
if tot == 0: pickle.dump((G, nz, [(str(v), str(e)) for v, e in ell]), open('cert_chart0.pkl', 'wb'))
