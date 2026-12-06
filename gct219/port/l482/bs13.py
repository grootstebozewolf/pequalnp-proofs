"""Back-substitution + exact sympy check for cof13.py certificates: 1 = sum C_i g_i over the ORIGINAL gens
(csLBc cW,pQ,pR,yW + z1*NA-1, z2*NB-1), checks the Rabinowitsch cofactors are nonzero."""
import sys, os, json, time, sympy as sp
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + '/r0/xsl5/cs'); import csLBc
tag = sys.argv[1]; t0 = time.time()
_j = json.load(open(f'cof_{tag}_in.json')); G = [csLBc._parse(t) for t in _j['gens']]; subs = [(csLBc._parse(v), csLBc._parse(e)) for v, e in _j['subs']]; N = len(G)
syms = sorted({s for e in G for s in e.free_symbols}, key=str); loc = {str(s): s for s in syms}
P = lambda x: sp.expand(sp.sympify(x.replace('^', '**'), locals=loc))
small = [(i, e) for i, e in enumerate(G) if len(sp.Add.make_args(e)) <= 120]; piv = []
while True:
    hit = None
    for i, e in sorted(small, key=lambda t: (len(sp.Add.make_args(t[1])), sp.default_sort_key(t[1]))):
        for v in sorted(e.free_symbols, key=lambda s: (str(s)[0] not in 'lpq', str(s))):
            if str(v)[0] == 'z': continue
            Pp = sp.Poly(e, v)
            if Pp.degree() == 1 and Pp.coeff_monomial(v).is_number: hit = (i, v, Pp.coeff_monomial(v), sp.expand(-Pp.coeff_monomial(1)/Pp.coeff_monomial(v))); break
        if hit: break
    if not hit: break
    piv.append(hit); i0, v, c, ex = hit; small = [(i, x) for i, x in ((i, sp.expand(s.subs(v, ex))) for i, s in small) if x != 0]
assert [(v, ex) for _, v, _, ex in piv] == subs, 'pivot replay differs'
parts = open(f'cof_{tag}.txt').read().split('####\n')
g1 = P(parts[0].strip()); Jr = [P(x) for x in parts[1].split('\n') if x.strip()]; Cm = [P(x) for x in parts[2].split('\n') if x.strip()]
assert len(Jr) == N == len(Cm) and g1.is_number and g1 != 0
ell = []
def divseq(f, upto):
    qs = []
    for v, e in ell[:upto]:
        f2 = sp.expand(f.subs(v, e)); diff = sp.expand(f - f2)
        q, r = sp.div(diff, v - e, v) if diff != 0 else (0, 0)
        assert sp.expand(r) == 0; qs.append(sp.expand(q)); f = f2
    return f, qs
L = []
def addto(acc, Lk, m):
    for i, c in Lk.items(): acc[i] = sp.expand(acc.get(i, 0) + m*c)
for k, (i0, v, c, ex) in enumerate(piv):
    f, qs = divseq(G[i0], k); assert sp.expand(f - c*(v - ex)) == 0
    acc = {i0: sp.Rational(1)/c}
    for j, q in enumerate(qs):
        if q != 0: addto(acc, L[j], -q/c)
    L.append(acc); ell.append((v, ex))
C = {}
K = len(piv)
for i in range(N):
    if Cm[i] == 0: continue
    f, qs = divseq(G[i], K); assert sp.expand(f - Jr[i]) == 0, f'reduced gen mismatch {i}'
    m = Cm[i]/g1; C[i] = sp.expand(C.get(i, 0) + m)
    for j, q in enumerate(qs):
        if q != 0: addto(C, L[j], -m*q)
red_used = sum(1 for c in Cm if c != 0); red_terms = sum(len(sp.Add.make_args(c)) for c in Cm if c != 0)
red_md = max(sp.Poly(c, *syms).total_degree() for c in Cm if c != 0); red_mx = max(len(sp.Add.make_args(c)) for c in Cm if c != 0)
print(f'reduced-coordinate cert: {red_used}/{N} used, total terms {red_terms}, max terms {red_mx}, max deg {red_md}; Rabinowitsch cofactors (reduced) nonzero: {Cm[N-2] != 0}, {Cm[N-1] != 0}', flush=True)
tot = sp.expand(sum(C[i]*G[i] for i in C) - 1)
nz = {i: c for i, c in C.items() if c != 0}
nt = sum(len(sp.Add.make_args(c)) for c in nz.values()); mx = max(len(sp.Add.make_args(c)) for c in nz.values())
md = max(sp.Poly(c, *syms).total_degree() for c in nz.values())
print(f'CHECK expand(sum C_i g_i - 1) == 0 over QQ: {tot == 0} | {len(nz)}/{N} gens used, total terms {nt}, max terms {mx}, max deg {md}', flush=True)
print(f'Rabinowitsch gens g[{N-2}] = {G[N-2]}, g[{N-1}] = {G[N-1]}; cofactors nonzero: {(N-2) in nz}, {(N-1) in nz}; {time.time()-t0:.0f}s', flush=True)
if tot == 0: json.dump({'gens': [str(e) for e in G], 'nonzero_cofactors': [str(x) for x in nz]}, open(f'cert_{tag}.json', 'w'))
