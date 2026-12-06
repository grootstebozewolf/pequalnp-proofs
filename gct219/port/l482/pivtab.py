import sys, sympy as sp
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
import csLBc
d = csLBc.load(int(sys.argv[1])); gens = [e for g in ('cW','pQ','pR','yW') for e in d[g]]
small = [e for e in gens if len(sp.Add.make_args(e)) <= 120]; st = 0
while True:
    hit = None
    for e in sorted(small, key=lambda e: (len(sp.Add.make_args(e)), sp.default_sort_key(e))):
        for v in sorted(e.free_symbols, key=lambda s: (str(s)[0] not in 'lpq', str(s))):
            P = sp.Poly(e, v)
            if P.degree() == 1 and P.coeff_monomial(v).is_number: hit = (v, P.coeff_monomial(v), e); break
        if hit: break
    if not hit: break
    st += 1; v, c, e = hit; print(f'| chart {sys.argv[1]} noND | {st} | {v} | {c} | yes | {len(sp.Add.make_args(e))}-term gen |', flush=True)
    sol = sp.expand(-(sp.Poly(e, v).coeff_monomial(1))/c); small = [x for x in (sp.expand(s.subs(v, sol)) for s in small) if x != 0]
