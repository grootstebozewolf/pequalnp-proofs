import pickle, sympy as sp
from model import *
src = {('www',0):('www',0),('www',1):('www',1),('www',2):('www',2),('wwW',0):('wwW',0),('wwW',1):('wWw',2),('wwW',2):('wwW',2),
       ('Www',0):('Www',0),('Www',1):('Www',1),('Www',2):('Www',1),('wWw',0):('wwW',0),('wWw',1):('wwW',2),('wWw',2):('wWw',2)}
sw = {sp.Symbol('e1'): sp.Symbol('e2'), sp.Symbol('e2'): sp.Symbol('e1'), sp.Symbol('s1'): sp.Symbol('s2'), sp.Symbol('s2'): sp.Symbol('s1')}
mswap = {0: 1, 1: 0, 2: 2, None: None}
final = {}
for (pt, k), (sp_, sk) in src.items():
    C = pickle.load(open(f'cert_{sp_}{sk}.pkl', 'rb'))
    keys = ['w'] + [g[0] for g in C['G']]
    mult = {keys[i]: sp.sympify(m) for i, m in C['mult'].items()}
    if (pt, k) != (sp_, sk):  # swap cols 1,2
        assert {pt, sp_} == {'wwW', 'wWw'} or pt == sp_ == 'Www'
        mult = {(kk if kk == 'w' else (kk[0], mswap[kk[1]], kk[2])): m.xreplace(sw) for kk, m in mult.items()}
    G = {g[0]: g[2] for g in coeffgens(pt, k)}
    tot = sum(m*(w**2+w+1 if kk == 'w' else G[kk]) for kk, m in mult.items())
    ok = sp.expand(tot - 1) == 0
    prods = sum(len(sp.Add.make_args(sp.expand(m)))*len(sp.Add.make_args(w**2+w+1 if kk == 'w' else G[kk])) for kk, m in mult.items())
    print(pt, k, 'from', sp_, sk, 'exact', ok, 'gens', len(mult), 'products', prods, flush=True)
    assert ok
    final[(pt, k)] = {kk: str(m) for kk, m in mult.items()}
pickle.dump(final, open('certs12.pkl', 'wb'))
