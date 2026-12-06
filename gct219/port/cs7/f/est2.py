from model import *
import pickle, itertools
certs = pickle.load(open('certs12.pkl','rb'))
n = lambda x: len(sp.Add.make_args(sp.expand(x))) if x != 0 else 0
def prods(name, m, X):
    # list of factor tuples (row,col) for the form's monomials (generic)
    T = [[sp.Symbol(f'T{i}_{j}') for j in range(5)] for i in range(4)]
    P = sp.expand(form(name, m, T))
    return [ [ (int(str(s)[1]), int(str(s)[3])) for s, e in mon.as_powers_dict().items() if str(s).startswith('T') for _ in range(int(e))] for mon in sp.Add.make_args(P)]
cache = {}
tot_all = 0
for (pt, k), mult in certs.items():
    c = pats[pt]; e, s, (l0,l1,p0,q0,p1,q1) = vars_k(k)
    M0 = MSF(c, e, s, l0, l1, p0, q0, p1, q1, 1, 0); M1 = MSF(c, e, s, l0, l1, p0, q0, p1, q1, 0, 1)
    sz = [[ (n(M0[i][j]), n(M1[i][j])) for j in range(5)] for i in range(4)]
    tot = 0
    for key in mult:
        if key == 'w': continue
        name, m, i = key
        if (name, m) not in cache: cache[(name, m)] = prods(name, m, None)
        d = {'cW':1,'pQ':2,'pR':3,'yW':4,'Q1':1,'R1':2,'Y1':3}[name]
        # polarized piece i: choose i factors from M0, d-i from M1
        for fs in cache[(name, m)]:
            for sel in itertools.combinations(range(d), i):
                p = 1
                for idx, (r, cc) in enumerate(fs): p *= sz[r][cc][0 if idx in sel else 1]
                tot += p
    print(pt, k, 'used gens', len(mult)-1, 'est ring products', tot, 'max entry', max(max(a, b) for row in sz for a, b in row))
    tot_all += tot
print('total', tot_all)
