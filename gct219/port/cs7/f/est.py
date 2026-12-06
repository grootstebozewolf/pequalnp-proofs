from model import *
import itertools
c = pats['wwW']; e, s, (l0,l1,p0,q0,p1,q1) = vars_k(1)
t = MSF(c, e, s, l0, l1, p0, q0, p1, q1, 1, 2)
t = [[sp.expand(x) for x in row] for row in t]
n = lambda x: len(sp.Add.make_args(x)) if x != 0 else 0
print('entry sizes', [[n(x) for x in row] for row in t])
def cost(prods): return sum(eval('*'.join(str(n(f)) for f in fs)) for fs in prods)
pRp = [(t[a][j],t[b][l],t[cc][m]) for j in range(5) for l in range(5) for m in range(5) if len({j,l,m})==3 for a in range(4) for b in range(4) for cc in range(4) if a<b<cc]
yWp = [(t[0][j],t[1][l],t[2][m],t[3][n_]) for j in range(5) for l in range(5) for m in range(5) for n_ in range(5) if len({j,l,m,n_})==4]
print('pR naive cost', cost(pRp), 'yW', cost(yWp))
for nm,f in (('pR',pR),('yW',yW),('pQ',pQ)):
    print(nm, 'expanded terms', n(sp.expand(f(t))))
