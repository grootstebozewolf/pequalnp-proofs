from model import *
import pickle, itertools, sys
certs = pickle.load(open('certs12.pkl','rb'))
DEG={'cW':1,'pQ':2,'pR':3,'yW':4,'Q1':1,'R1':2,'Y1':3}
n = lambda x: len(sp.Add.make_args(sp.expand(x))) if x != 0 else 0
T = [[sp.Symbol(f'T{i}_{j}') for j in range(5)] for i in range(4)]
cache={}
def mons(name,m):
    if (name,m) not in cache:
        P=sp.expand(form(name,m,T)); cache[(name,m)]=[[ (int(str(s)[1]),int(str(s)[3])) for s,e in mon.as_powers_dict().items() if str(s).startswith('T') for _ in range(int(e))] for mon in sp.Add.make_args(P)]
    return cache[(name,m)]
def costs(pt,k):
    c=pats[pt]; e,s,(l0,l1,p0,q0,p1,q1)=vars_k(k)
    M0=MSF(c,e,s,l0,l1,p0,q0,p1,q1,1,0); M1=MSF(c,e,s,l0,l1,p0,q0,p1,q1,0,1)
    sz=[[(n(M0[i][j]),n(M1[i][j])) for j in range(5)] for i in range(4)]
    out={}
    for key in certs[(pt,k)]:
        if key=='w': continue
        name,m,i=key; d=DEG[name]; tot=0
        for fs in mons(name,m):
            for sel in itertools.combinations(range(d),i):
                p=1
                for idx,(r,cc) in enumerate(fs): p*=sz[r][cc][0 if idx in sel else 1]
                tot+=p
        out[key]=tot
    return out
if __name__=='__main__':
    print(costs('www',0))
