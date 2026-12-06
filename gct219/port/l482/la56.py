import sys, sympy as sp
sys.path.insert(0,'/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
import csL
m=sp.symbols('m1 m2'); n=sp.symbols('n1 n2')
for ci in range(18):
    ch=reps[ci]; V,_=csL.mats(*ch)
    aV=lambda j: V[0][j]+V[1][j]+V[2][j]; e2=lambda j: V[0][j]*V[1][j]+V[0][j]*V[2][j]+V[1][j]*V[2][j]
    out=[]
    for (j,k) in ((4,3),):
        for nm,f in (('aV',aV),('e2',e2)):
            dd=sp.expand(f(j)-f(k)); out.append(f'{nm}{j}{k}:{sp.Poly(dd,*m,*n).coeffs() if dd!=0 else 0}')
    print(ci,ch,len(csL.system(ch)),' '.join(map(str,out)),flush=True)
