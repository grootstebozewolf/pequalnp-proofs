from model import *
a=sp.symbols('a1 a2 a3'); b=sp.symbols('b1 b2 b3'); c=sp.symbols('c1 c2 c3')
kj=lambda s,p,q:[s+p+q,s+w*p+(-1-w)*q,s+(-1-w)*p+w*q]
u,v,x=kj(*a),kj(*b),kj(*c)
dd=u[0]*(v[1]*x[2]+v[2]*x[1])+u[1]*(v[0]*x[2]+v[2]*x[0])+u[2]*(v[0]*x[1]+v[1]*x[0])
print(sp.expand(dd-P7dP(*a,*b,*c))==0)
