import sympy as sp, sys
fn=sys.argv[1]; p=int(sys.argv[2])
txt=open(fn).read().split("\n")
vars_=txt[0].split(",")
polys=[q for q in "\n".join(txt[2:]).split(",\n") if q.strip()]
V=sp.symbols(vars_)
P=[sp.expand(sp.sympify(q.replace("^","**"))) for q in polys]
G=sp.groebner(P,*V,order='grevlex',modulus=p)
print("GB length",len(G.exprs),"unit:",list(G.exprs)==[1], flush=True)
