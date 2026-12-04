import sympy as sp, sys
txt=open("fam6_S2-3-4_piv2-3-4-7.ms").read().split("\n")
vars_=txt[0].split(",")
polys=[p for p in "\n".join(txt[2:]).split(",\n") if p.strip()]
V=sp.symbols(vars_)
P=[sp.expand(sp.sympify(p.replace("^","**"))) for p in polys]
order=sys.argv[1] if len(sys.argv)>1 else 'grevlex'
G=sp.groebner(P,*V,order=order,domain=sp.QQ)
print("GB length",len(G.exprs),"unit:",list(G.exprs)==[1])
for g in G.exprs[:30]:
    print("  ",g if len(str(g))<200 else str(g)[:200]+"...")
