"""Cubic component C_j(x) = per(x on columns != j).  Express C_j - C_k through the three rows u,v,w of x."""
import sympy as sp, itertools
u = sp.symbols('u0:5'); v = sp.symbols('v0:5'); w = sp.symbols('w0:5')
rows = [list(u), list(v), list(w)]
def C(j):
    cols = [k for k in range(5) if k != j]
    return sp.expand(sum(sp.prod([rows[r][cols[t[r]]] for r in range(3)]) for t in itertools.permutations(range(4))))
d = sp.expand(C(0) - C(1))
Pd = sp.Poly(d, u[0], v[0], w[0], u[1], v[1], w[1])
for m, co in zip(Pd.monoms(), Pd.coeffs()):
    print(m, ":", sp.factor(co))
