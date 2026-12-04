import sympy as sp, itertools, pickle
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
out = pickle.load(open('scal.pkl','rb'))
def rect(rows):
    k = len(rows)
    return sp.expand(sum(sp.prod([x[rows[a], t[a]] for a in range(k)]) for t in itertools.permutations(range(5), k)))
def Gx(j):
    cols = [k for k in range(5) if k != j]
    return sp.expand(sum(sp.prod([x[r, cols[t[r]]] for r in range(3)]) for t in itertools.permutations(range(len(cols)))))
cs = [sum(x[r,j] for r in range(3)) for j in range(5)]
T = sum(cs)
pr = sum(rect(list(p)) for p in itertools.combinations(range(3), 2))
r3 = rect([0,1,2])
tau = sp.symbols('tau')
for d in (2,1,0):
    P = sp.Poly(out[d], tau)
    c1 = P.coeff_monomial(tau); c0 = P.coeff_monomial(1)
    print("s^", d, " tau-coeff / (cs0-cs1):", sp.factor(sp.simplify(c1/(cs[0]-cs[1]))))
    print("      tau-coeff / (Gx0-Gx1):", sp.factor(sp.simplify(c1/(Gx(0)-Gx(1)))) if d==0 else "")
# s^2 constant: pr - T^2 + T*cs_0 ?
c0 = sp.Poly(out[2], tau).coeff_monomial(1)
for name, cand in {"6(pr - T^2 + T cs0)": 6*(pr - T**2 + T*cs[0]), "6(pr - T^2)": 6*(pr-T**2), "-6(pr - T^2 + T cs0)": -6*(pr - T**2 + T*cs[0])}.items():
    print(name, sp.expand(c0 - cand) == 0)
c0 = sp.Poly(out[0], tau).coeff_monomial(1)
print("s0 const / (T*Gx_0):", sp.factor(sp.simplify(c0/(T*Gx(0)))))
