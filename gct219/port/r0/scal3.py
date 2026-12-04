import sympy as sp, itertools, pickle
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
out = pickle.load(open('scal.pkl','rb'))
def Q2del(j):
    cols = [k for k in range(5) if k != j]
    tot = 0
    for a, b in itertools.combinations(range(3), 2):
        for l, m in itertools.permutations(cols, 2):
            tot += x[a, l]*x[b, m]
    return sp.expand(tot)
def rect(rows):
    k = len(rows)
    return sp.expand(sum(sp.prod([x[rows[a], t[a]] for a in range(k)]) for t in itertools.permutations(range(5), k)))
cs = [sum(x[r,j] for r in range(3)) for j in range(5)]
T = sum(cs)
tau = sp.symbols('tau')
P = sp.Poly(out[1], tau)
c1 = P.coeff_monomial(tau); c0 = P.coeff_monomial(1)
print("s1 tau-coeff / (Q0-Q1):", sp.factor(sp.simplify(c1/(Q2del(0)-Q2del(1)))))
r3 = rect([0,1,2])
for nm, cand in {"2(r3 - T Q0)": 2*(r3 - T*Q2del(0)), "-2(r3 - T Q0)": -2*(r3 - T*Q2del(0)), "2 r3": 2*r3}.items():
    print(nm, sp.expand(c0 - cand) == 0)
