import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
def per_del(j):
    cols = [k for k in range(5) if k != j]
    s = 0
    for pm in itertools.permutations(cols):
        s += x[0, pm[0]]*x[1, pm[1]]*x[2, pm[2]]
    return sp.expand(s)
for j in range(2):
    d3 = homog(Gj[j], 3)
    print(j, "G_j deg3 == per_del?", sp.expand(d3 - per_del(j)) == 0, " ratio:", sp.simplify(d3 / per_del(j)) if per_del(j) != 0 else None)
S = sp.expand(sum(Gj))
print("sum_j G_j degrees:", sorted({sum(m) for m in sp.Poly(S, *xs).monoms()}))
