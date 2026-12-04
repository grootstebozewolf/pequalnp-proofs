import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d)
for j in range(5):
    parts = {d: sp.factor(homog(Gj[j], d)) for d in range(4)}
    print(f"G_{j}:", parts)
print("c0:", {d: sp.factor(homog(c0, d)) for d in range(5)})
