import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
c = sp.symbols('c0:5')
sub = {}
for j in range(5):
    sub[x[0, j]] = c[j] - x[1, j] - x[2, j]
for j in range(5):
    for d in range(4):
        print(j, d, sp.factor(homog(Gj[j], d).subs(sub)))
for d in range(5):
    print("c0", d, sp.factor(homog(c0, d).subs(sub)))
