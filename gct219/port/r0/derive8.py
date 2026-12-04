import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
B = sp.Matrix(3, 5, lambda r, j: 1 + x[r, j])
# aA B r j = B r j - (1/2) rowsum_r
def aA(r, j): return B[r, j] - sum(B[r, k] for k in range(5))/2
def aV(j): return sum(aA(r, j) for r in range(3))
def q(j): return 2*sum(aA(a, j)*aA(b, j) for a, b in itertools.combinations(range(3), 2))
for j in range(5):
    g2 = homog(Gj[j], 2)
    # express g2 via aV? q?
    qq = sp.expand(q(j))
    print(j, "g2 - c*q(j):", [sp.expand(g2 - c*qq) == 0 for c in (sp.Rational(1,2), sp.Rational(-1,2), 1, -1)])
    # maybe g2 = alpha * q + beta * (something linear)^2
