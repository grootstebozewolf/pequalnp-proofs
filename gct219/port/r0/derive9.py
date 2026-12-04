import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
B = sp.Matrix(3, 5, lambda r, j: 1 + x[r, j])
def aA(r, j): return B[r, j] - sum(B[r, k] for k in range(5))/2
def aV(j): return sp.expand(sum(aA(r, j) for r in range(3)))
def q(j): return sp.expand(2*sum(aA(a, j)*aA(b, j) for a, b in itertools.combinations(range(3), 2)))
# express each degree part of Gj[j] in terms of aV(j), q(j) and global quantities
j = 0
for d in range(4):
    print(d, sp.factor(homog(Gj[j], d)))
print("aV0:", sp.factor(aV(0)))
print("q0:", sp.factor(q(0)))
# difference G_j - G_k 
for k in range(1,5):
    print("G0-G%d deg1:"%k, sp.factor(homog(Gj[0]-Gj[k],1)), " deg2:", sp.factor(homog(Gj[0]-Gj[k],2)))
