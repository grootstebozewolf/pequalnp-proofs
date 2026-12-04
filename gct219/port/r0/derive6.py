import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
# column permanental sums
def s1(j): return sum(x[r, j] for r in range(3))
def s2(j): return sum(x[a, j]*x[b, j] for a, b in itertools.combinations(range(3), 2))
def s3(j): return x[0, j]*x[1, j]*x[2, j]
S1 = sum(s1(j) for j in range(5)); S2 = sum(s2(j) for j in range(5)); S3 = sum(s3(j) for j in range(5))
for j in range(1):
    g1 = homog(Gj[j], 1); g2 = homog(Gj[j], 2); g3 = homog(Gj[j], 3)
    print("g1:", sp.factor(g1), " ; 6(S1 - s1_j) =", sp.factor(6*(S1 - s1(j))))
    print("g2:", sp.factor(g2))
    print("cand 2(S1-s1)(S1) - ... ")
# total sum of entries
