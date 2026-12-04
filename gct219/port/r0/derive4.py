import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def G3(j, xx):
    s = 0
    for l, m, n in itertools.product(range(5), repeat=3):
        if j in (l, m, n) or l == m or l == n or m == n: continue
        s += xx[0, l]*xx[1, m]*xx[2, n]
    return sp.expand(s)
y = sp.Matrix(3, 5, lambda r, j: 1 + x[r, j])
for j in range(5):
    d = sp.expand(G3(j, y) - Gj[j])
    print(j, "G3(1+x) - G_j =", d)
S = sp.expand(sum(Gj))
print("sum_j Gj =", sp.factor(S))
# c0 vs something
