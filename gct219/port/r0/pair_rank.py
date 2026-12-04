"""Row-pair rank p(L,0,r) for L = U_eta (+) graph(X):  p = dim( image of L under (row0, row r) ).
Rows 1,2,3 of L are rows of X (the U part is 0 there), so image = { (w + r(x))_row0 , x_row r }."""
import sympy as sp, itertools
a = sp.symbols("a0:6")
Ws = {}
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
Ws["W1"] = t
t = sp.zeros(4, 5)
t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
Ws["T2b"] = t
for name, t in Ws.items():
    basis = [sp.Matrix(4, 5, lambda r, c: sp.diff(t[r, c], s)) for s in a]
    out = {}
    for i, j in itertools.combinations(range(4), 2):
        out[f"{i}{j}"] = sp.Matrix([[b[r, c] for r in (i, j) for c in range(5)] for b in basis]).rank()
    sing = [sp.Matrix([[b[r, c] for c in range(5)] for b in basis]).rank() for r in range(4)]
    print(name, "pair ranks", out, " single-row projection ranks", sing)
