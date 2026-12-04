"""Dim-6 witnesses W1, T2b (u_0 = 3): column-sum map on X = projection of L to rows 1..3."""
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
    Xm = sp.Matrix([[b[r, c] for r in (1, 2, 3) for c in range(5)] for b in basis])
    Cs = sp.Matrix([[sum(b[r, c] for r in (1, 2, 3)) for c in range(5)] for b in basis])
    Rs = sp.Matrix([[sum(b[r, c] for c in range(5)) for r in (1, 2, 3)] for b in basis])
    print(name, "dim X =", Xm.rank(), " rank col-sum(rows1..3) =", Cs.rank(), " rank row-sum(rows 1..3) =", Rs.rank())
