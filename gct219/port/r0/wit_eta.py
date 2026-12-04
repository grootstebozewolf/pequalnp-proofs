"""Which eta (level-set type) do the exact dim-6 u=3 witnesses W1, T2b have?  Also dim of X = image in rows 1..3."""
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
    dimL = sp.Matrix([[b[r, c] for r in range(4) for c in range(5)] for b in basis]).rank()
    for i in range(4):
        others = [r for r in range(4) if r != i]
        U = [[b[i, c] for c in range(5)] for b in basis if all(b[r, c] == 0 for r in others for c in range(5))]
        u = len(sp.Matrix(U).rref()[1]) if U else 0
        if u == 3:
            eQ = sp.Matrix(U).nullspace()
            groups = {}
            for c in range(5):
                groups.setdefault(tuple(sp.nsimplify(v[c]) for v in eQ), []).append(c)
            X = sp.Matrix([[b[r, c] for r in others for c in range(5)] for b in basis]).rank()
            print(name, "row", i, "u=3; eQ basis:", [list(v) for v in eQ], "; level sets:", sorted(groups.values(), key=len, reverse=True), "; dim X =", X)
