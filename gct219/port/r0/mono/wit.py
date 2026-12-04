"""Extract the W1 / T2b decomposition L = U_eta + span(v_1..v_3) and eta."""
import itertools, sympy as sp
def perm(A):
    return sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4))
a = sp.symbols("a0:6")
W_ = {}
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
W_["W1"] = t
t = sp.zeros(4, 5)
t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
W_["T2b"] = t
for name, t in W_.items():
    basis = [sp.Matrix(4, 5, lambda r, c: sp.diff(t[r, c], s)) for s in a]
    U = [b for b in basis if all(b[r, c] == 0 for r in (1, 2, 3) for c in range(5))]
    X = [b for b in basis if not all(b[r, c] == 0 for r in (1, 2, 3) for c in range(5))]
    Um = sp.Matrix([[b[0, c] for c in range(5)] for b in U])
    eQ = Um.nullspace()
    print(name, "dim U =", len(U), " #extra basis =", len(X))
    print("  U basis:", [[b[0, c] for c in range(5)] for b in U])
    print("  eQ basis:", [list(v) for v in eQ])
    for b in X:
        print("  extra:", [[b[r, c] for c in range(5)] for r in range(4)])
