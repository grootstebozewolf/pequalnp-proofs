"""Step 4 calibration: exact u_i for known 6-dim 4x5 witnesses.
W1 = r13/wit_u3.py witness (row 0 sum0 & t(0,2)=0) + (column 2, column sum 0).
T2a = row 0 (incl. corner) + column 0 below corner, column sum 0   [corner given to the row]
T2b = row 0 without corner + column 0 (incl. corner), column sum 0  [corner given to the column]
All exact (sympy, QQ)."""
import itertools, sympy as sp
def perm(A):
    return sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4))
def analyze(name, t, params):
    A = sp.ones(4, 5) + t
    ok = sp.expand(perm(A) - 120) == 0
    basis = [sp.Matrix(4, 5, lambda i, j: sp.diff(t[i, j], s)) for s in params]
    Bm = sp.Matrix([list(b) for b in basis]); dim = Bm.rank()
    def u(i):
        rows = [r for r in range(4) if r != i]
        return dim - sp.Matrix([[b[r, c] for r in rows for c in range(5)] for b in basis]).rank()
    us = [u(i) for i in range(4)]
    pr = {f"{i}{j}": sp.Matrix([[b[r, c] for r in (i, j) for c in range(5)] for b in basis]).rank()
          for i in range(4) for j in range(i + 1, 4)}
    # column projection ranks on the "W" side are not defined here; report u and pair ranks
    print(f"{name}: F==120 identical: {ok}; dim {dim}; u = {tuple(us)}; pair ranks {pr}")
    return ok, dim, us

a = sp.symbols("a0:6")
# W1
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
analyze("W1 (notes l.645)", t, a)
# T2a: row 0 full incl corner (0,0): 5 entries sum 0 -> 4 params; column 0 rows 1..3: 3 entries sum 0 -> 2 params
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2], a[3]; t[0, 4] = -(a[0] + a[1] + a[2] + a[3])
t[1, 0], t[2, 0] = a[4], a[5]; t[3, 0] = -(a[4] + a[5])
analyze("T2a row0(+corner)+col0(rows1-3, sum0)", t, a)
# T2b: row 0 without corner (4 entries sum 0 -> 3 params); column 0 incl corner: 4 entries sum 0 -> 3 params
t = sp.zeros(4, 5)
t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
analyze("T2b row0(-corner)+col0(incl corner, sum0)", t, a)
