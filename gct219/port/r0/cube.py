"""Cubic (top-degree) component of G:  C_j(x) = per(x restricted to columns != j), 3x4 permanent.
Differences C_j - C_k.  Rows of x: p (row 1), q (row 2), r0 = s - p - q (row 0), s = column sums."""
import sympy as sp, itertools
s = sp.symbols('s0:5'); p = sp.symbols('p0:5'); q = sp.symbols('q0:5')
rows = [[s[k] - p[k] - q[k] for k in range(5)], list(p), list(q)]
def C(j):
    cols = [k for k in range(5) if k != j]
    return sp.expand(sum(sp.prod([rows[r][cols[t[r]]] for r in range(3)]) for t in itertools.permutations(range(4))))
d = sp.expand(C(0) - C(1))
Pd = sp.Poly(d, s[0], p[0], q[0], s[1], p[1], q[1])
for m, co in zip(Pd.monoms(), Pd.coeffs()):
    print(m, ":", sp.factor(co))
