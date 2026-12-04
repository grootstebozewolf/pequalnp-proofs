"""Item 2 (exact, sympy over QQ): homogeneous parts of aO(s + t) for t = (r0 ; x), x = 3x5 block supported on S={2,3,4}.
Section r0 = (-T - tau) e_ja + tau e_jb, both eta-normalized cases: (ja,jb)=(0,1) [eta=(0,1,e2,e3,e4)] and (0,2) [eta=(0,0,1,e3,e4)]."""
import sympy as sp, itertools
s, tau = sp.symbols('s tau')
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
def setup(ja, jb, support=True):
    r0 = [0]*5
    T = sum(x[r, j] for r in range(3) for j in range(5))
    r0[ja] += -T - tau; r0[jb] += tau
    A = sp.zeros(4, 5)
    for j in range(5): A[0, j] = r0[j]
    for rr in range(3):
        for j in range(5):
            A[rr + 1, j] = x[rr, j] if (not support or j in (2, 3, 4)) else 0
    As = A + s*sp.ones(4, 5)
    tot = sum(sp.prod([As[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4))
    P = sp.Poly(sp.expand(tot - 120*s**4), s)
    return {m[0]: sp.expand(c) for m, c in zip(P.monoms(), P.coeffs())}, T
supp = {x[r, j]: 0 for r in range(3) for j in (0, 1)}
def per3(M):
    return sp.expand(sum(sp.prod([M[r, c[r]] for r in range(3)]) for c in itertools.permutations((2, 3, 4), 3)))
for ja, jb in ((0, 1), (0, 2)):
    co, T = setup(ja, jb)
    print("===== section ja,jb =", ja, jb)
    for d in (3, 2, 1, 0):
        v = sp.expand(co[d].subs(supp))
        P = sp.Poly(v, tau)
        print(" s^", d, "deg tau", P.degree())
        for m, c in zip(P.monoms(), P.coeffs()):
            print("    tau^", m[0], ":", sp.factor(c))
