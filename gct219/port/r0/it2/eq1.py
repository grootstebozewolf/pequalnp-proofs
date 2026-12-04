"""Exact: outside-EQUAL eta position eta = (0,0,1,e3,e4), 3-column support S={2,3,4}.
Membership of G-vector parts in span(1, eta) via 3x3 minors of [1 | eta | vec];  e3, e4 are parameters (unknowns)."""
import sympy as sp, itertools
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); w = sp.symbols('w2:5')   # rows 0,1,2 of block
e3, e4 = sp.symbols('e3 e4')
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], w[j]][r])
S = cols
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
cs = {j: sum(X[r, j] for r in range(3)) for j in cols}
T = sum(cs.values())
PsiS = Psi(cols)
per3 = sum(sp.prod([X[r, p[r]] for r in range(3)]) for p in itertools.permutations(cols, 3))
L = {j: (T if j not in S else T - cs[j]) for j in range(5)}   # but j indexes 0..4 columns; block cols 0,1,2 <-> columns 2,3,4 ; outside columns 0,1
# careful: outside columns are 0,1 -> indices 0,1; block columns index 2,3,4. Map block index j -> column j+2.
Lvec = [T, T] + [T - cs[j] for j in cols]
Qvec = [PsiS, PsiS] + [Psi([k for k in cols if k != j]) for j in cols]
Cvec = [per3, per3, 0, 0, 0]
eta = [0, 0, 1, e3, e4]
def minor_conds(vec):
    M = sp.Matrix(5, 3, lambda i, k: [1, eta[i], vec[i]][k])
    out = []
    for rows in itertools.combinations(range(5), 3):
        m = sp.expand(M[list(rows), :].det())
        if m != 0: out.append(m)
    return out
xs = list(u) + list(v) + list(w)
for nm, vec in (("linear", Lvec), ("quadratic", Qvec), ("cubic", Cvec)):
    mc = minor_conds(vec)
    gb = sp.groebner(mc, e3, e4, *xs, order='grevlex')
    print("=====", nm, "minor conditions:", len(mc))
    for g in gb.exprs: print("    ", sp.factor(g))
