"""Exact check (sympy, QQ): cubic part C_j(x) = per(x on columns != j), for x supported on a column set S.
Claim:  D_S - C_j = sum_r x_{r j} * Phi_{b c}(S \ {j}),  Phi_{bc}(R) = sum_{l != m in R} x_bl x_cm,
        D_S = sum_{l,m,n in S all distinct} x_0l x_1m x_2n.
Corollaries checked:
 (i)  j not in S  => C_j = D_S.
 (ii) |S| = 3, j in S => C_j = 0   (since S\{j} has 2 columns: no 3 distinct columns).
Hence for |S| = 3 the cubic G-vector is D_S * 1_{S^c}.  If it lies in span(1, eta) for all x in X and D_S !!= 0 on X,
then 1_{S^c} in span(1, eta): eta is constant on S and on S^c, i.e. eta has at most 2 values (S^c has 2 columns)."""
import sympy as sp, itertools
A = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'a{r}{j}'))
cols = list(range(5))
def per_del(M, j):
    Rc = [k for k in cols if k != j]
    return sp.expand(sum(sp.prod([M[r, c[r]] for r in range(3)]) for c in itertools.permutations(Rc, 3)))
def der(M, Rc):
    return sp.expand(sum(M[0, l] * M[1, m] * M[2, n] for l in Rc for m in Rc for n in Rc if len({l, m, n}) == 3))
ok_all = True
for size in (3, 4, 5):
    for S in itertools.combinations(cols, size):
        AA = A.copy()
        for j in cols:
            if j not in S:
                for r in range(3): AA[r, j] = 0
        DS = der(AA, S)
        for j in cols:
            C = per_del(AA, j)
            Rj = [l for l in S if l != j]
            cand = 0
            for r in range(3):
                b, c = [q for q in range(3) if q != r]
                cand += AA[r, j] * sum(AA[b, l] * AA[c, m] for l in Rj for m in Rj if l != m)
            ok = sp.expand(DS - C - cand) == 0
            ok_all &= ok
            if j not in S: ok_all &= sp.expand(C - DS) == 0
            if size == 3 and j in S: ok_all &= (C == 0)
print("all supports, all columns: identity and corollaries hold:", ok_all)
