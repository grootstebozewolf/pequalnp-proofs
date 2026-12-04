import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def homog(p, d):
    P = sp.Poly(sp.expand(p), *xs)
    return sp.expand(sum(c*sp.prod([v**k for v, k in zip(xs, m)]) for m, c in zip(P.monoms(), P.coeffs()) if sum(m) == d))
B = sp.Matrix(3, 5, lambda r, j: 1 + x[r, j])
# rows of B: p_r, q_r, s_r are entries; power sums over columns
def col(j): return [B[r, j] for r in range(3)]
def sig(k): return sum(sum(B[r, j]**k for r in range(3)) for j in range(5))
# Use: G_j = per(B without j) = e3 of the "row product" : sum distinct
# perm of 3 x 4 = sum_{distinct l,m,n} B0l B1m B2n
# = (sum_l B0l)(sum_m B1m)(sum_n B2n) - ... inclusion-exclusion on collisions
for j in range(5):
    cols = [k for k in range(5) if k != j]
    r0 = sum(B[0, k] for k in cols); r1 = sum(B[1, k] for k in cols); r2 = sum(B[2, k] for k in cols)
    # collisions: l=m, l=n, m=n
    lm = sum(B[0, k]*B[1, k] for k in cols)  # contributes r2
    ln = sum(B[0, k]*B[2, k] for k in cols)
    mn = sum(B[1, k]*B[2, k] for k in cols)
    lmn = sum(B[0, k]*B[1, k]*B[2, k] for k in cols)
    expr = r0*r1*r2 - lm*r2 - ln*r1 - mn*r0 + 2*lmn
    print(j, sp.expand(expr - Gj[j]) == 0)
