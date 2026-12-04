import pickle, sympy as sp, itertools
Gj, c0, Ubasis = pickle.load(open('derive.pkl','rb'))
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
xs = list(x)
def per4x5(M):
    return sp.expand(sum(sp.prod([M[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4)))
# c0 = perm of matrix with row0 = 1, other rows 1+x, minus 120
M = sp.zeros(4, 5)
for j in range(5): M[0, j] = 1
for r in range(3):
    for j in range(5): M[r+1, j] = 1 + x[r, j]
c0b = sp.expand(per4x5(M) - 120)
print("c0 matches:", sp.expand(c0b - c0) == 0)
# 4x5 permanent with one row all ones: = 2 * (sum over injections 3 -> 5 of products)? Number of choices for the row0 column: 2 remaining columns, but only if...
# perm(all-ones row0, B) = sum_{j} per(B without column j) over? Let B be 3x5. For each injection e, row0 picks e(0) any, product includes 1.
# sum_{injections rows0..3} = sum_{j} sum_{injections of other rows into columns != j}
# For 3 rows into 4 columns, #injections = P(4,3)=24, per of 3x4 = sum of products.
def per3(B, cols):
    return sp.expand(sum(sp.prod([B[r, cols[p[r]]] for r in range(3)]) for p in itertools.permutations(range(4), 3)))
B = sp.Matrix(3, 5, lambda r, j: 1 + x[r, j])
tot = 0
for j in range(5):
    cols = [k for k in range(5) if k != j]
    tot += per3(B, cols)
print("c0 + 120 == sum_j per3(B without j):", sp.expand(tot - (c0 + 120)) == 0)
# elementary symmetric of columns? Let's express via column sums of B
