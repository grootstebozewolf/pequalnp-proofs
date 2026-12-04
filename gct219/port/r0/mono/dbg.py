import itertools, sympy as sp
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm(A):
    return sp.expand(sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in PERMS))
basis, eta, lams, (ja, jb) = ubasis("(3,1,1)")
z = sp.symbols("z0:3"); s = sp.symbols("s0:3"); c = sp.symbols("c")
jstar = 1
t = sp.zeros(4, 5)
for l in range(3):
    for j in range(5): t[0, j] += s[l]*basis[l][j]
for r in range(3):
    t[r+1, jstar] += c*z[r]
t[0, jstar] += c*(-sum(z))
Q = perm(sp.ones(4, 5) + t) - 120
print("Q =", sp.factor(Q))
# also check W1 extra: column 2, rows (0,-1),(1,1) etc.
