import sympy as sp, itertools
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
S=(2,3,4)
T = sum(x[r, j] for r in range(3) for j in S)
PhiS = sum(x[b, l]*x[c, m] for b, c in itertools.permutations(range(3), 2) for l in S for m in S if l != m)
# is Phi(S) a multiple of T^2?
print("Phi - 2 T^2 == 0:", sp.expand(PhiS - 2*T**2) == 0)
print("Phi:", sp.factor(PhiS))
