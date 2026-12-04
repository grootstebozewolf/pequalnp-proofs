"""Independent dimension check of V = {x in cs=0 (6-dim): B_2 = B_3 = B_4 = 0} (outside-different case).
V is a cone. dim V = 3  <=>  V cut by 3 random linear forms and one affine normalisation (random linear form = 1) is empty,
while with 2 random linear forms + normalisation it is nonempty. Writes msolve inputs (QQ)."""
import sympy as sp, itertools, random
random.seed(20261204)
u = sp.symbols('u2:5'); v = sp.symbols('v2:5'); vs = list(u) + list(v)
cols = (0, 1, 2)
X = sp.Matrix(3, 3, lambda r, j: [u[j], v[j], -u[j]-v[j]][r])
def Psi(R): return sum(X[b, l]*X[c, m] for b, c in itertools.combinations(range(3), 2) for l in R for m in R if l != m)
B = [sp.expand(Psi(cols) - Psi([k for k in cols if k != j])) for j in cols]
def rl(): return sum(random.randint(-9, 9)*w for w in vs)
for k in (2, 3):
    gens = B + [rl() for _ in range(k)] + [rl() - 1]
    open(f"dim_k{k}.ms", "w").write(",".join(map(str, vs)) + "\n0\n" + ",\n".join(str(sp.expand(g)).replace("**", "^") for g in gens) + "\n")
print("written")
