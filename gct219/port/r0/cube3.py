"""Verify:  C_j - C_k = sum_{rows a} (a_k - a_j) * Phi_{other two rows}(complement of {j,k})."""
import sympy as sp, itertools
u = sp.symbols('u0:5'); v = sp.symbols('v0:5'); w = sp.symbols('w0:5')
ROW = [u, v, w]
def C(j):
    cols = [k for k in range(5) if k != j]
    return sp.expand(sum(sp.prod([ROW[r][cols[t[r]]] for r in range(3)]) for t in itertools.permutations(range(4))))
def Phi(a, b, R):
    return sp.expand(sum(ROW[a][l]*ROW[b][m] for l in R for m in R if l != m))
ok = True
for j, k in itertools.combinations(range(5), 2):
    R = [l for l in range(5) if l not in (j, k)]
    rhs = (u[k]-u[j])*Phi(1,2,R) + (v[k]-v[j])*Phi(0,2,R) + (w[k]-w[j])*Phi(0,1,R)
    ok &= sp.expand(C(j) - C(k) - rhs) == 0
print("identity holds for all pairs:", ok)
