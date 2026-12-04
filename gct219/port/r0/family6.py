"""Family 6 (rebuilt after interruption): X = 4-dim subspace of V_S = {x in C^{3x5}: x supported on columns S}.
Chart X = rowspan [I_4 | M] on the coordinates of V_S.  eta = (0,0,1,e3,e4) (ja=0, jb=2).  Row-0 section included (tau).
Full level condition aO(1+t) = 120 on L = U_eta + graph(X)."""
import sympy as sp, itertools, os
e3, e4 = sp.symbols('e3 e4')
eta = [sp.Integer(0), sp.Integer(0), sp.Integer(1), e3, e4]
ja, jb = 0, 2
S = [int(c) for c in os.environ.get("S", "2,3,4").split(",")]
coords = [5 * r + j for r in range(3) for j in S]
dX = 4
PIV = [int(c) for c in os.environ.get("PIV", ",".join(map(str, coords[:4]))).split(",")]
free = [c for c in coords if c not in PIV]
Msym = {(k, c): sp.symbols(f'm{k}_{c}') for k in range(dX) for c in free}
X = []
for k in range(dX):
    vec = [sp.Integer(0)] * 15
    vec[PIV[k]] = sp.Integer(1)
    for c in free: vec[c] = Msym[(k, c)]
    X.append(sp.Matrix(3, 5, lambda r, j: vec[5 * r + j]))
U = sp.Matrix([[1]*5, eta]).nullspace()
basis = []
for vv in U:
    Mm = sp.zeros(4, 5)
    for j in range(5): Mm[0, j] = vv[j]
    basis.append(Mm)
tau = sp.symbols(f'r0:{dX}')
for n, x in enumerate(X):
    Mm = sp.zeros(4, 5)
    for r in range(3):
        for j in range(5): Mm[r + 1, j] = x[r, j]
    T = sum(x)
    Mm[0, ja] += -T - tau[n]
    Mm[0, jb] += tau[n]
    basis.append(Mm)
def aO(Mm):
    return sp.expand(sum(sp.prod([Mm[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4)))
pars = sp.symbols(f'p0:{len(basis)}')
t = sum((pars[k] * basis[k] for k in range(len(basis))), sp.zeros(4, 5))
F = sp.expand(aO(sp.ones(4, 5) + t) - 120)
P = sp.Poly(F, *pars)
eqs = [e for e in dict.fromkeys(sp.expand(c) for c in P.coeffs()) if e != 0]
unk = sorted({s for e in eqs for s in e.free_symbols}, key=str)
tag = f"fam6_S{'-'.join(map(str,S))}_piv{'-'.join(map(str,PIV))}"
with open(tag + ".ms", "w") as f:
    f.write(",".join(str(u) for u in unk) + "\n0\n" + ",\n".join(str(e).replace("**", "^") for e in eqs) + "\n")
print(tag, "unknowns", len(unk), "eqs", len(eqs))
