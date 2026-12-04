"""Identify closed forms of the s^2 and s^1 scalar conditions (3-column support S={2,3,4}), exact sympy."""
import sympy as sp, itertools
s, tau, lam = sp.symbols('s tau lam')
x = sp.Matrix(3, 5, lambda r, j: sp.symbols(f'x{r}{j}'))
S = (2, 3, 4)
T = sum(x[r, j] for r in range(3) for j in S)
cs = {j: sum(x[r, j] for r in range(3)) for j in range(5)}
rs = {r: sum(x[r, j] for j in S) for r in range(3)}
def Phi(R, rows=(0,1,2)):
    return sum(x[b, l]*x[c, m] for b, c in itertools.permutations(rows, 2) for l in R for m in R if l != m)
def setup(ja, jb):
    r0 = [0]*5
    r0[ja] += -T - tau; r0[jb] += tau
    A = sp.zeros(4, 5)
    for j in range(5): A[0, j] = r0[j]
    for rr in range(3):
        for j in S: A[rr + 1, j] = x[rr, j]
    As = A + s*sp.ones(4, 5)
    tot = sum(sp.prod([As[rr, e[rr]] for rr in range(4)]) for e in itertools.permutations(range(5), 4))
    P = sp.Poly(sp.expand(tot - 120*s**4), s)
    return {m[0]: sp.expand(c) for m, c in zip(P.monoms(), P.coeffs())}
PhiS = Phi(S)
pr = sum(sum(x[a, l]*x[b, m] for l in S for m in S if l != m) for a, b in itertools.combinations(range(3), 2))
cands2 = {"Phi(S) - T^2": PhiS - T**2, "-(T^2 - Phi(S))": -(T**2 - PhiS), "pr - T^2": pr - T**2}
for ja, jb in ((0, 1), (0, 2)):
    co = setup(ja, jb)
    print("===== section", (ja, jb))
    for d in (2, 1):
        P = sp.Poly(sp.expand(co[d]), tau)
        for m, c in zip(P.monoms(), P.coeffs()):
            c = sp.expand(c)
            tests = []
            basis = {"T^2": T**2, "Phi(S)": PhiS, "T*cs_2": T*cs[2], "cs_2^2": cs[2]**2, "cs_2*cs_3": cs[2]*cs[3]}
            if d == 1:
                D = sp.expand(sum(x[0, l]*x[1, m]*x[2, n] for l in S for m in S for n in S if len({l,m,n})==3))
                basis = {"D_S": D, "T*Phi(S)": T*PhiS, "T^3": T**3}
                for j in S:
                    basis[f"cs_{j}*Phi(S\\{j})"] = cs[j]*Phi([k for k in S if k != j])
                    basis[f"cs_{j}^2*(T-cs_{j})"] = cs[j]**2*(T-cs[j])
            # express c in span of basis via linear algebra over coeffs
            names = list(basis); polys = [sp.Poly(sp.expand(basis[n]), *[x[r,j] for r in range(3) for j in S]) for n in names]
            target = sp.Poly(c, *[x[r,j] for r in range(3) for j in S])
            mons = sorted(set().union(*[set(p.monoms()) for p in polys], set(target.monoms())))
            M = sp.Matrix([[p.coeff_monomial(mm) for p in polys] for mm in mons])
            b = sp.Matrix([target.coeff_monomial(mm) for mm in mons])
            try:
                sol = M.gauss_jordan_solve(b)
            except ValueError:
                print(f"  s^{d} tau^{m[0]}:  not in span of", names); continue
            print(f"  s^{d} tau^{m[0]}: ", end="")
            if sol[0].rows and (M*sol[0] - b).is_zero_matrix:
                print(" = ", " + ".join(f"({sol[0][i]})*{names[i]}" for i in range(len(names)) if sol[0][i] != 0), " (free params:", sol[1].cols, ")")
            else:
                print(" not in span of", names)
