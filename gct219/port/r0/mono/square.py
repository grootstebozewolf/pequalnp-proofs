"""Fix l4, al, be, a to rational values near the numerical guess; solve square system in the 7 y's by Newton (high precision)."""
import sympy as sp, numpy as np, mpmath as mp, sys, json
typ = "(3,1,1)"
lines = open(f"fit_{typ}.ms").read().split("\n")
unk = list(sp.symbols(lines[0]))
polys = [sp.sympify(g.strip().rstrip(",").replace("^", "**")) for g in lines[2:] if g.strip()]
y11 = sp.symbols("y11")
polys = [sp.expand(p.subs(y11, 1)) for p in polys]
unk = [u for u in unk if u != y11]
x = np.array([-1.1158787309882237,-0.10303294258184388,-0.48550724524170596,-1.001506219494098,-0.5120722281033956,-0.02871542497877816,-0.02871542497884195,-0.44683996821923344,0.31829899214174084,0.05084613457427865,-0.25578986603912474,-0.255789866038882,-0.04826561678752617,-0.15100706983933576])
names_full = ["l4", "al", "be", "a"] + [f"y1{j}" for j in range(5)] + [f"y2{j}" for j in range(5)]
vals = dict(zip(names_full, x)); mu = 1/vals["y11"]
fixed = {"l4": sp.Rational(sys.argv[1]) if len(sys.argv) > 1 else sp.Integer(-1),
         "al": sp.Rational(sys.argv[2]) if len(sys.argv) > 2 else sp.Rational(18, 5),
         "be": sp.Rational(sys.argv[3]) if len(sys.argv) > 3 else sp.Integer(17),
         "a": sp.Rational(sys.argv[4]) if len(sys.argv) > 4 else sp.Integer(35)}
subs = {sp.symbols(k): v for k, v in fixed.items()}
yv = [u for u in unk if str(u) not in fixed]
P2 = [sp.expand(p.subs(subs)) for p in polys]
guess = [vals[str(u)] * mu for u in yv]
print("y vars", yv, "guess", np.round(guess, 4))
dps = 60
mp.mp.dps = dps
f = sp.lambdify(yv, P2, "mpmath")
# least squares newton: 9 eqs 7 vars -> use gauss-newton
def F(z):
    return mp.matrix([mp.mpf(r) for r in f(*z)])
z = mp.matrix([mp.mpf(float(g)) for g in guess])
for it in range(60):
    Fz = F(list(z))
    # numeric jacobian
    n = len(yv); m = Fz.rows
    J = mp.matrix(m, n)
    h = mp.mpf(10)**(-dps//2)
    for j in range(n):
        zz = mp.matrix(z); zz[j] += h
        Fh = F(list(zz))
        for i in range(m):
            J[i, j] = (Fh[i] - Fz[i]) / h
    # gauss-newton: solve J^T J d = -J^T F
    JT = J.T
    d = mp.lu_solve(JT*J, -(JT*Fz))
    z = z + d
    if mp.norm(d) < mp.mpf(10)**(-dps+10): break
Fz = F(list(z))
print("iterations", it, " max residual", mp.nstr(max(abs(Fz[i]) for i in range(Fz.rows)), 5))
for u, v in zip(yv, z):
    print(u, mp.nstr(v, 50))
json.dump({"fixed": {k: str(v) for k, v in fixed.items()}, "y": {str(u): mp.nstr(v, 60) for u, v in zip(yv, z)}}, open("square_sol.json", "w"))
