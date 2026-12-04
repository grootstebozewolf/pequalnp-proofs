"""High-precision refinement of the numerical d=4 candidate for (3,1,1), imposing col1=col2 of X and y11 = 1."""
import sympy as sp, sys
typ = "(3,1,1)"
lines = open(f"fit_{typ}.ms").read().split("\n")
unk = list(sp.symbols(lines[0]))
polys = [sp.sympify(g.strip().rstrip(",").replace("^", "**")) for g in lines[2:] if g.strip()]
y11 = sp.symbols("y11")
polys = [sp.expand(p.subs(y11, 1)) for p in polys]
unk = [u for u in unk if u != y11]
print(unk, len(polys))
# numerical guess (scaled so y11 = 1): y11 = -0.02871542497877816
import numpy as np
x = np.array([-1.1158787309882237,-0.10303294258184388,-0.48550724524170596,-1.001506219494098,-0.5120722281033956,-0.02871542497877816,-0.02871542497884195,-0.44683996821923344,0.31829899214174084,0.05084613457427865,-0.25578986603912474,-0.255789866038882,-0.04826561678752617,-0.15100706983933576])
names_full = ["l4", "al", "be", "a"] + [f"y1{j}" for j in range(5)] + [f"y2{j}" for j in range(5)]
vals = dict(zip(names_full, x))
mu = 1/vals["y11"]
guess = []
for u in unk:
    nm = str(u)
    v = vals[nm]
    if nm in ("al", "be", "a") or nm.startswith("y"):
        v = v*mu
    guess.append(v)
print("guess", list(zip([str(u) for u in unk], guess)))
dps = int(sys.argv[1]) if len(sys.argv) > 1 else 40
f = sp.lambdify(unk, polys, "mpmath")
import mpmath as mp
mp.mp.dps = dps
sol = mp.findroot(lambda *z: f(*z), guess, tol=mp.mpf(10)**(-dps+5), maxsteps=100)
sol = list(sol)
for u, v in zip(unk, sol):
    print(u, mp.nstr(v, dps-5))
res = f(*sol)
print("max residual:", max(abs(r) for r in res))
import json
json.dump({str(u): mp.nstr(v, dps) for u, v in zip(unk, sol)}, open(f"hp_{typ}.json", "w"))
