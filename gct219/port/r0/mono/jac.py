"""Jacobian rank of the reduced (col1=col2, y11=1) system at the numerical guess -> local dimension."""
import sympy as sp, numpy as np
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
guess = [vals[str(u)] * (1 if str(u).startswith("l") else mu) for u in unk]
J = sp.Matrix([[sp.diff(p, u) for u in unk] for p in polys])
Jn = np.array(J.subs(dict(zip(unk, guess)))).astype(float)
Jn = Jn / np.abs(Jn).max(axis=1, keepdims=True)
sv = np.linalg.svd(Jn, compute_uv=False)
print("singular values:", np.array2string(sv, precision=3))
print("rank:", np.linalg.matrix_rank(Jn, tol=1e-7), "of", Jn.shape, "=> local dim ~", len(unk) - np.linalg.matrix_rank(Jn, tol=1e-7))
# also without col1=col2 imposition: full system
U_, sv2, Vt = np.linalg.svd(Jn)
nulldim = len(unk) - np.linalg.matrix_rank(Jn, tol=1e-7)
K = Vt[-nulldim:]
print("tangent kernel (rows), columns:", [str(u) for u in unk])
print(np.array2string(K / np.abs(K).max(axis=1, keepdims=True), precision=3, suppress_small=True))
# which coordinates can be used as parameters: check rank of projections
import itertools
for comb in itertools.combinations(range(len(unk)), nulldim):
    if abs(np.linalg.det(K[:, comb])) > 1e-3:
        print("parameter set:", [str(unk[c]) for c in comb]); break
