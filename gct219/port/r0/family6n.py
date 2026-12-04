"""Family 6 charts (column-supported X on S={2,3,4}) built with python-flint fmpq_mpoly (fast).
L = U_eta + graph(X), eta = (0,0,1,e3,e4), ja=0, jb=2; X = rowspan[I_4|M] in chart PIV (block coords r*3+c -> column 2+c).
usage: PIV="0,1,2,3" python family6c.py"""
import itertools, os, flint
blk = [(r, c) for r in range(3) for c in range(3)]
PIV = [int(c) for c in os.environ["PIV"].split(",")]
free = [c for c in range(9) if c not in PIV]
names = (["e3", "e4"] if os.environ.get("MODE","eq")=="eq" else ["e2","e3","e4"]) + [f"m{k}_{c}" for k in range(4) for c in free] + [f"r{k}" for k in range(4)]
par = [f"y{k}" for k in range(4)] + ["z0", "z1", "z2"]
R = flint.fmpq_mpoly_ctx.get(names + par, "degrevlex"); G = dict(zip(names + par, R.gens()))
one = R.constant(1); zero = R.constant(0)
MODE = os.environ.get("MODE", "eq")
if MODE == "eq":
    eta = [zero, zero, one, G["e3"], G["e4"]]; ja, jb = 0, 2
else:
    eta = [zero, one, G["e2"], G["e3"], G["e4"]]; ja, jb = 0, 1
t = [[zero] * 5 for _ in range(4)]
for k in range(4):
    x = [zero] * 9
    x[PIV[k]] = one
    for c in free: x[c] = G[f"m{k}_{c}"]
    y = G[f"y{k}"]
    T = zero
    for c in range(9):
        r, cc = blk[c]
        t[r + 1][cc + 2] += y * x[c]
        T += x[c]
    t[0][ja] += y * (-T - G[f"r{k}"])
    t[0][jb] += y * G[f"r{k}"]
UB = ([[ one, -one, zero, zero, zero],[ G["e3"] - one, zero, -G["e3"], one, zero],[ G["e4"] - one, zero, -G["e4"], zero, one]] if MODE == "eq" else
      [[G[f"e{k}"] - one, -G[f"e{k}"]] + [one if kk == k else zero for kk in (2, 3, 4)] for k in (2, 3, 4)])
for wv in UB:
    assert (sum(wv, zero)) == 0
    assert (sum((wv[j] * eta[j] for j in range(5)), zero)) == 0
for l, wv in enumerate(UB):
    z = G[f"z{l}"]
    for jj in range(5): t[0][jj] += z * wv[jj]
A = [[one + t[i][j] for j in range(5)] for i in range(4)]
perm = zero
for e in itertools.permutations(range(5), 4):
    perm += A[0][e[0]] * A[1][e[1]] * A[2][e[2]] * A[3][e[3]]
perm -= 120
npar = len(par); nv = len(names); gens = {}
for exps, c in zip(perm.monoms(), perm.coeffs()):
    key = tuple(exps[nv:]); mon = R.from_dict({tuple(list(exps[:nv]) + [0] * npar): c})
    gens[key] = gens.get(key, zero) + mon
gl = [g for g in gens.values() if not g == 0]
used = sorted({names[i] for g in gl for m in g.monoms() for i in range(nv) if m[i]})
tag = ("f6c_p" if MODE == "eq" else "f6n_p") + "-".join(map(str, PIV))
open(tag + ".ms", "w").write(",".join(used) + "\n0\n" + ",\n".join(str(g) for g in gl) + "\n")
print(tag, "unknowns", len(used), "gens", len(gl), "maxdeg", max(g.total_degree() for g in gl), flush=True)
