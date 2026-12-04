"""Charts of Gr(4, 3x3): does the 3x3 permanent vanish identically on X (cubic form) ?  python-flint builds the system.
usage: PIV=... python perchart.py"""
import itertools, os, flint
PIV = [int(c) for c in os.environ["PIV"].split(",")]
free = [c for c in range(9) if c not in PIV]
names = [f"m{k}_{c}" for k in range(4) for c in free]
par = [f"y{k}" for k in range(4)]
R = flint.fmpq_mpoly_ctx.get(names + par, "degrevlex"); G = dict(zip(names + par, R.gens()))
one = R.constant(1); zero = R.constant(0)
x = [[zero] * 3 for _ in range(3)]
for k in range(4):
    v = [zero] * 9; v[PIV[k]] = one
    for c in free: v[c] = G[f"m{k}_{c}"]
    for c in range(9): x[c // 3][c % 3] += G[f"y{k}"] * v[c]
per = zero
for p in itertools.permutations(range(3)):
    per += x[0][p[0]] * x[1][p[1]] * x[2][p[2]]
npar = len(par); nv = len(names); gens = {}
for exps, c in zip(per.monoms(), per.coeffs()):
    key = tuple(exps[nv:]); mon = R.from_dict({tuple(list(exps[:nv]) + [0] * npar): c})
    gens[key] = gens.get(key, zero) + mon
gl = [g for g in gens.values() if not g.is_zero()]
used = sorted({names[i] for g in gl for m in g.monoms() for i in range(nv) if m[i]})
tag = "per_p" + "-".join(map(str, PIV))
open(tag + ".ms", "w").write(",".join(used) + "\n0\n" + ",\n".join(str(g) for g in gl) + "\n")
print(tag, "unknowns", len(used), "gens", len(gl), flush=True)
