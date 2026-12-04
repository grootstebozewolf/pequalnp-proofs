"""Nullstellensatz certificate search by linear algebra (python-flint fmpq).
Given generators g_1..g_m, look for cofactors h_i, deg(h_i g_i) <= D, with sum h_i g_i = 1.
usage: cert_lin.py <file.ms> <D>"""
import sys, itertools, flint
fn, D = sys.argv[1], int(sys.argv[2])
lines = open(fn).read().split("\n")
vars_ = lines[0].split(",")
polys = [p for p in "\n".join(lines[2:]).split(",\n") if p.strip()]
import sympy as sp
V = sp.symbols(vars_)
P = [sp.expand(sp.sympify(p.replace("^", "**"))) for p in polys]
n = len(vars_)
def mons(dmax):
    out = []
    for d in range(dmax + 1):
        for c in itertools.combinations_with_replacement(range(n), d):
            e = [0]*n
            for i in c: e[i] += 1
            out.append(tuple(e))
    return out
def todict(p):
    Pp = sp.Poly(p, *V)
    return {m: sp.Rational(c) for m, c in zip(Pp.monoms(), Pp.coeffs())}
G = [todict(p) for p in P]
cols = []  # (gen index, multiplier monomial)
for i, g in enumerate(G):
    dg = max(sum(m) for m in g)
    if dg > D: continue
    for mm in mons(D - dg):
        cols.append((i, mm))
rows = {}
data = []
for ci, (i, mm) in enumerate(cols):
    for m, c in G[i].items():
        key = tuple(a + b for a, b in zip(m, mm))
        if key not in rows: rows[key] = len(rows)
        data.append((rows[key], ci, c))
# target 1
zero = tuple([0]*n)
if zero not in rows: rows[zero] = len(rows)
nr, nc = len(rows), len(cols)
print("macaulay rows", nr, "cols", nc, flush=True)
M = flint.fmpq_mat(nr, nc + 1)
for r, c, v in data:
    M[r, c] = flint.fmpq(v.p, v.q)
M[rows[zero], nc] = 1
# solve M[:, :nc] x = e0 : use rref on augmented
R, rank = M.rref()
# check consistency
sol = None
incons = False
piv_cols = []
r = 0
for c in range(nc):
    if r < nr and R[r, c] != 0:
        piv_cols.append((r, c)); r += 1
# last nonzero? check rows with zero coeff part but nonzero rhs
for rr in range(nr):
    if all(R[rr, c] == 0 for c in range(nc)) and R[rr, nc] != 0:
        incons = True
print("consistent:", not incons, "rank", rank, flush=True)
if not incons:
    x = [flint.fmpq(0)] * nc
    for r, c in piv_cols:
        x[c] = R[r, nc]
    # verify
    chk = [flint.fmpq(0)] * nr
    for r, c, v in data:
        chk[r] += flint.fmpq(v.p, v.q) * x[c]
    ok = all(chk[r] == (1 if r == rows[zero] else 0) for r in range(nr))
    print("certificate verified by direct multiplication:", ok)
    used = [(cols[c], x[c]) for c in range(nc) if x[c] != 0]
    print("nonzero cofactor terms:", len(used), "generators used:", len({u[0][0] for u in used}))
    import pickle
    pickle.dump((vars_, [str(p) for p in P], [(i, mm, str(v)) for (i, mm), v in used]), open(fn + f".certD{D}.pkl", "wb"))
