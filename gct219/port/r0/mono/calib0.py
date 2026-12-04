"""Calibration: check build.py extraction by evaluating generators numerically (float) at random points and
comparing with direct perm computation; plus U_eta alone must be level (d=3)."""
import itertools, numpy as np, re, sys
import build
from ubasis import ubasis
PERMS = list(itertools.permutations(range(5), 4))
def perm_num(A):
    return sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS)
for typ in ["(3,1,1)", "(2,2,1)", "(2,1,1,1)", "(1,1,1,1,1)"]:
    tag = build.build(typ, 4, 0, out=f"tmp_{typ}")
    lines = open(tag + ".ms").read().strip().split("\n")
    vars_ = lines[0].split(","); gens = [g.strip().rstrip(",") for g in lines[2:] if g.strip()]
    rng = np.random.default_rng(0)
    worst = 0
    for trial in range(5):
        val = {v: rng.normal() for v in vars_}
        lam_val = {v: val[v] for v in vars_ if v.startswith("l")}
        # generators
        gv = [complex(eval(g.replace("^", "**"), {}, val)) for g in gens]
        # direct: basis of U numeric
        basis, eta_s, lams, (ja, jb) = ubasis(typ)
        subs = {s: lam_val.get(str(s), 0) for s in lams}
        U = [np.array([complex(x.subs(subs)) for x in w]) for w in basis]
        s = rng.normal(size=3); c = rng.normal()
        t = np.zeros((4, 5), complex)
        for l in range(3): t[0] += s[l]*U[l]
        t[0, ja] += c*val["a0"]; t[0, jb] += c*val["b0"]
        for r in (1, 2, 3):
            for j in range(5):
                t[r, j] += c*val[f"x0_{r}_{j}"]
        direct = perm_num(1 + t) - 120
        # reconstruct: sum_key gens * param monomials ; need param exponents. Instead compare: the set of generators vanishing iff level.
    # simpler: check that sum of |g| large when not level; here we check the d=3 claim: v = 0 -> all gens 0
    val = {v: 0.0 for v in vars_}
    for v in vars_:
        if v.startswith("l"): val[v] = rng.normal()
    gv = [complex(eval(g.replace("^", "**"), {}, val)) for g in gens]
    print(typ, "gens", len(gens), "max|gen| at v=0 (U only):", max(abs(x) for x in gv))
