"""Reduced exact system for d=4 (3,1,1): impose columns 1,2 of bottom X equal; scale-normalize one bottom entry = 1.
Variables: l4, al, be, a, and y's."""
import sympy as sp, sys
typ = "(3,1,1)"
lines = open(f"fit_{typ}.ms").read().split("\n")
unk = sp.symbols(lines[0])
polys = [sp.sympify(g.strip().rstrip(",").replace("^", "**")) for g in lines[2:] if g.strip()]
print("vars", unk, "polys", len(polys))
# scale: v -> mu v scales (al, be, a, y's) by mu. Set y11 = 1 (column 1 row 1) if nonzero.
norm_var = sp.symbols("y11")
polys2 = [sp.expand(p.subs(norm_var, 1)) for p in polys]
unk2 = [u for u in unk if u != norm_var]
with open("fit2_(3,1,1).ms", "w") as f:
    f.write(",".join(str(u) for u in unk2) + "\n32003\n" + ",\n".join(str(p).replace("**", "^") for p in polys2 if p != 0) + "\n")
print("written fit2, unknowns", len(unk2))
