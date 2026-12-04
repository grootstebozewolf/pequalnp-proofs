"""Eliminate variables that occur linearly in some generator (exact, sympy over Q).
Iteratively: find a generator g = a*v + b with a in Q\{0} (v a variable, b free of v) -> substitute v = -b/a.
usage: elim_lin.py in.ms out.ms"""
import sys, sympy as sp
fn, out = sys.argv[1], sys.argv[2]
lines = open(fn).read().split("\n")
vars_ = lines[0].split(",")
polys = [q for q in "\n".join(lines[2:]).split(",\n") if q.strip()]
V = sp.symbols(vars_)
P = [sp.expand(sp.sympify(q.replace("^", "**"))) for q in polys]
subs_log = []
changed = True
while changed:
    changed = False
    for idx, g in enumerate(P):
        if g == 0: continue
        for v in sorted(g.free_symbols, key=str):
            if sp.degree(g, v) == 1:
                a = sp.diff(g, v)
                if not a.free_symbols:
                    b = sp.expand(g - a * v)
                    P = [sp.expand(h.subs(v, -b / a)) for h in P]
                    P = [h for h in P if h != 0]
                    subs_log.append((str(v), str(sp.factor(-b / a))))
                    changed = True
                    break
        if changed: break
rem = sorted({s for h in P for s in h.free_symbols}, key=str)
P = list(dict.fromkeys(P))
with open(out, "w") as f:
    f.write(",".join(str(u) for u in rem) + "\n0\n" + ",\n".join(str(e).replace("**", "^") for e in P) + "\n")
import pickle
pickle.dump(subs_log, open(out + ".subs.pkl", "wb"))
print("eliminated", len(subs_log), "vars; remaining", len(rem), "generators", len(P),
      "degrees", sorted({sp.total_degree(h) for h in P}))
for v, s in subs_log: print("  ", v, "=", s[:120])
