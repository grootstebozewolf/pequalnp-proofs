"""Are the remaining conditions linear in (a, al, be)?  Check degrees in these variables."""
import sympy as sp, sys
typ = sys.argv[1] if len(sys.argv) > 1 else "(3,1,1)"
lines = open(f"fit_{typ}.ms").read().split("\n")
unk = [sp.symbols(v) for v in lines[0].split(",")]
polys = [sp.sympify(g.strip().rstrip(",").replace("^", "**")) for g in lines[2:] if g.strip()]
lin_vars = [u for u in unk if str(u) in ("al", "be", "a")]
for i, p in enumerate(polys):
    degs = {str(v): sp.degree(p, v) for v in lin_vars}
    allv = sp.Poly(p, *unk)
    print(i, "total deg", allv.total_degree(), "terms", len(allv.terms()), "deg in", degs)
