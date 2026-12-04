"""Exact component analysis (over QQ(omega)) of pairwise-h-orthogonal column triples, in isotropic coordinates
alpha = u - om v (zero on L1), beta = u - om^2 v (zero on L2). h(c_a,c_b) = alpha_a beta_b + beta_a alpha_b."""
import sympy as sp, itertools
A_ = sp.symbols('A2:5'); Bb = sp.symbols('B2:5')
cols = (0, 1, 2)
vs = list(A_) + list(Bb)
hp = [sp.expand(A_[a]*Bb[b] + Bb[a]*A_[b]) for a, b in itertools.combinations(cols, 2)]
def dim_of(gens, vs):
    gb = sp.groebner(gens, *vs, order='grevlex')
    lms = [sp.Poly(g, *vs).LM(order=gb.order).exponents for g in gb.exprs]
    n = len(vs); best = 0
    for r in range(n + 1):
        for idx in itertools.combinations(range(n), r):
            if all(any(e[i] > 0 for i in range(n) if i not in idx) for e in lms): best = max(best, r)
    return best
print("dim V:", dim_of(hp, vs))
# candidate linear components
comps = {
 "all on L1 (beta=0)": [Bb[j] for j in cols],
 "all on L2 (alpha=0)": [A_[j] for j in cols],
}
for j in cols:  # column j zero, and...
    o = [k for k in cols if k != j]
    comps[f"col{j+2}=0, col{o[0]+2} on L1, col{o[1]+2} on L2"] = [A_[j], Bb[j], Bb[o[0]], A_[o[1]]]
    comps[f"col{j+2}=0, col{o[0]+2} on L2, col{o[1]+2} on L1"] = [A_[j], Bb[j], A_[o[0]], Bb[o[1]]]
    comps[f"col{j+2}=0, cols {o[0]+2},{o[1]+2} on L1"] = [A_[j], Bb[j], Bb[o[0]], Bb[o[1]]]
    comps[f"col{j+2}=0, cols {o[0]+2},{o[1]+2} on L2"] = [A_[j], Bb[j], A_[o[0]], A_[o[1]]]
I = sp.groebner(hp, *vs, order='grevlex')
for nm, g in comps.items():
    contained = all(I.reduce(sp.expand(e))[1] == 0 for e in hp)  # trivial
    # check generators of component vanish? we need component subset of V: check hp in ideal of component
    Ic = sp.groebner(g, *vs, order='grevlex')
    sub = all(Ic.reduce(e)[1] == 0 for e in hp)
    print(f"{nm}: dim {len(vs)-len(g)}, subset of V: {sub}")
# Is the locus {col2 = 0, h(c3,c4)=0} irreducible of dim 3?  Ideal (A2, B2, A3*B4 + B3*A4).
g = A_[1]*Bb[2] + Bb[1]*A_[2]
print("factor:", sp.factor(g))
# check primeness: quadric A3 B4 + B3 A4 in 4 vars; singular locus
grad = [sp.diff(g, v) for v in [A_[1], Bb[1], A_[2], Bb[2]]]
print("gradient:", grad)
# singular locus = all zero -> codim 4 -> smooth -> irreducible (hypersurface, smooth)
# ---- Is V contained in the union of the 8 linear 3-spaces?  Equivalent: does the product of their defining ideals lie in I = (hp)?
lin_spaces = {
 "all on L1": [Bb[j] for j in cols],
 "all on L2": [A_[j] for j in cols],
}
for j in cols:
    o = [k for k in cols if k != j]
    lin_spaces[f"col{j+2}=0, others on L1"] = [A_[j], Bb[j], Bb[o[0]], Bb[o[1]]]
    lin_spaces[f"col{j+2}=0, others on L2"] = [A_[j], Bb[j], A_[o[0]], A_[o[1]]]
# product of ideals = all products of one generator from each
import functools
gens_lists = list(lin_spaces.values())
prods = [sp.prod(choice) for choice in itertools.product(*gens_lists)]
print("number of product generators:", len(prods))
notin = [p for p in prods if I.reduce(sp.expand(p))[1] != 0]
print("products NOT in I:", len(notin))
# maybe a power: check products of squares? instead use saturation approach: radical membership via Rabinowitsch with product
t = sp.symbols('t')
J = sp.groebner(hp + [1 - t*sp.prod([sp.prod(g) for g in gens_lists])], t, *vs, order='grevlex')
print("product of (products of each space's generators) in radical of I:", any(g == 1 for g in J.exprs))
