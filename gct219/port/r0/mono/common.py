"""Monotone-reduction search (t459u). Common utilities.
Row i = 0 is the distinguished row. U_eta = {row-0 vectors w : sum w = 0, eta.w = 0}, dim 3 (eta non-constant).
L_d = U_eta + span(v_1..v_{d-3});  each v_k is a 4x5 matrix taken modulo U_eta (row-0 part modulo U_eta)."""
import itertools
import flint

TYPES = {
    "(3,1,1)":     dict(fixed={0: 0, 1: 0, 2: 0, 3: 1}, free=[4]),
    "(2,2,1)":     dict(fixed={0: 0, 1: 0, 2: 1, 3: 1}, free=[4]),
    "(2,1,1,1)":   dict(fixed={0: 0, 1: 0, 2: 1}, free=[3, 4]),
    "(1,1,1,1,1)": dict(fixed={0: 0, 1: 1}, free=[2, 3, 4]),
}
PERMS = list(itertools.permutations(range(5), 4))

def perm_poly(ctx, A):
    """sum over injections e: rows->cols of prod_r A[r][e[r]]"""
    tot = ctx.constant(0)
    for e in PERMS:
        p = ctx.constant(1)
        for r in range(4):
            p = p * A[r][e[r]]
        tot = tot + p
    return tot

def split_by_params(poly, nv, npar):
    """poly in (unknowns[0:nv], params[nv:]); return dict param_exponent -> coefficient polynomial in unknowns"""
    gens = {}
    for exps, c in zip(poly.monoms(), poly.coeffs()):
        key = tuple(exps[nv:])
        mon = {(tuple(list(exps[:nv]) + [0]*npar)): c}
        gens[key] = gens.get(key, 0) + mon
    return gens
