"""Basis of U_eta for each type, as polynomials in the free lambda parameters."""
import sympy as sp, itertools
from common import TYPES

def eta_symbols(typ):
    info = TYPES[typ]
    lam = {j: sp.symbols(f"l{j}") for j in info["free"]}
    eta = [sp.Integer(info["fixed"][j]) if j in info["fixed"] else lam[j] for j in range(5)]
    return eta, [lam[j] for j in info["free"]]

def ubasis(typ):
    """Return list of 3 vectors in C^5 spanning U_eta = {sum w = 0, eta.w = 0}.
    Generic construction: pick columns ja, jb with eta_ja = 0, eta_jb = 1 (fixed), solve for w_ja, w_jb in terms of the other three."""
    eta, lams = eta_symbols(typ)
    # ja = 0 (eta=0), jb = 3 for (3,1,1); jb=2 for others. choose jb = first column with eta == 1
    ja = 0
    jb = [j for j in range(5) if eta[j] == 1][0]
    rest = [j for j in range(5) if j not in (ja, jb)]
    basis = []
    for k in rest:
        w = [sp.Integer(0)]*5
        w[k] = sp.Integer(1)
        # sum: w_ja + w_jb + 1 = 0 ; eta: eta_ja w_ja + eta_jb w_jb + eta_k = 0 -> w_jb = -eta_k ; w_ja = -1 - w_jb
        w[jb] = -eta[k]
        w[ja] = -1 - w[jb]
        basis.append([sp.expand(x) for x in w])
    return basis, eta, lams, (ja, jb)

if __name__ == "__main__":
    for typ in TYPES:
        basis, eta, lams, (ja, jb) = ubasis(typ)
        ok = True
        for w in basis:
            ok &= sp.expand(sum(w)) == 0
            ok &= sp.expand(sum(w[j]*eta[j] for j in range(5))) == 0
        M = sp.Matrix(basis)
        print(typ, "eta", eta, "ja,jb", (ja, jb), "checks", ok, "rank", M.rank())
        for w in basis: print("    ", w)
