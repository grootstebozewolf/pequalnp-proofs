"""Step 4: evaluate the dim-6 analogues of the port-audit sorries at the exact 6-dim witnesses with u_0 = 3.
bI = 3 x 5 matrices (other rows), W = span{1} + projection of L to the other rows (215 line 1796).
aK S = restriction of the 3x5 matrix to columns S (linear in entries)."""
import itertools, sympy as sp
def perm(A):
    return sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4))

def witnesses():
    a = sp.symbols("a0:6")
    out = {}
    t = sp.zeros(4, 5)
    t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
    t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
    out["W1"] = (t, a)
    t = sp.zeros(4, 5)
    t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
    t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
    out["T2b"] = (t, a)
    t = sp.zeros(4, 5)
    t[0, 0], t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2], a[3]; t[0, 4] = -(a[0] + a[1] + a[2] + a[3])
    t[1, 0], t[2, 0] = a[4], a[5]; t[3, 0] = -(a[4] + a[5])
    out["T2a"] = (t, a)
    return out

def rows_mat(M, rows):  # flatten selected rows
    return [M[r, c] for r in rows for c in range(5)]

for name, (t, a) in witnesses().items():
    A = sp.ones(4, 5) + t
    ok = sp.expand(perm(A) - 120) == 0
    basis = [sp.Matrix(4, 5, lambda i, j: sp.diff(t[i, j], s)) for s in a]
    dimL = sp.Matrix([list(b) for b in basis]).rank()
    for i in range(4):
        others = [r for r in range(4) if r != i]
        u_i = dimL - sp.Matrix([rows_mat(b, others) for b in basis]).rank()
        # W: rows others, plus the all-ones 3x5
        Wrows = [rows_mat(b, others) for b in basis] + [[1] * 15]
        Wm = sp.Matrix(Wrows)
        dimW = Wm.rank()
        def rk_cols(S):
            cols = [3 * 0 + 0]  # placeholder
            idx = [r * 5 + c for r in range(3) for c in S]
            return Wm[:, idx].rank()
        # U = row i parts, in C^5 ; eQ(U) = orthogonal of U in C^5
        Urows = []
        for b in basis:
            v = sp.Matrix(5, 1, lambda c, _: b[i, c])
            if all(b[r, c] == 0 for r in others for c in range(5)):
                Urows.append([b[i, c] for c in range(5)])
        Um = sp.Matrix(Urows) if Urows else sp.zeros(1, 5)
        if not Urows: Um = sp.zeros(1, 5)
        print("   dim U =", Um.rank() if Urows else 0)
        eQ = Um.nullspace() if Urows else [sp.eye(5)[:, c] for c in range(5)]
        # eta: the element of eQ not proportional to 1 (if dim eQ = 2 and 1 in eQ)
        etas = []
        for v in eQ:
            etas.append(tuple(sp.nsimplify(x) for x in v))
        print(f"{name} F==120:{ok} dimL={dimL} row i={i}: u_i={u_i} dimW={dimW} dim eQ(U)={len(eQ)}")
        if u_i == 3:
            print("   eQ basis:", etas)
            rk = {str(S): rk_cols(list(S)) for k in (2, 3, 4) for S in itertools.combinations(range(5), k)}
            print("   rank W|_S:", rk)
