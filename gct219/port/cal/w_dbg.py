"""Step 4 (refined): level sets of eta in eQ(U), normalized B = largest level set moved to {0,1,2} (B3) or {0,1,2,3} (B4).
Ranks of W restricted to column sets after that column permutation. Exact over QQ."""
import itertools, sympy as sp
def perm(A):
    return sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4))
a = sp.symbols("a0:6")
W_ = {}
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
W_["W1"] = t
t = sp.zeros(4, 5)
t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
W_["T2b"] = t

def level_sets(vecs):
    # partition columns by the tuple of values of all eQ basis vectors
    groups = {}
    for c in range(5):
        key = tuple(sp.simplify(v[c]) for v in vecs)
        groups.setdefault(key, []).append(c)
    return list(groups.values())

i = 0
for name, t in W_.items():
    A = sp.ones(4, 5) + t
    ok = sp.expand(perm(A) - 120) == 0
    basis = [sp.Matrix(4, 5, lambda r, c: sp.diff(t[r, c], s)) for s in a]
    dimL = sp.Matrix([list(b) for b in basis]).rank()
    others = [1, 2, 3]
    Urows = [[b[i, c] for c in range(5)] for b in basis if all(b[r, c] == 0 for r in others for c in range(5))]
    Um = sp.Matrix(Urows)
    eQ = Um.nullspace()
    ls = sorted(level_sets(eQ), key=len, reverse=True)
    big = ls[0]; rest = [c for c in range(5) if c not in big]
    # column permutation: big -> 0..len-1, rest after
    order = big + rest
    sigma = {new: old for new, old in enumerate(order)}   # new column -> old column
    Btype = f"B{len(big)}"
    Wm = sp.Matrix([ [b[r, c] for r in others for c in range(5)] for b in basis] + [[1]*15])
    dimW = Wm.rank()
    Wnew = sp.Matrix([[Wm[b, r*5 + sigma[cn]] for r in range(3) for cn in range(5)] for b in range(Wm.rows)])
    def rk(Snew):
        cols = []
        for r in range(3):
            for c in Snew:
                cols.append([Wnew[b, r*5 + c] - sp.Rational(1, 2) * sum(Wnew[b, r*5 + k] for k in range(5)) for b in range(Wnew.rows)])
        M = sp.Matrix(cols).T if cols else sp.zeros(Wnew.rows, 1)
        # sanity: explicit aA map
        A = sp.zeros(15, 3 * len(Snew))
        jj = 0
        for r in range(3):
            for c in Snew:
                for k in range(5):
                    A[r*5 + k, jj] -= sp.Rational(1, 2)
                A[r*5 + c, jj] += 1
                jj += 1
        M2 = Wnew * A
        if tuple(Snew) == (0,1,2,3):
            print("   [dbg] Wnew:"); sp.pprint(Wnew)
            print("   [dbg] A:"); sp.pprint(A)
            print("   [dbg] Wnew*A rank", M2.rank(), "rowspace rank of Wnew", Wnew.rank())
        return M2.rank()
    B = list(range(len(big))); Bc = [c for c in range(5) if c not in B]
    print(f"{name}: F==120 {ok}; dim L {dimL}; dim U {Um.rank()}; dim eQ {len(eQ)}; eQ basis {[tuple(v) for v in eQ]}")
    print(f"   level sets (old columns) {ls}; normalized {Btype}: B(new)={B} <- old {big}; B^c(new)={Bc} <- old {rest}")
    print(f"   dim W = {dimW}")
    print(f"   rank W|_B = {rk(B)}; rank W|_B^c = {rk(Bc)}; sigma={sigma}")
    print("   Wnew basis rows:"); sp.pprint(Wnew)
    for S in itertools.combinations(range(5), 2):
        pass
    print("   pair ranks on B:", {S: rk(S) for S in itertools.combinations(B, 2)})
    print("   pair ranks B^c:", {S: rk(S) for S in itertools.combinations(Bc, 2)})
    print("   3-subsets of B:", {S: rk(S) for S in itertools.combinations(B, 3)})
    # kernel dims: W ∩ ker aK_S
    for S, lab in [(B, "B"), (Bc, "B^c")]:
        print(f"   dim(W ∩ ker aK_{lab}) = {dimW - rk(S)}")

    # calibration of the residuals at dim 6 (dim W = 4):
    # (a) B3 hypothesis of sV for every 3-subset B with complementary pair
    for B3 in itertools.combinations(range(5), 3):
        Bc3 = [c for c in range(5) if c not in B3]
        rB, rC = rk(B3), rk(Bc3)
        # is B3 a level set of some eta in eQ? check eta constant on B3 and on Bc3 (eta = alpha*1 + beta*z)
        lev = any(set(B3) <= set(g) or set(Bc3) <= set(g) for g in ls) or len(B3) <= max(len(g) for g in ls)
    # (b) aCs: E = W ∩ ker aK_{3,4} ∩ ker gL_0(1,1,1); gL_0(1,1,1)(v) = (v00+v10+v20)/3 average of column 0 rows -> compute directly
    #   use the normalized B4 here; also report for B3 candidates inside B
    # (c) aAk: f = (V, q_{tau 0},...,q_{tau 3}) : bI -> C x C^4, V = average of column 0, q_j = column-j average - V
