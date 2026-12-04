"""Step 4: dim-6 values of the quantities in the port-audit sorries, at the exact 6-dim u_0=3 witnesses.
Normalized column order: largest level set of eQ(U) first (= B)."""
import itertools, sympy as sp
def perm(A):
    return sum(sp.prod([A[r, e[r]] for r in range(4)]) for e in itertools.permutations(range(5), 4))
a = sp.symbols("a0:6")
Ws = {}
t = sp.zeros(4, 5)
t[0, 0], t[0, 1], t[0, 3], t[0, 4] = a[0], a[1], a[2], -(a[0] + a[1] + a[2])
t[0, 2] = -(a[3] + a[4] + a[5]); t[1, 2], t[2, 2], t[3, 2] = a[3], a[4], a[5]
Ws["W1"] = t
t = sp.zeros(4, 5)
t[0, 1], t[0, 2], t[0, 3] = a[0], a[1], a[2]; t[0, 4] = -(a[0] + a[1] + a[2])
t[0, 0], t[1, 0], t[2, 0] = a[3], a[4], a[5]; t[3, 0] = -(a[3] + a[4] + a[5])
Ws["T2b"] = t
half = sp.Rational(1, 2)
for name, t in Ws.items():
    basis = [sp.Matrix(4, 5, lambda r, c: sp.diff(t[r, c], s)) for s in a]
    others = [1, 2, 3]
    Urows = [[b[0, c] for c in range(5)] for b in basis if all(b[r, c] == 0 for r in others for c in range(5))]
    eQ = sp.Matrix(Urows).nullspace()
    groups = {}
    for c in range(5):
        groups.setdefault(tuple(v[c] for v in eQ), []).append(c)
    ls = sorted(groups.values(), key=len, reverse=True)
    big = ls[0]; order = big + [c for c in range(5) if c not in big]
    sigma = dict(enumerate(order))
    Wm = sp.Matrix([[b[r, c] for r in others for c in range(5)] for b in basis] + [[1] * 15])
    Wnew = sp.Matrix([[Wm[b, r * 5 + sigma[cn]] for r in range(3) for cn in range(5)] for b in range(Wm.rows)])
    R = Wnew.rref()[0]
    Wb = sp.Matrix([R[k, :] for k in range(R.rows) if any(x != 0 for x in R[k, :])])
    dimW = Wb.rows
    def aA(r, jn):
        j = jn; co = [sp.Integer(0)] * 15  # Wnew already in normalized column order
        for k in range(5): co[r * 5 + k] -= half
        co[r * 5 + j] += 1
        return co
    def aV(jn): return [sum(aA(r, jn)[k] for r in range(3)) for k in range(15)]
    def img_rank(funcs):
        M = sp.Matrix(funcs)
        return (Wb * M.T).rank()
    def kerd(funcs): return dimW - img_rank(funcs)
    def rkS(S): return img_rank([aA(r, c) for r in range(3) for c in S])
    print(f"== {name}: dim W = {dimW}; B = {list(range(len(big)))} (B{len(big)}), B^c = {list(range(len(big),5))}")
    # (a)
    print("   (a) sV B3: rank W|_{0,1,2} =", rkS((0,1,2)), " (goal needs >= 4);  rank W|_{3,4} =", rkS((3,4)))
    print("   B4: rank W|_{0,1,2,3} =", rkS((0,1,2,3)), " (qR needs >= 4)")
    # (b)
    for B3 in [(0,1,2)]:
        Bc = [c for c in range(5) if c not in B3]
        aKBc = [aA(r, c) for r in range(3) for c in Bc]
        vals = []
        for j0 in B3:
            vals.append((j0, kerd(aKBc), kerd(aKBc + [aV(j0)])))
        print(f"   (b) aCs B3={B3}, B^c={tuple(Bc)}: " + "; ".join(f"j0={j0}: dimK={dK} dimE={dE}" for j0, dK, dE in vals) + "   (goal: 2 <= dim E)")
    # (c) aAk: V = aV_0/3, q_j = (aV_j - aV_0)/3
    Vf = [x / 3 for x in aV(0)]
    qs = [[(aV(j)[k] - aV(0)[k]) / 3 for k in range(15)] for j in range(4)]
    ff = [Vf] + qs
    print("   (c) aAk f=(V,q_0..q_3): dim f(W) =", img_rank(ff), "of 5;  dim(W ∩ ker f) =", kerd(ff),
          "  (goals: f(W)=⊤ i.e. 5; and W ∩ ker f ≠ 0)")
    print("   (c) dim W ∩ ker aK_{0,1,2,3} =", kerd([aA(r, c) for r in range(3) for c in range(4)]))
