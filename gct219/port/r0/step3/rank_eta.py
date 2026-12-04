"""STEP 3 (t459u): for each eta type, enumerate all integer rank functions r on subsets of Fin 5 compatible with
215's rank lemmas, at dim 7 (u=3 => dim W = 5), and report what all survivors share.
r(S) = finrank (W.map (aK S)).
Constraints (each tagged with the lemma it comes from):
  [empty]  r(empty) = 0
  [mono]   S subset T => r(S) <= r(T)
  [col]    r(S+j) <= r(S) + 3
  [sub]    submodular (sU)
  [dimW]   r([5]) = dim W = 5
  [m]      r(4-set) = 5 if the omitted column is hit by U  (gJ); else fJ: r(4-set) >= 4
  [fJ]     r([5]\{j}) >= dim W - 1 for every j
  [dO]     2 r(A) <= 3 |A| for every support A of a nonzero w in U = {sum w = 0, eta.w = 0}
  [iYvZ]   r(A) + r(A^c) >= dim W + 1 for every 2-set A (iY: indicator of A not in W; vZ gluing)
"""
import itertools, sys
import sympy as sp

cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
order = sorted(subs, key=len)
pos = {S: n for n, S in enumerate(order)}
checks = [[] for _ in order]
seen = set()
for A in subs:
    for B in subs:
        key = (A, B) if (len(A), sorted(A)) <= (len(B), sorted(B)) else (B, A)
        if key in seen: continue
        seen.add(key)
        m = max(pos[A], pos[B], pos[A | B], pos[A & B])
        checks[m].append((pos[A], pos[B], pos[A | B], pos[A & B]))
pairs2 = [(pos[A], pos[frozenset(cols) - A]) for A in subs if len(A) == 2]

def U_supports(eta):
    res = set()
    for k in range(1, 6):
        for S in itertools.combinations(cols, k):
            M = sp.Matrix([[1]*k, [eta[j] for j in S]])
            K = M.nullspace()
            if not K: continue
            if all(any(v[i] != 0 for v in K) for i in range(k)):
                res.add(frozenset(S))
    return res

def hit_columns(eta):
    sup = U_supports(eta)
    return {j for j in cols if any(j in S for S in sup)}

def enumerate_r(eta, dimW=5, use_iYvZ=True):
    sup = U_supports(eta)
    hit = hit_columns(eta)
    rv = [0]*len(order); sols = []
    def rec(n):
        if n == len(order):
            sols.append({S: rv[pos[S]] for S in order}); return
        S = order[n]
        if len(S) == 0:
            rv[n] = 0; rec(n + 1); return
        lo = 0; hi = 3*len(S)
        for j in S:
            T = S - {j}
            lo = max(lo, rv[pos[T]]); hi = min(hi, rv[pos[T]] + 3)
        if len(S) == 5:
            lo = hi = dimW
        if len(S) == 4:
            j = (set(cols) - S).pop()
            lo = max(lo, dimW - 1)          # fJ
            if j in hit: lo = hi = dimW     # m via gJ
        if S in sup:
            hi = min(hi, 3*len(S)//2)       # dO
        for v in range(lo, hi + 1):
            rv[n] = v
            ok = all(rv[c] + rv[d] <= rv[a] + rv[b] for a, b, c, d in checks[n])
            if ok and use_iYvZ:
                for a, b in pairs2:
                    if a <= n and b <= n and rv[a] + rv[b] < dimW + 1:
                        ok = False; break
            if ok: rec(n + 1)
    rec(0)
    return sols, sup, hit

def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"

if __name__ == "__main__":
    import pickle
    types = {
      "(3,1,1)": (0, 0, 0, 1, 2),
      "(2,2,1)": (0, 0, 1, 1, 2),
      "(2,1,1,1)": (0, 0, 1, 2, 3),
      "(1,1,1,1,1)": (0, 1, 2, 3, 4),
    }
    name = sys.argv[1]
    eta = types[name]
    sols, sup, hit = enumerate_r(eta, use_iYvZ=True)
    pickle.dump((sols, sup, hit), open("sols_" + name + ".pkl", "wb"))
    print(name, "survivors:", len(sols), "hit:", sorted(hit), "U-supports:", sorted(fmt(S) for S in sup), flush=True)
