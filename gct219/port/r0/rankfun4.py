"""Compatible rank functions incl. full-support dO: r = rank of W (dim 5) restricted (aA-coordinates) to columns S.
Constraints: r(empty)=0, monotone, r(S+j)<=r(S)+3, submodular, r([5])=5, r(4-set)=5 (3-valued eta: U hits every column),
2 r(supp w) <= 3 |supp w| for w in U_eta."""
import itertools
from collections import Counter
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(range(5), k)]
order = sorted(subs, key=len)
pos = {S: n for n, S in enumerate(order)}
checks = [[] for _ in order]
for A in subs:
    for B in subs:
        m = max(pos[A], pos[B], pos[A | B], pos[A & B])
        checks[m].append((A, B))

def usupp_bounds(eta):
    """all supports of nonzero w in U_eta = {sum w =0, eta.w=0}; return dict support->True if some nonzero w has exactly that support"""
    res = {}
    # parametrize: solve linear conditions; enumerate supports by checking existence via rank of constraints restricted
    for k in range(1, 6):
        for S in itertools.combinations(range(5), k):
            S = list(S)
            # variables w_j, j in S; constraints sum=0, eta.w=0
            M = sp_matrix(S, eta)
            # nullity
            nul = len(S) - M.rank()
            if nul <= 0: continue
            # exists w with support exactly S: kernel not contained in any coordinate hyperplane
            exact = True
            K = M.nullspace()
            for idx in range(len(S)):
                if all(v[idx] == 0 for v in K): exact = False
            if exact: res[frozenset(S)] = True
    return res
import sympy as sp
def sp_matrix(S, eta):
    return sp.Matrix([[1]*len(S), [eta[j] for j in S]])

def enumerate_r(eta, use_dO=True):
    sb = usupp_bounds(eta) if use_dO else {}
    r = {}; sols = []
    def rec(n):
        if n == len(order):
            sols.append(dict(r)); return
        S = order[n]
        if len(S) == 0:
            r[S] = 0; rec(n + 1); return
        lo = 0; hi = 3 * len(S)
        for j in S:
            T = S - {j}
            lo = max(lo, r[T]); hi = min(hi, r[T] + 3)
        if len(S) >= 4: lo = hi = 5
        if S in sb: hi = min(hi, 3 * len(S) // 2)
        for v in range(lo, hi + 1):
            r[S] = v
            if all(r[A | B] + r[A & B] <= r[A] + r[B] for A, B in checks[n]):
                rec(n + 1)
    rec(0)
    return sols, sb

if __name__ == "__main__":
    patterns = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(4,1)": (0, 0, 0, 0, 1), "(3,2)": (0, 0, 0, 1, 1)}
    for name, eta in patterns.items():
        sols, sb = enumerate_r(eta)
        print(name, "compatible r:", len(sols), " U-supports:", sorted(sorted(S) for S in sb), flush=True)
        trip = list(itertools.combinations(range(5), 3))
        for t in trip:
            vals = sorted({s[frozenset(t)] for s in sols})
            print(f"    triple {t} eta {[eta[j] for j in t]}: r in {vals}")
