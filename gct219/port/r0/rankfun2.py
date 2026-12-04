"""Enumerate rank functions r: 2^[5] -> N compatible with:
  r(empty)=0, monotone, r(S+j) <= r(S)+3, submodular,
  r(4-set) = 5 (all, since eta 3-valued => every column hit by U), r([5]) = 5,
  pair same eta: r <= 3 ; triple of 3 distinct eta values: r <= 4.
"""
import itertools
from collections import Counter
elems = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(elems, k)]
order = sorted(subs, key=len)

def enumerate_r(eta):
    r = {}
    sols = []
    def submod_ok():
        for A in subs:
            for B in subs:
                if r[A | B] + r[A & B] > r[A] + r[B]: return False
        return True
    def rec(n):
        if n == len(order):
            if submod_ok():
                sols.append(dict(r))
            return
        S = order[n]
        if len(S) == 0:
            r[S] = 0; rec(n + 1); return
        lo = 0; hi = 3 * len(S)
        for j in S:
            T = S - {j}
            lo = max(lo, r[T]); hi = min(hi, r[T] + 3)
        if len(S) >= 4:
            lo = max(lo, 5); hi = min(hi, 5)
        if len(S) == 2:
            a, b = tuple(S)
            if eta[a] == eta[b]: hi = min(hi, 3)
        if len(S) == 3:
            a, b, c = tuple(S)
            if len({eta[a], eta[b], eta[c]}) == 3: hi = min(hi, 4)
        for v in range(lo, hi + 1):
            r[S] = v
            rec(n + 1)
    rec(0)
    return sols

patterns = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2)}
pairs = list(itertools.combinations(elems, 2))
for name, eta in patterns.items():
    sols = enumerate_r(eta)
    print(name, "number of compatible rank functions:", len(sols))
    cnt = Counter(tuple(s[frozenset(p)] for p in pairs) for s in sols)
    print("  distinct pair-rank profiles:", len(cnt))
    for key, c in sorted(cnt.items()):
        print("   ", dict(zip(pairs, key)), c)
