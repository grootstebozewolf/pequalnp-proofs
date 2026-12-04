"""Incremental enumeration of compatible rank functions (submodularity checked as soon as all involved sets are assigned)."""
import itertools
from collections import Counter
elems = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(elems, k)]
order = sorted(subs, key=len)
pos = {S: n for n, S in enumerate(order)}
# for each position n, list pairs (A,B) such that max index of A,B,A∪B,A∩B == n
checks = [[] for _ in order]
for A in subs:
    for B in subs:
        m = max(pos[A], pos[B], pos[A | B], pos[A & B])
        checks[m].append((A, B))

def enumerate_r(eta, four=5):
    r = {}
    sols = []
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
        if len(S) >= 4:
            lo = max(lo, four); hi = min(hi, four)
        if len(S) == 2:
            a, b = tuple(S)
            if eta[a] == eta[b]: hi = min(hi, 3)
        if len(S) == 3:
            a, b, c = tuple(S)
            if len({eta[a], eta[b], eta[c]}) == 3: hi = min(hi, 4)
        for v in range(lo, hi + 1):
            r[S] = v
            if all(r[A | B] + r[A & B] <= r[A] + r[B] for A, B in checks[n]):
                rec(n + 1)
    rec(0)
    return sols

if __name__ == "__main__":
    patterns = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(4,1)": (0, 0, 0, 0, 1), "(3,2)": (0, 0, 0, 1, 1)}
    pairs = list(itertools.combinations(elems, 2))
    for name, eta in patterns.items():
        sols = enumerate_r(eta)
        print(name, "compatible rank functions:", len(sols), flush=True)
        cnt = Counter(tuple(s[frozenset(p)] for p in pairs) for s in sols)
        print("  distinct pair-rank profiles:", len(cnt))
        # range of each pair rank by level relation
        for p in pairs:
            vals = sorted({k[pairs.index(p)] for k in cnt})
            rel = "same" if eta[p[0]] == eta[p[1]] else "diff"
            print(f"    pair {p} ({rel} eta): possible r = {vals}")
