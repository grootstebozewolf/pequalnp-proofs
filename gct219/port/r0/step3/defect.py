"""Defect analysis: delta(S) = r(S) - |S|. Also check whether survivors are 'modular along a partition'."""
import pickle, itertools, sys
from collections import Counter
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
types = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(2,1,1,1)": (0, 0, 1, 2, 3), "(1,1,1,1,1)": (0, 1, 2, 3, 4)}
for name in sys.argv[1:]:
    eta = types[name]
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and any(t[S] < s[S] for S in subs) for t in sols)]
    print(f"===== {name}: {len(sols)} survivors, {len(mins)} minimal")
    # for each minimal: sets with delta <= 0
    for m in mins:
        low = [S for S in subs if 0 < len(S) and m[S] - len(S) <= 0]
        print("   MIN, sets with r(S) <= |S|:", [(fmt(S), m[S]) for S in sorted(low, key=lambda S: (len(S), sorted(S)))])
    # all survivors: is there always a 2-set with r = 2? a 3-set with r=3?
    c2 = sum(1 for s in sols if any(s[frozenset(p)] == 2 for p in itertools.combinations(cols, 2)))
    c3 = sum(1 for s in sols if any(s[frozenset(p)] == 3 for p in itertools.combinations(cols, 3)))
    print(f"   survivors with some pair r=2: {c2}/{len(sols)};  with some triple r=3: {c3}/{len(sols)}")
    # pairs with r=2 by eta pattern
    cnt = Counter()
    for s in sols:
        for p in itertools.combinations(cols, 2):
            if s[frozenset(p)] == 2:
                cnt[(p, eta[p[0]] == eta[p[1]])] += 1
    print("   pairs with r=2 (count of survivors):", {f"{p} same_eta={b}": c for (p, b), c in sorted(cnt.items())})
