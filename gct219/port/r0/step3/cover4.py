"""For each survivor: which 3-sets T are 'tight' (r(S) = |S| for all nonempty S subset T)? And does the survivor dominate r_T for such a T?"""
import pickle, itertools, sys
from collections import Counter
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def rT(T): return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    c = Counter()
    nodom_tight = 0
    for s in sols:
        tight = [frozenset(T) for T in itertools.combinations(cols, 3) if all(s[S] == len(S) for S in subs if S and S <= frozenset(T))]
        c[len(tight)] += 1
    print(name, "number of tight 3-sets per survivor:", dict(sorted(c.items())))
