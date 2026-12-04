"""Is there a uniform description? For each survivor let D = union of nonempty S with r(S) <= |S| ('deficient sets').
Check |D| and relation to tight 3-sets; also exceptional (2,2,1) case: column with r=0."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def rT(T): return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    from collections import Counter
    cd = Counter(); cz = Counter()
    alldom = 0
    for s in sols:
        D = frozenset().union(*[S for S in subs if S and len(S) < 5 and s[S] <= len(S)]) if any(S and len(S) < 5 and s[S] <= len(S) for S in subs) else frozenset()
        cd[len(D)] += 1
        z = [j for j in cols if s[frozenset([j])] == 0]
        cz[len(z)] += 1
    print(name, len(sols), "survivors; |union of deficient sets| distribution:", dict(sorted(cd.items())), "; #columns with r=0:", dict(sorted(cz.items())))
