"""Survivors with no nonempty proper deficient set: r(S) >= |S|+1 for all nonempty proper S (the capped countermodel)."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    nd = [s for s in sols if not any(S and len(S) < 5 and s[S] <= len(S) for S in subs)]
    # capped countermodel
    cm = {S: (0 if not S else min(5, len(S) + 1)) for S in subs}
    print(f"===== {name}: {len(nd)} survivors with no deficient proper set; capped countermodel among survivors: {any(all(s[S]==cm[S] for S in subs) for s in sols)}")
    for s in nd:
        print("    ", " ".join(f"{fmt(S)}:{s[S]}" for S in subs if 0 < len(S) < 5))
