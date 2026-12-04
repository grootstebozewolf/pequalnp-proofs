"""Minimal survivors under pointwise order, and 'forced' lower bounds by eta-pattern."""
import pickle, itertools, sys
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
    for m in mins:
        rows = []
        for k in (1, 2, 3):
            rows.append("  ".join(f"{fmt(frozenset(S))}={[eta[j] for j in S]}:{m[frozenset(S)]}" for S in itertools.combinations(cols, k)))
        print("   MIN:", " | ".join(rows))
