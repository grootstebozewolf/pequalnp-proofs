"""Join-irreducibles among survivors (elements not a join of strictly smaller survivors); compare with capped countermodel."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def key(s): return tuple(s[S] for S in subs)
def leq(a, b): return all(a[S] <= b[S] for S in subs)
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    ji = []
    for s in sols:
        smaller = [t for t in sols if leq(t, s) and key(t) != key(s)]
        if not smaller:
            ji.append(s); continue
        j = {S: max(t[S] for t in smaller) for S in subs}
        if key(j) != key(s): ji.append(s)
    print(f"===== {name}: survivors {len(sols)}, join-irreducibles {len(ji)}")
    for s in ji:
        print("    JI:", " ".join(f"{fmt(S)}:{s[S]}" for S in subs if 0 < len(S) < 5))
