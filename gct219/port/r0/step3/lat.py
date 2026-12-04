"""Lattice structure of survivors: join (pointwise max) of survivors is a survivor? Count join-irreducible survivors."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def key(s): return tuple(s[S] for S in subs)
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    keys = {key(s) for s in sols}
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and key(t) != key(s) for t in sols)]
    # join closure
    notclosed = 0
    for a in mins:
        for b in mins:
            j = {S: max(a[S], b[S]) for S in subs}
            if key(j) not in keys: notclosed += 1
    # every survivor = join of minimal survivors below it?
    gen = 0
    for s in sols:
        below = [m for m in mins if leq(m, s)]
        j = {S: max(m[S] for m in below) for S in subs} if below else None
        if j is not None and key(j) == key(s): gen += 1
    print(f"{name}: survivors {len(sols)}, minimal {len(mins)}, join of two minimals not a survivor: {notclosed}, survivors equal to join of minimals below: {gen}")
