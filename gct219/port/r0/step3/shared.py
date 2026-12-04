"""What do all surviving rank functions share, per eta type? Look for properties common to all survivors,
and compare with the countermodel r(S) = |S| + 1 (S != empty)."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
types = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(2,1,1,1)": (0, 0, 1, 2, 3), "(1,1,1,1,1)": (0, 1, 2, 3, 4)}
for name in sys.argv[1:]:
    eta = types[name]
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    print(f"===== {name} eta={eta}: {len(sols)} survivors; U-supports {sorted(fmt(S) for S in sup)}")
    # value ranges per subset, grouped by eta-pattern
    for k in (1, 2, 3, 4):
        for S in itertools.combinations(cols, k):
            Sf = frozenset(S)
            vals = sorted({s[Sf] for s in sols})
            etas = [eta[j] for j in S]
            tag = "U-supp" if Sf in sup else ""
            nd = len(set(etas))
            print(f"   {fmt(Sf):12s} eta {etas} distinct={nd} {tag:6s} r in {vals}")
    # candidate shared features
    feats = {}
    # pairs with distinct eta: r = 3?
    dp = [frozenset(p) for p in itertools.combinations(cols, 2) if eta[p[0]] != eta[p[1]]]
    feats["all distinct-eta pairs have r=3"] = all(s[p] == 3 for s in sols for p in dp)
    feats["some distinct-eta pair has r=3 in every survivor"] = all(any(s[p] == 3 for p in dp) for s in sols)
    sp_ = [frozenset(p) for p in itertools.combinations(cols, 2) if eta[p[0]] == eta[p[1]]]
    feats["all same-eta pairs have r=3"] = all(s[p] == 3 for s in sols for p in sp_) if sp_ else None
    # minimal survivor: r = |S|+1 ?
    cm = {S: (len(S) + 1 if S else 0) for S in subs}
    feats["countermodel |S|+1 is survivor"] = any(all(s[S] == cm[S] for S in subs) for s in sols)
    # pointwise minimum over survivors
    mn = {S: min(s[S] for s in sols) for S in subs}
    mx = {S: max(s[S] for s in sols) for S in subs}
    feats["pointwise min is itself a survivor"] = any(all(s[S] == mn[S] for S in subs) for s in sols)
    for k, v in feats.items(): print("   FEATURE:", k, "->", v)
    print("   pointwise min:", {fmt(S): mn[S] for S in subs if 0 < len(S) < 5})
    print("   pointwise max:", {fmt(S): mx[S] for S in subs if 0 < len(S) < 5})
