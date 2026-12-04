"""Test: minimal survivors = r_T(S) = |S| + [S not subset T], for 3-sets T. And: does EVERY survivor have a 3-set T with r(S)=|S| on all subsets of T?"""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
types = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(2,1,1,1)": (0, 0, 1, 2, 3), "(1,1,1,1,1)": (0, 1, 2, 3, 4)}
def rT(T):
    return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
for name in sys.argv[1:]:
    eta = types[name]
    try:
        sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    except FileNotFoundError:
        print(name, "not finished"); continue
    print(f"===== {name}: {len(sols)} survivors")
    for T in itertools.combinations(cols, 3):
        Tf = frozenset(T)
        f = rT(Tf)
        inside = any(all(s[S] == f[S] for S in subs) for s in sols)
        print(f"   r_T for T={fmt(Tf)} eta={[eta[j] for j in T]} (U-support={Tf in sup}) is a survivor: {inside}")
    # every survivor: exists 3-set T such that r(S) = |S| for all nonempty S subset T (tight on T)
    def tight_sets(s):
        out = []
        for T in itertools.combinations(cols, 3):
            Tf = frozenset(T)
            if all(s[S] == len(S) for S in subs if S and S <= Tf):
                out.append(Tf)
        return out
    cnt = sum(1 for s in sols if tight_sets(s))
    print(f"   survivors having a tight 3-set (r=|S| on all subsets): {cnt}/{len(sols)}")
    # relaxed: exists 3-set with r(T) = 3
    cnt3 = sum(1 for s in sols if any(s[frozenset(T)] == 3 for T in itertools.combinations(cols, 3)))
    print(f"   survivors having a 3-set with r=3: {cnt3}/{len(sols)}")
    cnt2 = sum(1 for s in sols if any(s[frozenset(T)] == 2 for T in itertools.combinations(cols, 2)))
    print(f"   survivors having a 2-set with r=2: {cnt2}/{len(sols)}")
    # exists column with r=1
    cnt1 = sum(1 for s in sols if any(s[frozenset([j])] <= 1 for j in cols))
    print(f"   survivors having a column with r<=1: {cnt1}/{len(sols)}")
    # minimal count
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and any(t[S] < s[S] for S in subs) for t in sols)]
    is_rT = sum(1 for m in mins if any(all(m[S] == rT(frozenset(T))[S] for S in subs) for T in itertools.combinations(cols, 3)))
    print(f"   minimal survivors that equal some r_T: {is_rT}/{len(mins)}")
