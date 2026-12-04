"""Families of 'tight' rank functions.
r_T(S)  = |S| + [S not subset of T]            (capped at 5), T a 3-set: tight on a 3-set
q_j(S)  = 2|S| + [j not in S]  ?  candidate for the extra (2,2,1) minimal: check.
Also: two-column tight: s_P(S) = |S| + 2 [S not subset P]? explore."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def rT(T): return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
# candidate extra: r({4})=0 ; columns 0..3 have r=2 ; ...
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and any(t[S] < s[S] for S in subs) for t in sols)]
    fam = [rT(frozenset(T)) for T in itertools.combinations(cols, 3)]
    extra = [m for m in mins if not any(all(m[S] == f[S] for S in subs) for f in fam)]
    print(name, "minimal:", len(mins), "extra:", len(extra))
    for m in extra:
        # describe: r on sets containing column 4 vs not
        for S in sorted(subs, key=lambda S: (len(S), sorted(S))):
            if 0 < len(S) < 5:
                print(f"    {fmt(S)}: {m[S]}   2|S|{'+' if 4 not in S else '-'}? 2|S|-(4 in S) = {2*len(S) - (1 if 4 in S else 0)}  |S|+1 = {len(S)+1}")
