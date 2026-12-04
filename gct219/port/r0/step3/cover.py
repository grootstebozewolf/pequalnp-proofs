"""Does every survivor dominate (pointwise >=) one of the minimal families r_T (T a 3-set)?
Also list minimal survivors that are not of the form r_T."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def rT(T): return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
for name in sys.argv[1:]:
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    fam = {T: rT(frozenset(T)) for T in itertools.combinations(cols, 3)}
    def geq(a, b): return all(a[S] >= b[S] for S in subs)
    cov = sum(1 for s in sols if any(geq(s, f) for f in fam.values()))
    print(f"===== {name}: {len(sols)} survivors; dominating some r_T: {cov}")
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and any(t[S] < s[S] for S in subs) for t in sols)]
    for m in mins:
        if not any(all(m[S] == f[S] for S in subs) for f in fam.values()):
            print("   extra minimal:", " ".join(f"{fmt(S)}:{m[S]}" for S in subs if 0 < len(S) < 5))
    # among survivors NOT dominating any r_T: what do they look like
    rest = [s for s in sols if not any(geq(s, f) for f in fam.values())]
    print("   not dominating any r_T:", len(rest))
    for s in rest[:6]:
        print("     ", " ".join(f"{fmt(S)}:{s[S]}" for S in subs if 0 < len(S) < 5))
