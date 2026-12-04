import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
def rT(T): return {S: ((0 if not S else min(5, len(S) + (0 if S <= T else 1)))) for S in subs}
types = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(2,1,1,1)": (0, 0, 1, 2, 3), "(1,1,1,1,1)": (0, 1, 2, 3, 4)}
for name in sys.argv[1:]:
    eta = types[name]
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    def leq(a, b): return all(a[S] <= b[S] for S in subs)
    mins = [s for s in sols if not any(leq(t, s) and any(t[S] < s[S] for S in subs) for t in sols)]
    fam = {frozenset(T): rT(frozenset(T)) for T in itertools.combinations(cols, 3)}
    n_rT = sum(1 for m in mins if any(all(m[S] == f[S] for S in subs) for f in fam.values()))
    dom = sum(1 for s in sols if any(leq(f, s) for f in fam.values()))
    cm = {S: (0 if not S else min(5, len(S) + 1)) for S in subs}
    print(f"{name} eta={eta}: survivors={len(sols)} minimal={len(mins)} minimal_equal_rT={n_rT} survivors_dominating_some_rT={dom} capped_countermodel_is_survivor={any(all(s[S]==cm[S] for S in subs) for s in sols)}")
    # value range of r on pairs, by eta pattern
    for p in itertools.combinations(cols, 2):
        vals = sorted({s[frozenset(p)] for s in sols})
        print(f"     pair {p} eta ({eta[p[0]]},{eta[p[1]]}) {'same' if eta[p[0]]==eta[p[1]] else 'distinct'}: r in {vals}")
