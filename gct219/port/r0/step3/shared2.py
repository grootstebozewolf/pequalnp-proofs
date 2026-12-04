"""Search for inequalities shared by ALL survivors: candidates
  (a) r(T) >= |T| + c  for classes of T defined by eta-pattern
  (b) r(A) + r(B) >= r(A union B) + c ... (supermodularity defects)
  (c) relations between complementary sets."""
import pickle, itertools, sys
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
types = {"(3,1,1)": (0, 0, 0, 1, 2), "(2,2,1)": (0, 0, 1, 1, 2), "(2,1,1,1)": (0, 0, 1, 2, 3), "(1,1,1,1,1)": (0, 1, 2, 3, 4)}
for name in sys.argv[1:]:
    eta = types[name]
    sols, sup, hit = pickle.load(open("sols_" + name + ".pkl", "rb"))
    print(f"===== {name}: {len(sols)} survivors")
    # (a) lower bounds r(T) >= |T| + c
    for S in subs:
        if 0 < len(S) < 5:
            lo = min(s[S] for s in sols)
            if lo >= len(S) + 1:
                print(f"   LOWER: r{fmt(S)} >= {lo} = |T|+{lo-len(S)}  eta={[eta[j] for j in sorted(S)]}")
    # (b) supermodular defects: r(A)+r(B) - r(AuB) - r(AnB) >= ? minimal over survivors
    best = {}
    for A in subs:
        for B in subs:
            if len(A) < len(B) or (len(A) == len(B) and sorted(A) > sorted(B)): continue
            d = min(s[A] + s[B] - s[A | B] - s[A & B] for s in sols)
            if d >= 1 and A & B and not (A <= B or B <= A):
                best[(fmt(A), fmt(B))] = d
    for k, v in sorted(best.items()):
        print("   SUPERMOD defect >=", v, "for", k)
    # (c) complementary
    for A in subs:
        Ac = frozenset(cols) - A
        if 0 < len(A) <= 2 and sorted(A) <= sorted(Ac):
            lo = min(s[A] + s[Ac] for s in sols)
            hi = max(s[A] + s[Ac] for s in sols)
            print(f"   r{fmt(A)} + r{fmt(Ac)} in [{lo},{hi}]")
