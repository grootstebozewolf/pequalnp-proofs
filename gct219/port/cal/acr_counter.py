"""Is aCr's statement still true at dim 7 (m: r A = 5 for #A = 4)?  Countermodel search over r : 2^[5] -> N."""
import itertools
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(range(5), k)]
def check(r, eta):
    if any(r[A|B] + r[A&B] > r[A] + r[B] for A in subs for B in subs): return False
    if any(r[A] != 5 for A in subs if len(A) == 4): return False
    for x, y in itertools.combinations(range(5), 2):
        if eta[x] == eta[y] and r[frozenset((x, y))] > 3: return False
    for x, y, z in itertools.combinations(range(5), 3):
        if len({eta[x], eta[y], eta[z]}) == 3 and r[frozenset((x, y, z))] > 4: return False
    return True
# candidate: r(S) = |S| + 1 for S nonempty -> r(4-set) = 5
r = {A: (len(A) + 1 if A else 0) for A in subs}
eta_vals = list(itertools.product(range(3), repeat=5))
good = [e for e in eta_vals if len(set(e)) == 3 and check(r, e)]
print("r = |S|+1:", len(good), "eta patterns with 3 values satisfy all aCr hypotheses:", good[:3])
# eta with 3 values: e.g. (0,0,1,2,2)
