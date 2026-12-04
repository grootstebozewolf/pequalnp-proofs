"""(3,1,1) reuse check (combinatorial, exact enumeration).
B3 case of sV: B = {0,1,2} (eta constant on B), e_3 - e_4 in U (so supp {3,4} is a U-support => dO: 2 r{3,4} <= 6 => r{3,4} <= 3).
sV needs n: 4 <= r(B). By vZ + iY: if r(B) + r{3,4} <= dim W = 5 then contradiction; so if r{3,4} <= 2 we get r(B) >= 4.
Question: do the enumerated survivors (type (3,1,1), eta = (0,0,0,1,2), B = {0,1,2}, pair {3,4}) ever have r{3,4} <= 2?
"""
import pickle, itertools
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def fmt(S): return "{" + ",".join(map(str, sorted(S))) + "}"
sols, sup, hit = pickle.load(open("sols_(3,1,1).pkl", "rb"))
B = frozenset([0, 1, 2]); P = frozenset([3, 4])
from collections import Counter
c = Counter((s[P], s[B]) for s in sols)
print("(r{3,4}, r(B)) distribution:", dict(sorted(c.items())))
bad = [s for s in sols if s[P] >= 3 and s[B] <= 3]
print("survivors with r{3,4} = 3 and r(B) <= 3:", len(bad))
print("U-supports:", sorted(fmt(S) for S in sup))
# support patterns of size 3 that contain {3,4}: {0,3,4},{1,3,4},{2,3,4}
for T in [{0,3,4},{1,3,4},{2,3,4}]:
    Tf = frozenset(T)
    print("  support", fmt(Tf), "in U-supports:", Tf in sup, " r range:", sorted({s[Tf] for s in sols}), " 2r<=9:", all(2*s[Tf] <= 9 for s in sols))
