"""Which rank functions r on subsets of 5 columns are compatible with aCr's hypotheses at dim 7,
for a 3-valued eta?  r(S) = rank aK_S(W), W 5-dim (dim W = aX L + 1 - u = 5), 0 <= r(S) <= 3|S|,
r monotone, submodular, r(S) <= r(S\{j}) + 3."""
import itertools
from functools import lru_cache
cols = range(5)
subs = [frozenset(s) for k in range(6) for s in itertools.combinations(cols, k)]
def partitions_3():
    # set partitions of {0..4} into exactly 3 blocks, up to relabelling handled by canonical
    res = []
    for lab in itertools.product(range(3), repeat=5):
        if len(set(lab)) == 3 and lab[0] <= 0:
            # canonical: first occurrences in order
            seen = []
            ok = True
            for v in lab:
                if v not in seen:
                    if v != len(seen): ok = False; break
                    seen.append(v)
            if ok: res.append(lab)
    return res
def sizes(lab): return tuple(sorted([lab.count(v) for v in set(lab)], reverse=True))
pats = {}
for lab in partitions_3():
    pats.setdefault(sizes(lab), []).append(lab)
for k, v in pats.items(): print(k, len(v), v)
