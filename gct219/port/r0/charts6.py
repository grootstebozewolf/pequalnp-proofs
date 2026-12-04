"""Enumerate Schubert charts of Gr(4, V_S), V_S = 3x3 block on columns S={2,3,4}, up to S_3(rows) x S_3(cols of S)."""
import itertools
coords = [(r, c) for r in range(3) for c in range(3)]
def act(g, piv):
    rp, cp = g
    return frozenset((rp[r], cp[c]) for (r, c) in piv)
groups = list(itertools.product(itertools.permutations(range(3)), repeat=2))
seen = {}
for piv in itertools.combinations(coords, 4):
    piv = frozenset(piv)
    orb = min(tuple(sorted(act(g, piv))) for g in groups)
    seen.setdefault(orb, []).append(piv)
print("charts total", sum(len(v) for v in seen.values()), "orbits", len(seen))
for orb, lst in seen.items():
    print(len(lst), sorted(orb))
