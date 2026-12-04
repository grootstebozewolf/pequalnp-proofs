import numpy as np, re
from decode import decode
np.set_printoptions(precision=10, suppress=True, linewidth=200)
data = {}
for fn in ["num_a.out", "num_b.out"]:
    for line in open(fn).read().replace("\n ", " ").split("\n"):
        m = re.match(r"(\S+) best residual (\S+) .* x = \[(.*)\]", line.strip())
        if m:
            typ = m.group(1); xs = [float(t) for t in m.group(3).replace("\n", " ").split()]
            data[typ] = (float(m.group(2)), np.array(xs))
for typ, (res, x) in data.items():
    d = decode(x, typ)
    print(f"=== {typ}  residual {res:.2e}  lambda {d['lam']}  eta {d['eta']}")
    print("v =\n", d["v"])
    rng = np.random.default_rng(5); worst = 0
    PERMS = list(__import__("itertools").permutations(range(5), 4))
    for _ in range(30):
        s = rng.normal(size=3); c = rng.normal()
        t = np.zeros((4, 5)); t[0] = sum(s[l]*d["U"][l] for l in range(3)); t += c*d["v"]
        A = 1 + t
        worst = max(worst, abs(sum(np.prod([A[r, e[r]] for r in range(4)]) for e in PERMS) - 120))
    print("  sampled max |perm-120|:", worst)
