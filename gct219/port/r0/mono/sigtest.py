"""Linear conditions for d=4: sigma_j = alpha + beta eta_j and a+b+sum sigma = 0.
Check at numerical candidate: sigma =? alpha*1 + beta*eta."""
import numpy as np, re
from decode import decode
np.set_printoptions(precision=6, suppress=True, linewidth=200)
data = {}
for fn in ["num_a.out", "num_b.out"]:
    for line in open(fn).read().replace("\n ", " ").split("\n"):
        m = re.match(r"(\S+) best residual (\S+) .* x = \[(.*)\]", line.strip())
        if m: data[m.group(1)] = np.array([float(t) for t in m.group(3).split()])
for typ, x in data.items():
    d = decode(x, typ)
    v = d["v"]
    sig = v[1:].sum(axis=0)
    M = np.vstack([np.ones(5), d["eta"]]).T
    coef, *_ = np.linalg.lstsq(M, sig, rcond=None)
    print(typ, "sigma", sig, " proj residual on span(1,eta):", np.linalg.norm(M@coef - sig), " total sum v:", v.sum())
