"""Vectorized permanent for numerical probes: perm of (1 + t) for a batch of t's."""
import itertools, numpy as np
PERMS = np.array(list(itertools.permutations(range(5), 4)))  # (120, 4)
def perm_batch(T):
    """T: (N, 4, 5) -> (N,) perm(1+T)"""
    A = 1 + T
    N = A.shape[0]
    out = np.zeros(N)
    for e in PERMS:
        out += A[:, 0, e[0]] * A[:, 1, e[1]] * A[:, 2, e[2]] * A[:, 3, e[3]]
    return out
