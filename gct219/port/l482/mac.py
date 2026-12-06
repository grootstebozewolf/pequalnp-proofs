"""Degree-D Macaulay certificate: 1 = sum_i c_i g_i with deg(c_i)+deg(g_i) <= D, exact over Q (flint), sympy-verified.
Original chart coordinates (no elimination). Usage: mac.py ci ND(i.j|noND) groups D [tag]"""
import sys, pickle, time, itertools, sympy as sp, flint
sys.path.insert(0, '/workspace/pequalnp/gct219/port/r0/xsl5/cs')
from csL import reps
from csL2 import nondeg
import csLBc
def macaulay(gens, D, label, verbose=True):
    t0 = time.time()
    vs = sorted({s for e in gens for s in e.free_symbols}, key=str); nv = len(vs)
    polys = [sp.Poly(e, *vs) for e in gens]
    gd = [p.total_degree() for p in polys]
    def mons(k):  # exponent tuples of total degree <= k
        out = []
        for dd in range(k + 1):
            for c in itertools.combinations_with_replacement(range(nv), dd):
                ex = [0]*nv
                for j in c: ex[j] += 1
                out.append(tuple(ex))
        return out
    cols = []; colterms = []
    rowidx = {}
    for i, p in enumerate(polys):
        if gd[i] > D: continue
        terms = p.terms()
        for m in mons(D - gd[i]):
            cols.append((i, m)); ct = []
            for ex, c in terms:
                key = tuple(a + b for a, b in zip(ex, m))
                r = rowidx.setdefault(key, len(rowidx)); ct.append((r, c))
            colterms.append(ct)
    zero = tuple([0]*nv); r1 = rowidx.setdefault(zero, len(rowidx))
    nr, nc = len(rowidx), len(cols)
    print(label, f'D={D} vars {nv} gens {len(gens)} (used {sum(1 for x in gd if x<=D)}) matrix {nr}x{nc}', flush=True)
    P = 2147483629
    M = flint.nmod_mat(nr, nc + 1, P)
    for j, ct in enumerate(colterms):
        for r, c in ct: M[r, j] = int(sp.Rational(c).p * pow(int(sp.Rational(c).q), -1, P)) % P
    M[r1, nc] = 1
    R, rank = M.rref()
    # inconsistent iff a pivot in the rhs column
    piv = []; row = 0
    for j in range(nc + 1):
        if row < rank and int(R[row, j]) == 1 and all(int(R[row, k]) == 0 for k in range(j)):
            piv.append(j); row += 1
    if nc in piv: print(label, 'NO certificate at degree', D, f'{time.time()-t0:.0f}s', flush=True); return None
    print(label, 'solvable mod p; rank', rank, f'{time.time()-t0:.0f}s', flush=True)
    # exact: columns = pivots; rows: independent rows of M[:, piv]
    k = len(piv)
    Mt = flint.nmod_mat(k, nr, P)
    for jj, j in enumerate(piv):
        for r, c in colterms[j]: Mt[jj, r] = int(sp.Rational(c).p * pow(int(sp.Rational(c).q), -1, P)) % P
    Rt, rk2 = Mt.rref(); rows = []; row = 0
    for j in range(nr):
        if row < rk2 and int(Rt[row, j]) == 1 and all(int(Rt[row, kk]) == 0 for kk in range(j)): rows.append(j); row += 1
    rpos = {r: ii for ii, r in enumerate(rows)}
    A = flint.fmpq_mat(k, k); b = flint.fmpq_mat(k, 1)
    for jj, j in enumerate(piv):
        for r, c in colterms[j]:
            if r in rpos: A[rpos[r], jj] = flint.fmpq(int(sp.Rational(c).p), int(sp.Rational(c).q))
    if r1 in rpos: b[rpos[r1], 0] = 1
    x = A.solve(b)
    cof = [0]*len(gens)
    for jj, j in enumerate(piv):
        v = x[jj, 0]
        if v != 0:
            i, m = cols[j]; cof[i] += sp.Rational(int(v.p), int(v.q)) * sp.Mul(*[s**e for s, e in zip(vs, m)])
    tot = sp.expand(sum(c*g for c, g in zip(cof, gens)))
    ok = tot == 1
    nz = sum(1 for c in cof if c != 0); nt = sum(len(sp.Add.make_args(sp.expand(c))) for c in cof if c != 0)
    prod = sum(len(sp.Add.make_args(sp.expand(c)))*len(sp.Add.make_args(g)) for c, g in zip(cof, gens) if c != 0)
    print(label, 'cert', 'VERIFIED (sympy exact)' if ok else 'WRONG', f'{nz}/{len(gens)} gens, {nt} cofactor terms, products {prod}', f'{time.time()-t0:.0f}s', flush=True)
    return (gens, cof, ok, nz, nt, prod) if ok else None
if __name__ == '__main__':
    ci, nd, groups, D = int(sys.argv[1]), sys.argv[2], sys.argv[3].split(','), int(sys.argv[4])
    d = csLBc.load(ci); NA, NB = nondeg(reps[ci]); z1, z2 = sp.symbols('z1 z2')
    gens = [e for g in groups for e in d[g]]
    if nd != 'noND': ia, ib = map(int, nd.split('.')); gens += [z1*NA[ia]-1, z2*NB[ib]-1]
    r = macaulay(gens, D, f'{ci} {nd} {groups}')
    if r: pickle.dump(r, open(f'mac_{ci}_{nd}_{D}.pkl', 'wb'))
