"""RED cross-check: sympy model written from the Lean text of L482Defs (V482, M482, LN, LA482) vs the CAS systems
(csLBc.load = csL.system layer A + csLB level forms with mu), per chart: Q-linear spans of the coefficient sets must be equal."""
import sys, itertools, pickle, sympy as sp
from fractions import Fraction
import os as _os
PORT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # .../gct219/port (repo-relative)
sys.path.insert(0, PORT + '/r0/xsl5/cs')
from csL import reps
import csLBc
m1, m2, n1, n2 = M4 = sp.symbols('m1 m2 n1 n2')
def leanmodel(ch):
    (ra, ca), (rb, cb), (sa, ta), (sb, tb) = ch
    A1 = [[sp.Symbol(f'a_{r}{c}') for c in range(3)] for r in range(3)]; A2 = [[sp.Symbol(f'b_{r}{c}') for c in range(3)] for r in range(3)]
    B1 = [[sp.Symbol(f'c_{r}{c+3}') for c in range(2)] for r in range(3)]; B2 = [[sp.Symbol(f'd_{r}{c+3}') for c in range(2)] for r in range(3)]
    A1[ra][ca], A1[rb][cb], A2[ra][ca], A2[rb][cb] = 1, 0, 0, 1          # hp
    B1[sa][ta-3], B1[sb][tb-3], B2[sa][ta-3], B2[sb][tb-3] = 1, 0, 0, 1
    l = sp.symbols('lam0:4'); p = sp.symbols('p0:4'); q = sp.symbols('q0:4')
    V = [[m1*A1[r][0]+m2*A2[r][0], m1*A1[r][1]+m2*A2[r][1], m1*A1[r][2]+m2*A2[r][2], n1*B1[r][0]+n2*B2[r][0], n1*B1[r][1]+n2*B2[r][1]] for r in range(3)]
    lc4 = lambda x: m1*x[0]+m2*x[1]+n1*x[2]+n2*x[3]
    cQm = lambda V: [[V[r][j] - (V[r][0]+V[r][1]+V[r][2]+V[r][3]+V[r][4])/3 for j in range(5)] for r in range(3)]
    Zv = cQm(V)
    t = [[lc4(p), 0, 0, lc4(q), 0]] + [[Zv[r][j] + lc4(l) for j in range(5)] for r in range(3)]
    R5 = range(5)
    cW = sum(t[i][j] for i in range(4) for j in R5)
    pQ = sum(sum(t[a][j]*t[b][k] for a in range(4) for b in range(4) if a < b) for j in R5 for k in R5 if j != k)
    pR = sum(sum(t[a][j]*t[b][k]*t[c][mm] for a in range(4) for b in range(4) for c in range(4) if a < b < c) for j in R5 for k in R5 for mm in R5 if len({j,k,mm}) == 3)
    yW = sum(t[0][j]*t[1][k]*t[2][mm]*t[3][nn] for j in R5 for k in R5 for mm in R5 for nn in R5 if len({j,k,mm,nn}) == 4)
    uB = [[1,-1,0,0,0],[1,0,-1,0,0],[0,0,0,1,-1]]
    Q1 = lambda x: sum(x[j]*(t[1][k]+t[2][k]+t[3][k]) for j in R5 for k in R5 if j != k)
    R1 = lambda x: sum(x[j]*(t[1][k]*t[2][mm]+t[1][k]*t[3][mm]+t[2][k]*t[3][mm]) for j in R5 for k in R5 for mm in R5 if len({j,k,mm}) == 3)
    Y1 = lambda x: sum(x[j]*t[1][k]*t[2][mm]*t[3][nn] for j in R5 for k in R5 for mm in R5 for nn in R5 if len({j,k,mm,nn}) == 4)
    LN = [cW, pQ, pR, yW] + [f(uB[i]) for i in range(3) for f in (Q1, R1, Y1)]
    cs5 = lambda V, j: V[0][j]+V[1][j]+V[2][j]
    e5 = lambda V, j: V[0][j]*V[1][j]+V[0][j]*V[2][j]+V[1][j]*V[2][j]
    S1x = lambda Z, j: sum(Z[0][k]+Z[1][k]+Z[2][k] for k in R5 if k != j)
    rx = lambda Z, r, j: sum(Z[r][k] for k in R5 if k != j)
    Q2x = lambda Z, j: rx(Z,0,j)*rx(Z,1,j)+rx(Z,0,j)*rx(Z,2,j)+rx(Z,1,j)*rx(Z,2,j) - sum(Z[0][k]*Z[1][k]+Z[0][k]*Z[2][k]+Z[1][k]*Z[2][k] for k in R5 if k != j)
    G3x = lambda Z, j: sum(Z[0][k]*Z[1][mm]*Z[2][nn] for k in R5 for mm in R5 for nn in R5 if len({j,k,mm,nn}) == 4)
    LA = [f(j) - f(k) for (j, k) in ((1,0),(2,0),(4,3)) for f in (lambda j: cs5(V,j), lambda j: e5(V,j), lambda j: S1x(Zv,j), lambda j: Q2x(Zv,j), lambda j: G3x(Zv,j))]
    co = lambda L: [sp.expand(c) for e in L for c in (sp.Poly(sp.expand(e), *M4).coeffs() if sp.expand(e) != 0 else [])]
    return co(LA), co(LN)
def vec(e):
    P = sp.Poly(e); return {mon: Fraction(int(sp.numer(c)), int(sp.denom(c))) for mon, c in zip(P.monoms(), P.coeffs())}, P.gens
class Ech:
    def __init__(s): s.rows = {}
    def add(s, v):
        v = dict(v)
        while v:
            k = max(v)
            if k in s.rows:
                f = v[k]; r = s.rows[k]
                for kk, c in r.items():
                    nv = v.get(kk, 0) - f*c
                    if nv: v[kk] = nv
                    else: v.pop(kk, None)
            else:
                f = v[k]; s.rows[k] = {kk: c/f for kk, c in v.items()}; return True
        return False
def keyed(L, gens):
    out = []
    for e in L:
        P = sp.Poly(e, *gens); out.append({mon: Fraction(int(sp.numer(c)), int(sp.denom(c))) for mon, c in zip(P.monoms(), P.coeffs())})
    return out
if __name__ == '__main__':
    res = {}
    for ci in [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else range(18):
        ch = reps[ci]; LA, LN = leanmodel(ch); d = csLBc.load(ci)
        CA = d['A']; CB = [e for k in ('cW','pQ','pR','yW') for e in d[k]]
        gens = sorted({s for e in LA+LN+CA+CB for s in e.free_symbols}, key=str)
        out = []
        for nmx, X, Y in (('A', LA, CA), ('B', LN, CB)):
            ex, ey, exy = Ech(), Ech(), Ech()
            vx, vy = keyed(X, gens), keyed(Y, gens)
            rx_ = sum(ex.add(v) for v in vx); ry = sum(ey.add(v) for v in vy); rxy = sum(exy.add(v) for v in vx + vy)
            out.append((nmx, rx_, ry, rxy, rx_ == ry == rxy))
        res[ci] = out; print(ci, ch, out, 'MATCH' if all(o[-1] for o in out) else 'MISMATCH', flush=True)
    import json; json.dump({str(k): v for k, v in res.items()}, open(f'cross_{sys.argv[1].replace(",","_") if len(sys.argv)>1 else "all"}.json', 'w'))
