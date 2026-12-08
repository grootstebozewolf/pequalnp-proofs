"""t550u step 4: Python twin of RB.toP and of the Lean mirror ASTs (must match the Lean defs in the emitted file 1:1)."""
import re, os
from math import lcm
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); OLEAN = os.path.join(HERE, '..', '..', 'olean')
NV = 44
VARS = ['a_12','a_20','a_21','a_22','b_12','b_20','b_21','b_22','c_14','c_24','d_14','d_24','lam0','lam1','lam2','lam3',
        'p0','p1','p2','p3','q0','q1','q2','q3','z1','z2',
        'a_01','a_02','a_10','b_01','b_02','b_10','c_04','c_23','d_04','d_23','a_00','a_11','b_00','b_11','c_03','c_13','d_03','d_13']
IDX = {v: i for i, v in enumerate(VARS)}
def atom(a, r, c):
    nm = {'A1': f'a_{r}{c}', 'A2': f'b_{r}{c}', 'B1': f'c_{r}{c + 3}', 'B2': f'd_{r}{c + 3}', 'l': f'lam{r}', 'p': f'p{r}', 'q': f'q{r}'}[a]
    return ('v', IDX[nm])
def leanAtom(i):
    v = VARS[i]
    if v == 'z1': return '(1 - A1 1 2 - A2 1 2)⁻¹'
    if v == 'z2': return '(1 - B1 2 1 - B2 2 1)⁻¹'
    if v.startswith('lam'): return f'l {v[3]}'
    if v[0] in 'pq': return f'{v[0]} {v[1]}'
    r, c = int(v[2]), int(v[3])
    return {'a': f'A1 {r} {c}', 'b': f'A2 {r} {c}', 'c': f'B1 {r} {c - 3}', 'd': f'B2 {r} {c - 3}'}[v[0]]
# ---- toP twin ----
def toP(e):
    t = e[0]
    if t == 'c': return (1, {0: e[1]} if e[1] != 0 else {})
    if t == 'v':
        assert e[1] < NV; return (1, {256 ** e[1]: 1})
    if t in ('add', 'sub'):
        d1, p1 = toP(e[1]); d2, p2 = toP(e[2]); g = lcm(d1, d2); s = 1 if t == 'add' else -1
        r = {k: v * (g // d1) for k, v in p1.items()}
        for k, v in p2.items():
            r[k] = r.get(k, 0) + s * v * (g // d2)
            if r[k] == 0: del r[k]
        return (g, r)
    if t == 'neg':
        d, p = toP(e[1]); return (d, {k: -v for k, v in p.items()})
    if t == 'mul':
        d1, p1 = toP(e[1])
        if not p1: return (1, {})
        d2, p2 = toP(e[2])
        for k in list(p1) + list(p2):
            assert all(((k >> (8 * i)) & 255) < 128 for i in range(NV)), 'guard'
        r = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                r[k1 + k2] = r.get(k1 + k2, 0) + v1 * v2
        return (d1 * d2, {k: v for k, v in r.items() if v})
    if t == 'dv':
        assert e[2] != 0; d, p = toP(e[1]); return (d * e[2], p)
    raise ValueError(t)
def lean(e):
    t = e[0]
    if t == 'c': return f'(.c {e[1]})' if e[1] >= 0 else f'(.c ({e[1]}))'
    if t == 'v': return f'(.v {e[1]})'
    if t == 'neg': return f'(.neg {lean(e[1])})'
    if t == 'dv': return f'(.dv {lean(e[1])} {e[2]})'
    return f'(.{t} {lean(e[1])} {lean(e[2])})'
# ---- explicit coefficient defs (L482Extract / L482ExtractB) ----
def defbody(name):
    for fn in ('L482Extract.lean', 'L482ExtractB.lean'):
        txt = open(os.path.join(OLEAN, fn)).read()
        m = re.search(rf'^def {name} \(A1 A2 : Fin 3 → Fin 3 → ℂ\) \(B1 B2 : Fin 3 → Fin 2 → ℂ\) \(l p q : Fin 4 → ℂ\) : ℂ :=\n  (.*)$', txt, re.M)
        if m: return m.group(1)
    raise KeyError(name)
def parse_explicit(body):
    terms = body.split(' + ')
    acc = None
    for t in terms:
        fs = t.split(' * ')
        m = re.fullmatch(r'\((-?\d+)(?:/(\d+))? : ℂ\)', fs[0]); assert m, t
        e = ('c', int(m.group(1))) if m.group(2) is None else ('dv', ('c', int(m.group(1))), int(m.group(2)))
        for f in fs[1:]:
            m2 = re.fullmatch(r'\((A1|A2|B1|B2|l|p|q) (\d)(?: (\d))?\)( \^ 2)?', f); assert m2, f
            a = atom(m2.group(1), int(m2.group(2)), int(m2.group(3) or 0))
            e = ('mul', e, ('mul', a, a) if m2.group(4) else a)
        acc = e if acc is None else ('add', acc, e)
    return acc
# ---- Y1C generic mirror ----
def sum5(f):
    return ('add', ('add', ('add', ('add', f(0), f(1)), f(2)), f(3)), f(4))
def dl4E(j, k, l, n):
    return ('c', 0) if (j == k or j == l or j == n or k == l or k == n or l == n) else ('c', 1)
MONOS = ['3000','2100','2010','2001','1200','1110','1101','1020','1011','1002','0300','0210','0201','0120','0111','0102','0030','0021','0012','0003']
def y1k_terms(mono):
    txt = open(os.path.join(OLEAN, 'L482ChunkY1.lean')).read()
    m = re.search(rf'^def Y1K{mono} \(x : Fin 5 → ℂ\) \(T1 T2 T3 T4 : aC\) \(j k l n : Fin 5\) : ℂ :=\n  (.*)$', txt, re.M)
    out = []
    for t in m.group(1).split(' + '):
        mm = re.fullmatch(r'x j \* T(\d) \(1, k\) \* T(\d) \(2, l\) \* T(\d) \(3, n\)', t); assert mm, t
        out.append(tuple(int(g) for g in mm.groups()))
    return out
def Y1KE(mono, x, T, j, k, l, n):
    acc = None
    for a, b, c in y1k_terms(mono):
        e = ('mul', ('mul', ('mul', x(j), T[a - 1]((1, k))), T[b - 1]((2, l))), T[c - 1]((3, n)))
        acc = e if acc is None else ('add', acc, e)
    return acc
def Y1CE(mono, x, T):
    return sum5(lambda j: sum5(lambda k: sum5(lambda l: sum5(lambda n: ('mul', dl4E(j, k, l, n), Y1KE(mono, x, T, j, k, l, n))))))
UB = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
def uBE(i): return lambda j: ('c', UB[i][j])
def lc4E(m, xs): return ('add', ('add', ('add', ('mul', m[0], xs(0)), ('mul', m[1], xs(1))), ('mul', m[2], xs(2))), ('mul', m[3], xs(3)))
def V482E(m, r):
    def f(j):
        if j < 3: return ('add', ('mul', m[0], atom('A1', r, j)), ('mul', m[1], atom('A2', r, j)))
        return ('add', ('mul', m[2], atom('B1', r, j - 3)), ('mul', m[3], atom('B2', r, j - 3)))
    return f
def cQmE(V, j):
    return ('sub', V(j), ('dv', ('add', ('add', ('add', ('add', V(0), V(1)), V(2)), V(3)), V(4)), 3))
def M482E(m):
    def T(rc):
        r, c = rc
        if r == 0: return [lc4E(m, lambda k: atom('p', k, 0)), ('c', 0), ('c', 0), lc4E(m, lambda k: atom('q', k, 0)), ('c', 0)][c]
        return ('add', cQmE(V482E(m, r - 1), c), lc4E(m, lambda k: atom('l', k, 0)))
    return T
UNIT = [[('c', 1 if a == u else 0) for a in range(4)] for u in range(4)]
def Y1C_ast(i, mono):
    return Y1CE(mono, uBE(i), [M482E(UNIT[u]) for u in range(4)])
# ---- t551u: generic K-chunk families (Y1 with x; pR 3 slots / dl3; yW 4 slots / dl4) ----
FAM = {'Y1': ('L482ChunkY1.lean', 4, True), 'pR': ('L482ChunkPR.lean', 3, False), 'yW': ('L482ChunkYW.lean', 4, False)}
MONOS_PR = MONOS
MONOS_YW = ['4000','3100','3010','3001','2200','2110','2101','2020','2011','2002','1300','1210','1201','1120','1111','1102','1030','1021','1012','1003',
            '0400','0310','0301','0220','0211','0202','0130','0121','0112','0103','0040','0031','0022','0013','0004']
_KC = {}
def k_terms(fam, mono):
    """list of terms; each term = list of factors ('x', col) or (Tidx, row, col) with col in 'jkln'."""
    if (fam, mono) in _KC: return _KC[(fam, mono)]
    fn, ns, hasx = FAM[fam]
    txt = open(os.path.join(OLEAN, fn)).read()
    sig = r'\(x : Fin 5 → ℂ\) ' if hasx else ''
    idx = ' '.join('jkln'[:ns])
    m = re.search(rf'^def {fam}K{mono} {sig}\(T1 T2 T3 T4 : aC\) \({idx} : Fin 5\) : ℂ :=\n  (.*)$', txt, re.M)
    out = []
    for t in m.group(1).split(' + '):
        fs = []
        for f in t.split(' * '):
            if f == 'x j': fs.append(('x', 'j')); continue
            mm = re.fullmatch(r'T(\d) \((\d), ([jkln])\)', f); assert mm, f
            fs.append((int(mm.group(1)), int(mm.group(2)), mm.group(3)))
        out.append(fs)
    _KC[(fam, mono)] = out
    return out
def dl3E(j, k, l):
    return ('c', 0) if (j == k or j == l or k == l) else ('c', 1)
def KE(fam, mono, x, T, cols):
    acc = None
    for fs in k_terms(fam, mono):
        e = None
        for f in fs:
            a = x(cols['j']) if f[0] == 'x' else T[f[0] - 1]((f[1], cols[f[2]]))
            e = a if e is None else ('mul', e, a)
        acc = e if acc is None else ('add', acc, e)
    return acc
def CE(fam, mono, x, T):
    ns = FAM[fam][1]
    if ns == 3:
        return sum5(lambda j: sum5(lambda k: sum5(lambda l: ('mul', dl3E(j, k, l), KE(fam, mono, x, T, {'j': j, 'k': k, 'l': l})))))
    return sum5(lambda j: sum5(lambda k: sum5(lambda l: sum5(lambda n: ('mul', dl4E(j, k, l, n), KE(fam, mono, x, T, {'j': j, 'k': k, 'l': l, 'n': n}))))))
def fam_ast(name):
    """name: Y1C<mono>_u<i> | pRC<mono> | yWC<mono>"""
    T = [M482E(UNIT[u]) for u in range(4)]
    if name.startswith('Y1C'): return CE('Y1', name[3:7], uBE(int(name[-1])), T)
    if name.startswith('pRC'): return CE('pR', name[3:7], None, T)
    if name.startswith('yWC'): return CE('yW', name[3:7], None, T)
    raise KeyError(name)
def KE_lean(fam, mono):
    acc = None
    for fs in k_terms(fam, mono):
        e = None
        for f in fs:
            a = '(x j)' if f[0] == 'x' else f'(T{f[0]} ({f[1]}, {f[2]}))'
            e = a if e is None else f'(.mul {e} {a})'
        acc = e if acc is None else f'(.add {acc} {e})'
    return acc
