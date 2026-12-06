"""Lean-faithful model of Br.LN (Br.MSF ...) in csF coordinates (gauge col 0).
MSF c e s l0 l1 p0 q0 p1 q1 a0 a1: row0 = a0*(p0,0,0,q0,0)+a1*(p1,0,0,q1,0);
row r+1, col j = a0*(cQm aE r j - l0) + a1*(cQm aS r j - l1),
aE r j = fC c_j r * e_j (j<3), 0 (j>=3);  aS r j = fC c_j r * s_j (j<3), 1 (j>=3)."""
import sympy as sp
w = sp.Symbol('w'); a0, a1 = sp.symbols('a0 a1')
uB = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
pats = {'www': (w, w, w), 'wwW': (w, w, -1-w), 'wWw': (w, -1-w, w), 'Www': (-1-w, w, w)}
fC = lambda c, r: [1, c, -1-c][r]
def cQm(A): return [[A[r][j] - sum(A[r])/3 for j in range(5)] for r in range(3)]
def vars_k(k):
    e = [sp.Symbol(f'e{j}') for j in range(3)]; s = [sp.Symbol(f's{j}') for j in range(3)]
    e[k] = sp.Integer(1); s[k] = sp.Integer(0)
    return e, s, sp.symbols('l0 l1 p0 q0 p1 q1')
def MSF(c, e, s, l0, l1, p0, q0, p1, q1, A0=a0, A1=a1):
    aE = [[fC(c[j], r)*e[j] if j < 3 else 0 for j in range(5)] for r in range(3)]
    aS = [[fC(c[j], r)*s[j] if j < 3 else 1 for j in range(5)] for r in range(3)]
    E, S = cQm(aE), cQm(aS)
    row0 = [A0*p0 + A1*p1, 0, 0, A0*q0 + A1*q1, 0]
    return [row0] + [[A0*(E[r][j] - l0) + A1*(S[r][j] - l1) for j in range(5)] for r in range(3)]
def cW(t): return sum(t[i][j] for i in range(4) for j in range(5))
def pQ(t): return sum(t[a][j]*t[b][l] for j in range(5) for l in range(5) if j != l for a in range(4) for b in range(4) if a < b)
def pR(t): return sum(t[a][j]*t[b][l]*t[c][m] for j in range(5) for l in range(5) for m in range(5) if len({j, l, m}) == 3 for a in range(4) for b in range(4) for c in range(4) if a < b < c)
def yW(t): return sum(t[0][j]*t[1][l]*t[2][m]*t[3][n] for j in range(5) for l in range(5) for m in range(5) for n in range(5) if len({j, l, m, n}) == 4)
def Q1(x, t): return sum(x[j]*(t[1][l]+t[2][l]+t[3][l]) for j in range(5) for l in range(5) if j != l)
def R1(x, t): return sum(x[j]*(t[1][l]*t[2][m]+t[1][l]*t[3][m]+t[2][l]*t[3][m]) for j in range(5) for l in range(5) for m in range(5) if len({j, l, m}) == 3)
def Y1(x, t): return sum(x[j]*t[1][l]*t[2][m]*t[3][n] for j in range(5) for l in range(5) for m in range(5) for n in range(5) if len({j, l, m, n}) == 4)
# LN components in Lean order: cW, pQ, pR, yW, then for m: Q1, R1, Y1
FORMS = [('cW', None, 1), ('pQ', None, 2), ('pR', None, 3), ('yW', None, 4)] + [(f, m, d) for m in range(3) for f, d in (('Q1', 1), ('R1', 2), ('Y1', 3))]
def form(name, m, t):
    return {'cW': cW, 'pQ': pQ, 'pR': pR, 'yW': yW}[name](t) if m is None else {'Q1': Q1, 'R1': R1, 'Y1': Y1}[name](uB[m], t)
wp = sp.Poly(w**2 + w + 1, w)
def redw(g): return sp.expand(sp.rem(sp.Poly(sp.expand(g), w), wp).as_expr()) if g != 0 else sp.Integer(0)
PTS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]
def coeffgens(pat, k):
    c = pats[pat]; e, s, (l0, l1, p0, q0, p1, q1) = vars_k(k)
    t = MSF(c, e, s, l0, l1, p0, q0, p1, q1)
    out = []
    for name, m, d in FORMS:
        F = sp.Poly(sp.expand(form(name, m, t)), a0, a1)
        for i in range(d + 1):
            g = redw(F.coeff_monomial(a0**i * a1**(d - i)))
            out.append(((name, m, i), d, g))
    return out
