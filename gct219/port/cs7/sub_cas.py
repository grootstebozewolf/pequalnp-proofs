"""SubLevel core, chart-free: c0,c1,c2 symbolic (c^2+c+1 = 0), kappa = aV k 0 = 1.
T1 = lift(e): row0 (p1,0,0,q1,0), bottom e(r,j) - d1;  T2 = lift(k): row0 (p2,0,0,q2,0), bottom k(r,j) - d2.
Generators: for (al,be) in PTS, M = al*T1 + be*T2: cW, pQ, pR, yW of M; Q1, R1, Y1 (u_m, M) for the U_eta basis u_m."""
import sympy as sp, itertools, pickle, sys
c = sp.symbols('c0:3'); x = sp.symbols('x0:3'); y = sp.symbols('y0:3')
d1, d2, p1, q1, p2, q2 = sp.symbols('d1 d2 p1 q1 p2 q2')
f = lambda r, cc: [1, cc, -1-cc][r]
def ent(aA):  # cQ: v(r,j) = aA r j - (sum_l aA r l)/3
    return [[aA[r][j] - sum(aA[r])/3 for j in range(5)] for r in range(3)]
aE = [[f(r, c[j])*x[j] if j < 3 else 0 for j in range(5)] for r in range(3)]
aK = [[sp.Rational(1, 3) + f(r, c[j])*(y[j] - sp.Rational(1, 3)) if j < 3 else 0 for j in range(5)] for r in range(3)]
E, K = ent(aE), ent(aK)
T1 = [[p1, 0, 0, q1, 0]] + [[E[r][j] - d1 for j in range(5)] for r in range(3)]
T2 = [[p2, 0, 0, q2, 0]] + [[K[r][j] - d2 for j in range(5)] for r in range(3)]
U = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
def cW(t): return sum(t[i][j] for i in range(4) for j in range(5))
def pQ(t): return sum(t[a][j]*t[b][l] for j in range(5) for l in range(5) if j != l for a in range(4) for b in range(a+1, 4))
def pR(t): return sum(t[a][j]*t[b][l]*t[cc][m] for j in range(5) for l in range(5) for m in range(5) if len({j,l,m}) == 3 for a in range(4) for b in range(a+1, 4) for cc in range(b+1, 4))
def yW(t): return sum(t[0][j]*t[1][l]*t[2][m]*t[3][n] for j in range(5) for l in range(5) for m in range(5) for n in range(5) if len({j,l,m,n}) == 4)
def Q1(u, t): return sum(u[j]*(t[1][l]+t[2][l]+t[3][l]) for j in range(5) for l in range(5) if j != l)
def R1(u, t): return sum(u[j]*(t[1][l]*t[2][m]+t[1][l]*t[3][m]+t[2][l]*t[3][m]) for j in range(5) for l in range(5) for m in range(5) if len({j,l,m}) == 3)
def Y1(u, t): return sum(u[j]*t[1][l]*t[2][m]*t[3][n] for j in range(5) for l in range(5) for m in range(5) for n in range(5) if len({j,l,m,n}) == 4)
PTS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]
gens = []
for al, be in PTS:
    M = [[al*T1[i][j] + be*T2[i][j] for j in range(5)] for i in range(4)]
    for nm, F in (('cW', cW), ('pQ', pQ), ('pR', pR), ('yW', yW)):
        gens.append(((nm, al, be, None), sp.expand(F(M))))
    for m, u in enumerate(U):
        for nm, F in (('Q1', Q1), ('R1', R1), ('Y1', Y1)):
            gens.append(((nm, al, be, m), sp.expand(F(u, M))))
gens = [(k, g) for k, g in gens if g != 0]
print(len(gens), 'generators; max terms', max(len(sp.Add.make_args(g)) for _, g in gens), flush=True)
pickle.dump(gens, open('sub_gens.pkl', 'wb'))
