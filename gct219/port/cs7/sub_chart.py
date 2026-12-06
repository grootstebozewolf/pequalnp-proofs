"""Per pattern and chart k: certificate x_k^N = sum_i m_i * C_i, where C_i = alpha/beta-coefficients of the level forms of
alpha*T1 + beta*T2 (homogeneous in the T1 variables x, d1, p1, q1); each C_i is also written as a rational combination of the
evaluations at PTS, which is what Lean has.  Output: cert[(pat, k)] = (N, [(form, m, {pt: weight}), multiplier_str])."""
import sympy as sp, re, subprocess, pickle, time, sys
sys.path.insert(0, '.')
import importlib.util
spec = importlib.util.spec_from_file_location('sc', 'sub_cas.py')
src = open('sub_cas.py').read().split('PTS = ')[0]
ns = {}; exec(src, ns)
al, be = sp.symbols('al be')
w = sp.Symbol('w'); c = ns['c']; x = ns['x']; y = ns['y']
T1, T2, U = ns['T1'], ns['T2'], ns['U']
M = [[al*T1[i][j] + be*T2[i][j] for j in range(5)] for i in range(4)]
forms = []
for nm in ('cW', 'pQ', 'pR', 'yW'): forms.append(((nm, None), ns[nm](M)))
for m, u in enumerate(U):
    for nm in ('Q1', 'R1', 'Y1'): forms.append(((nm, m), ns[nm](u, M)))
PTS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]
coefgens = []   # (key, a, poly-in-c, evalweights)
for key, F in forms:
    P = sp.Poly(sp.expand(F), al, be)
    d = P.total_degree()
    pts = PTS[:d+1]
    V = sp.Matrix([[pa**a * pb**(d-a) for a in range(d+1)] for pa, pb in pts])
    Vi = V.inv()
    for a in range(d+1):
        Ca = sp.expand(P.coeff_monomial(al**a * be**(d-a)))
        if Ca == 0: continue
        wts = {pts[q]: Vi[a, q] for q in range(d+1) if Vi[a, q] != 0}
        coefgens.append((key, a, Ca, wts))
print(len(coefgens), 'coefficient generators', flush=True)
pickle.dump(coefgens, open('sub_coefgens.pkl', 'wb'))
