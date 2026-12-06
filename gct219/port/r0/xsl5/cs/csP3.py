import sympy as sp
from csL import mats, system, reps
from csL2 import nondeg
ch = reps[6]; eA = system(ch); NA, NB = nondeg(ch); V, (A1, A2, B1, B2) = mats(*ch)
S = sp.Symbol
pt = {S('a_01'): 1, S('a_02'): 1, S('a_11'): 0, S('a_12'): 0, S('a_20'): -1, S('a_21'): -1, S('a_22'): -1,
      S('b_01'): 0, S('b_02'): 0, S('b_11'): 1, S('b_12'): 1, S('b_20'): -1, S('b_21'): -1, S('b_22'): -1,
      S('c_13'): 0, S('c_14'): 1, S('c_23'): 0, S('c_24'): 0, S('d_13'): 1, S('d_14'): 0, S('d_23'): 0, S('d_24'): 0}
print('chart', ch, 'layer-A eqs', len(eA), 'all vanish:', all(sp.expand(e.xreplace(pt)) == 0 for e in eA))
print('rank3 P (some N_A != 0):', [x.xreplace(pt) for x in NA], ' rank3 Q:', [x.xreplace(pt) for x in NB])
show = lambda M, cols: [[sp.sympify(M[(r, j)]).xreplace(pt) for j in cols] for r in range(3)]
for nm, M, cols in (('A1', A1, range(3)), ('A2', A2, range(3)), ('B1', B1, (3, 4)), ('B2', B2, (3, 4))): print(nm, show(M, cols))
print('aV(A1,0), aV(A2,0):', sum(sp.sympify(A1[(r, 0)]).xreplace(pt) for r in range(3)), sum(sp.sympify(A2[(r, 0)]).xreplace(pt) for r in range(3)))
# rank checks in aA coords: span(A1,A2,J_P) on P and span(B1,B2,J_Q) on Q
vecP = lambda M: [sp.sympify(M[(r, j)]).xreplace(pt) for r in range(3) for j in range(3)]
vecQ = lambda M: [sp.sympify(M[(r, j)]).xreplace(pt) for r in range(3) for j in (3, 4)]
print('rank span(A1,A2,J_P) =', sp.Matrix([vecP(A1), vecP(A2), [1]*9]).rank(), ' rank span(B1,B2,J_Q) =', sp.Matrix([vecQ(B1), vecQ(B2), [1]*6]).rank())
