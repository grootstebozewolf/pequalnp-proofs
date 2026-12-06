from model import *; from leandefs import *
L = lambda e: str(e).replace('**', '^')
def cs(x): return '(-1-w)' if x != w else 'w'
# generic expansions
def tv(i, j): return f't ({i}, {j})'
def gexp(name):
    T = [[sp.Symbol(f'T{i}{j}') for j in range(5)] for i in range(4)]
    P = sp.expand({'pQ': pQ, 'pR': pR, 'yW': yW, 'cW': cW}[name](T))
    s = L(P)
    import re
    s = re.sub(r'T(\d)(\d)', lambda m: f't ({m.group(1)}, {m.group(2)})', s)
    return s
out = [HDR, DEFS]
for nm, simps, hb in (('pQ', 'pQ, s5, Fin.sum_univ_four', 4000000), ('pR', 'pR, s5, Fin.sum_univ_four', 12000000), ('yW', 'yW, s5', 12000000)):
    out.append(f'set_option maxHeartbeats {hb} in\nset_option maxRecDepth 65536 in\nlemma {nm}_exp (t : aC) : {nm} t = {gexp(nm)} := by\n  simp (config := {{decide := true}}) only [{simps}, ite_true, ite_false, add_zero, zero_add]\n  ring')
# entry lemma
out.append('''lemma MSF_0 (c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 : ℂ) (j : Fin 5) :
    MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 (0, j) = a0 * (![p0, 0, 0, q0, 0] : Fin 5 → ℂ) j + a1 * (![p1, 0, 0, q1, 0] : Fin 5 → ℂ) j := by
  simp [MSF, liftM]
lemma MSF_s (c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 : ℂ) (r : Fin 3) (j : Fin 5) :
    MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 (r.succ, j) = a0 * (cQm (aEm c0 c1 c2 e0 e1 e2) r j - l0) + a1 * (cQm (aSm c0 c1 c2 s0 s1 s2) r j - l1) := by
  fin_cases r <;> simp [MSF, liftM]''')
# explicit entries per pattern/chart as lemma-free: use simp only with these
pat, k = 'wwW', 1
c = pats[pat]; e, s, (l0,l1,p0,q0,p1,q1) = vars_k(k)
args = ' '.join(cs(x) for x in c) + ' ' + ' '.join(f'({x})' for x in e) + ' ' + ' '.join(f'({x})' for x in s) + ' l0 l1 p0 q0 p1 q1'
V = [v for v in 'e0 e1 e2 s0 s1 s2'.split() if v not in (f'e{k}', f's{k}')]
for nm, f in (('pQ', pQ), ('pR', pR), ('yW', yW)):
    A0, A1 = 1, 2
    t = MSF(c, e, s, l0, l1, p0, q0, p1, q1, A0, A1)
    P = sp.expand(f(t))
    out.append(f'set_option maxHeartbeats 4000000 in\nlemma T_{nm} {{w {" ".join(V)} l0 l1 p0 q0 p1 q1:ℂ}} (h:{nm} (MSF {args} ({A0}) ({A1}))=0):({L(P)}:ℂ)=0:=by\n'
               f'  rw [{nm}_exp] at h\n  simp only [show (1:Fin 4) = (0:Fin 3).succ from rfl, show (2:Fin 4) = (1:Fin 3).succ from rfl, show (3:Fin 4) = (2:Fin 3).succ from rfl, MSF_0, MSF_s] at h\n'
               f'  simp only [cQm, aEm, aSm, fC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.cons_val_succ] at h\n  linear_combination h')
out.insert(1, 'set_option profiler true\nset_option profiler.threshold 2000\n')
out.append(FTR)
open('T2.lean', 'w').write('\n'.join(out))
