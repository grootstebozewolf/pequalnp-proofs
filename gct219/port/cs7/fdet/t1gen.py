from model import *; from leandefs import *
L = lambda e: str(e).replace('**', '^')
def cs(x): return '(-1-w)' if x != w else 'w'
pat, k = 'wwW', 1
c = pats[pat]; e, s, (l0,l1,p0,q0,p1,q1) = vars_k(k)
args = ' '.join(cs(x) for x in c) + ' ' + ' '.join(f'({x})' for x in e) + ' ' + ' '.join(f'({x})' for x in s) + ' l0 l1 p0 q0 p1 q1'
V = 'e0 e1 e2 s0 s1 s2'.split(); V = [v for v in V if v not in (f'e{k}', f's{k}')]
out = [HDR, DEFS]
for nm, f, simps in (('pR', pR, 'pR, s5, Fin.sum_univ_four'), ('yW', yW, 'yW, s5, Fin.sum_univ_four')):
    for (A0, A1) in ((1, 2),):
        t = MSF(c, e, s, l0, l1, p0, q0, p1, q1, A0, A1)
        P = sp.expand(f(t))
        out.append(f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\nlemma T_{nm} {{w {" ".join(V)} l0 l1 p0 q0 p1 q1:ℂ}} (h:{nm} (MSF {args} ({A0}) ({A1}))=0):({L(P)}:ℂ)=0:=by\n'
                   f'  simp (config := {{decide := true}}) only [{simps}, ite_true, ite_false, add_zero, zero_add] at h\n  simp [MSF, liftM, cQm, aEm, aSm, fC] at h\n  linear_combination h')
out.append(FTR)
open('T1.lean', 'w').write('\n'.join(out))
