"""Deterministic generator of olean/SubDefs.lean (defs + entry lemmas)."""
import re
from leandefs import HDR, DEFS, FTR
src = open('mksub2.py').read()
m0 = src[src.index("out.append('''/-- e'-lift") + len("out.append('''"):src.index("a1 • M1F c0 c1 c2 s0 s1 s2 l1 p1 q1''')") + len("a1 • M1F c0 c1 c2 s0 s1 s2 l1 p1 q1")]
DEFS2 = DEFS[:DEFS.index('/-- csF coordinates')] + DEFS[DEFS.index('def uB'):]
s = HDR + DEFS2 + m0 + '\n'
s += '''
lemma M0F_zero (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) (j : Fin 5) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, j) = (![p0, 0, 0, q0, 0] : Fin 5 → ℂ) j := rfl
lemma M1F_zero (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) (j : Fin 5) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, j) = (![p1, 0, 0, q1, 0] : Fin 5 → ℂ) j := rfl
lemma M0F_succ (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) (r : Fin 3) (j : Fin 5) :
    M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (r.succ, j) = cQm (aEm c0 c1 c2 e0 e1 e2) r j - l0 := by
  fin_cases r <;> fin_cases j <;> simp [M0F, cQm, aEm, fC] <;> ring
lemma M1F_succ (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) (r : Fin 3) (j : Fin 5) :
    M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (r.succ, j) = cQm (aSm c0 c1 c2 s0 s1 s2) r j - l1 := by
  fin_cases r <;> fin_cases j <;> simp [M1F, cQm, aSm, fC] <;> ring
'''
def rows(name):
    a = s.index(f'noncomputable def {name}'); b = s.index(': Fin 4 → Fin 5 → ℂ) p.1 p.2', a)
    rs = re.findall(r'!\[([^\[\]]*)\]', s[s.index('(![![', a) + 3:b])
    out = []
    for r in rs:
        parts, depth, cur = [], 0, ''
        for ch in r:
            depth += (ch == '(') - (ch == ')')
            if ch == ',' and depth == 0: parts.append(cur.strip()); cur = ''
            else: cur += ch
        parts.append(cur.strip()); out.append(parts)
    return out
add = []
for name, args in (('M0F', 'c0 c1 c2 e0 e1 e2 l0 p0 q0'), ('M1F', 'c0 c1 c2 s0 s1 s2 l1 p1 q1')):
    R = rows(name)
    for i in range(4):
        for j in range(5):
            add.append(f'@[simp] lemma {name}_{i}{j} ({args} : ℂ) : {name} {args} ({i}, {j}) = {R[i][j]} := rfl')
U = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
add += [f'lemma uB_{m}{j} : uB {m} {j} = {U[m][j]} := rfl' for m in range(3) for j in range(5)]
s += '\n' + '\n'.join(add) + '\n' + FTR
open('olean/SubDefs.lean', 'w').write(s)
