from leandefs import HDR, FTR
tags = [f'{p}{k}' for p in ('www', 'wwW', 'wWw', 'Www') for k in range(3)]
imp = ''.join(f'import SubC_{t}\n' for t in tags)
s = HDR.replace('import PEqualNP.Outside.L_gct_215\n', 'import PEqualNP.Outside.L_gct_215\n' + imp)
HK = '(hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))'
ARGS = '(e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)'
HH = '(H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1))'
for nm, hc, h1, h2 in (('www', 'c0', 'c1 = c0', 'c2 = c0'), ('wwW', 'c0', 'c1 = c0', 'c2 = -1 - c0'), ('wWw', 'c0', 'c1 = -1 - c0', 'c2 = c0'), ('Www', 'c1', 'c0 = -1 - c1', 'c2 = c1')):
    s += (f'theorem subCore_{nm} (c0 c1 c2 : ℂ) (hc : {hc} ^ 2 + {hc} + 1 = 0) (h1 : {h1}) (h2 : {h2})\n    {ARGS}\n    {HK}\n    {HH} : False := by\n'
          f'  subst h1 h2\n  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩\n  · exact core_{nm}0 hc H\n  · exact core_{nm}1 hc H\n  · exact core_{nm}2 hc H\n')
s += FTR + ''.join(f'#print axioms PEqualNP.Outside.L_gct_215.Br.subCore_{n}\n' for n in ('www', 'wwW', 'wWw', 'Www'))
open('olean/SubCores.lean', 'w').write(s)
