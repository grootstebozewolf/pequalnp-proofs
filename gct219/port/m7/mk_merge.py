"""Merged scratch (ak7 + cs7, csF SubLevel). Deterministic. usage: mk_merge.py red|green"""
import sys, re
mode = sys.argv[1]
src = open('../ak7/Port7a4.lean').read()
# imports
imp = 'import SubDefs' if mode == 'red' else 'import SubCores'
src = src.replace('import PEqualNP.Outside.L_gct_215\nimport AkCores', 'import PEqualNP.Outside.L_gct_215\nimport AkCores\n' + imp, 1)
# drop Q1/R1/Y1/s5 (now in SubDefs)
a = src.index('def Q1 (x : Fin 5 → ℂ) (t : aC) : ℂ :='); b = src.index('set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 20000 in\nlemma pQ_split')
assert 'lemma s5' in src[a:b]; src = src[:a] + src[b:]
HK = '(hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))'
ARGS = '(e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)'
HH = '(H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1))'
STUBS = ''
for nm, hc, h1, h2 in (('www', 'c0', 'c1 = c0', 'c2 = c0'), ('wwW', 'c0', 'c1 = c0', 'c2 = -1 - c0'), ('wWw', 'c0', 'c1 = -1 - c0', 'c2 = c0'), ('Www', 'c1', 'c0 = -1 - c1', 'c2 = c1')):
    STUBS += f'theorem subCore_{nm} (c0 c1 c2 : ℂ) (hc : {hc} ^ 2 + {hc} + 1 = 0) (h1 : {h1}) (h2 : {h2})\n    {ARGS}\n    {HK}\n    {HH} : False := by\n  sorry\n'
CALL = 'e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 hk H'
BR = '''namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

/-! SubLevel (P7aCs gap) in csF coordinates: rowZ U_eta + a lift of e' (Fourier, e'_k = 1) + a lift of
 vs = -3k - (2/3)1 + s e' (Fourier on cols 0..2 with vs_k = 0, aA = 1 on cols 3,4) is never level-null. -/
''' + (STUBS if mode == 'red' else '') + f'''
theorem subCoreAll {{c0 c1 c2 ω : ℂ}} (hω : ω ^ 2 + ω + 1 = 0)
    (R0 : c0 = ω ∨ c0 = -1 - ω) (R1' : c1 = ω ∨ c1 = -1 - ω) (R2 : c2 = ω ∨ c2 = -1 - ω)
    {ARGS}
    {HK}
    {HH} : False := by
  have h' : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by linear_combination hω
  rcases R0 with h0 | h0 <;> rcases R1' with h1 | h1 <;> rcases R2 with h2 | h2 <;> subst c0 c1 c2
  · exact subCore_www ω ω ω hω rfl rfl {CALL}
  · exact subCore_wwW ω ω (-1 - ω) hω rfl rfl {CALL}
  · exact subCore_wWw ω (-1 - ω) ω hω rfl rfl {CALL}
  · exact subCore_Www ω (-1 - ω) (-1 - ω) h' (by ring) rfl {CALL}
  · exact subCore_Www (-1 - ω) ω ω hω rfl rfl {CALL}
  · exact subCore_wWw (-1 - ω) ω (-1 - ω) h' (by ring) rfl {CALL}
  · exact subCore_wwW (-1 - ω) (-1 - ω) ω h' rfl (by ring) {CALL}
  · exact subCore_www (-1 - ω) (-1 - ω) (-1 - ω) h' rfl rfl {CALL}

lemma decompI {{L : Submodule ℂ aC}} {{i : Fin 4}} {{x : Ac.Af.bI}} (hx : x ∈ Ac.Af.W L i) :
    ∃ c : ℂ, ∃ t ∈ L, ∀ r : Fin 3, ∀ j, t (Equiv.swap 0 i r.succ, j) = x (r, j) - c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨c, t, ht, fun r j => ?_⟩
  simp [Ac.Af.bH, Ac.Af.iX]

end Br
end PEqualNP.Outside.L_gct_215
'''
anchor = '\nnamespace PEqualNP.Outside.L_gct_215\nnamespace Ac.Af\nopen Aa Finset Av\n'
i_pN = src.index('lemma P7pN'); i_a = src.rfind(anchor, 0, i_pN)
src = src[:i_a + 1] + BR + src[i_a + 1:]
cs = open('../cs7/mk_port.py').read()
SUBold = cs[cs.index("SUB = r'''") + len("SUB = r'''"):cs.index("'''\ni0 = txt.index('def P7e3")]
keep = SUBold[:SUBold.index(' obtain⟨d1,p1,q1,T1,hT1,t10,t1b⟩:=lift he')]
keep = keep.replace("lemma aA_smul (s:ℂ) (v:bI) (r:Fin 3) (j:Fin 5):aA (s•v) r j=s*aA v r j:=by\n simp only[aA,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum];ring\n",
 "lemma aA_smul (s:ℂ) (v:bI) (r:Fin 3) (j:Fin 5):aA (s•v) r j=s*aA v r j:=by\n simp only[aA,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum];ring\n"
 "lemma aA_add (u v:bI) (r:Fin 3) (j:Fin 5):aA (u+v) r j=aA u r j+aA v r j:=by\n simp only[aA,Pi.add_apply,Finset.sum_add_distrib];ring\n"
 "lemma aA_one (r:Fin 3) (j:Fin 5):aA (1:bI) r j= -3/2:=by\n simp[aA,Fin.sum_univ_five];norm_num\n")
TAIL = ''' have one_mem:(1:bI)∈W L i:=Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
 have fin (e' vs:bI) (he':e'∈W L i) (hvs:vs∈W L i) (E0 E1 E2 S0 S1 S2:ℂ)
   (AE':∀ r j,aA e' r j=Br.aEm (c 0) (c 1) (c 2) E0 E1 E2 r j)
   (AS:∀ r j,aA vs r j=Br.aSm (c 0) (c 1) (c 2) S0 S1 S2 r j)
   (hk:(E0=1∧S0=0)∨(E1=1∧S1=0)∨(E2=1∧S2=0)):False:=by
  have EE (r:Fin 3) (j:Fin 5):e' (r,j)=Br.cQm (Br.aEm (c 0) (c 1) (c 2) E0 E1 E2) r j:=by
   rw[cQ e' r j,Fin.sum_univ_five,AE' r j,AE' r 0,AE' r 1,AE' r 2,AE' r 3,AE' r 4];rfl
  have ES (r:Fin 3) (j:Fin 5):vs (r,j)=Br.cQm (Br.aSm (c 0) (c 1) (c 2) S0 S1 S2) r j:=by
   rw[cQ vs r j,Fin.sum_univ_five,AS r j,AS r 0,AS r 1,AS r 2,AS r 3,AS r 4];rfl
  obtain⟨d1,p1,q1,T1,hT1,t10,t1b⟩:=lift he'
  obtain⟨d2,p2,q2,T2,hT2,t20,t2b⟩:=lift hvs
  have hMS (α β:ℂ):Br.MSF (c 0) (c 1) (c 2) E0 E1 E2 S0 S1 S2 d1 d2 p1 q1 p2 q2 α β=α•T1+β•T2:=by
   funext ⟨r,j⟩
   induction r using Fin.cases with
   |zero=>simp only[Br.MSF,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Br.M0F_zero,Br.M1F_zero,t10,t20]
   |succ r=>simp only[Br.MSF,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Br.M0F_succ,Br.M1F_succ,t1b,t2b,EE,ES]
  have H (α β:ℂ):Br.LN (Br.MSF (c 0) (c 1) (c 2) E0 E1 E2 S0 S1 S2 d1 d2 p1 q1 p2 q2 α β):=by
   rw[hMS]
   have hV:α•T1+β•T2∈L':=L'.add_mem (L'.smul_mem α hT1) (L'.smul_mem β hT2)
   obtain⟨g1,g2,g3,g4⟩:=Ac.Ad.cT hD' hV
   refine⟨g1,g2,g3,g4,fun m=>?_⟩
   have hu:Br.rowZ (Br.uB m)∈L':=by fin_cases m<;>exact hR _ (by simp[Br.uB]) (by simp[Br.uB])
   obtain⟨-,-,-,a,b,c'⟩:=Br.polar hD' hu hV
   exact⟨a,b,c'⟩
  exact Br.subCoreAll hω (R 0 (by decide)) (R 1 (by decide)) (R 2 (by decide)) _ _ _ _ _ _ _ _ _ _ _ _ hk H
 by_contra hne
 have hX:X0≠0∨X1≠0∨X2≠0:=by
  by_contra! hz;obtain⟨a,b,c'⟩:=hz;apply hne;subst a b c';apply aE0;intro r j;rw[AE r j];fin_cases j<;>simp[Br.aEm,aA]
'''
DIS = {0: 'Or.inl', 1: 'Or.inr (Or.inl', 2: 'Or.inr (Or.inr'}
CL = {0: '', 1: ')', 2: ')'}
TAIL += ' rcases hX with h|h|h\n'
for K in range(3):
    xi = f'(X{K})⁻¹'
    TAIL += (f' ·have ι:X{K}*{xi}=1:=mul_inv_cancel₀ h\n'
             f'  refine fin ({xi}•e) ((-3:ℂ)•k1+(-2/3:ℂ)•(1:bI)+(3*Y{K}-1)•({xi}•e)) ((W L i).smul_mem _ he)\n'
             f'   ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem _ hk1) ((W L i).smul_mem _ one_mem)) ((W L i).smul_mem _ ((W L i).smul_mem _ he)))\n'
             f'   (X0*{xi}) (X1*{xi}) (X2*{xi}) (1-3*Y0+(3*Y{K}-1)*(X0*{xi})) (1-3*Y1+(3*Y{K}-1)*(X1*{xi})) (1-3*Y2+(3*Y{K}-1)*(X2*{xi})) ?_ ?_ ?_\n'
             f'  ·intro r j;simp only[aA_smul,AE];fin_cases j<;>simp[Br.aEm]<;>ring\n'
             f'  ·intro r j;simp only[aA_add,aA_smul,aA_one,AK,AE];fin_cases j<;>simp[Br.aSm,Br.aKm,Br.aEm,Br.fC]<;>ring\n'
             f'  ·exact {DIS[K]} ⟨ι,by rw[ι];ring⟩{CL[K]}\n')
SUB = keep + TAIL
i0 = src.index('def P7e3 (a b c:ℂ)'); src = src[:i0] + SUB + src[i0:]
# P7aCs' signature, dim-E argument, call site (as in cs7/mk_port.py)
exec(cs[cs.index('old_sig = '):cs.index("txt += '\\n#print axioms")].replace('txt', 'src'))
src = src.replace('#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7aAk\n', '')
src = src.replace('#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7gV\n', '')
src += '\n'.join(f'#print axioms PEqualNP.Outside.L_gct_215.{n}' for n in ('Ac.Af.P7aCs', 'Ac.Af.P7sub', 'Br.subCoreAll', 'Ac.Af.P7aAk', 'Ac.Af.P7gV', 'Ac.Af.P7pN', 'Ac.Af.P7sV')) + '\n'
out = f'Port7m_{mode}.lean'
open(out, 'w').write(src)
print(out, len(src.splitlines()), 'lines; sorry tokens', len(re.findall(r'\bsorry\b', src)))
