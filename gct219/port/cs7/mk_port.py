"""Build Port7c.lean from wire/Port7w.lean: SubLevel block + P7sub + P7aCs' + call-site hU. CORES = text of the 4 core lemmas (stub or certificate)."""
import sys
src = open('../wire/Port7w.lean').read().split('\n')
cores = open(sys.argv[1]).read() if len(sys.argv) > 1 else ''
assert src[873] == 'end PEqualNP.Outside.L_gct_215' and src[872] == 'end Br', src[872:874]
BR = r'''
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

/-! SubLevel (P7aCs gap): rowZ U_eta + a lift of e in E \ 0 + a lift of k in K with aV k 0 ≠ 0 is never level-null. -/
def fC (c : ℂ) (r : Fin 3) : ℂ := (![1, c, -1 - c] : Fin 3 → ℂ) r
def aEm (c0 c1 c2 x0 x1 x2 : ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  (![fC c0 r * x0, fC c1 r * x1, fC c2 r * x2, 0, 0] : Fin 5 → ℂ) j
noncomputable def aKm (c0 c1 c2 y0 y1 y2 : ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  (![1/3 + fC c0 r * (y0 - 1/3), 1/3 + fC c1 r * (y1 - 1/3), 1/3 + fC c2 r * (y2 - 1/3), 0, 0] : Fin 5 → ℂ) j
noncomputable def cQm (a : Fin 3 → Fin 5 → ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  a r j - (a r 0 + a r 1 + a r 2 + a r 3 + a r 4) / 3
noncomputable def liftM (top : Fin 5 → ℂ) (bot : Fin 3 → Fin 5 → ℂ) (d : ℂ) : aC := fun p =>
  (![top, fun j => bot 0 j - d, fun j => bot 1 j - d, fun j => bot 2 j - d] : Fin 4 → Fin 5 → ℂ) p.1 p.2
noncomputable def MS (c0 c1 c2 x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 α β : ℂ) : aC :=
  α • liftM ![p1, 0, 0, q1, 0] (cQm (aEm c0 c1 c2 x0 x1 x2)) d1 + β • liftM ![p2, 0, 0, q2, 0] (cQm (aKm c0 c1 c2 y0 y1 y2)) d2
def uB : Fin 3 → Fin 5 → ℂ := ![![1, -1, 0, 0, 0], ![1, 0, -1, 0, 0], ![0, 0, 0, 1, -1]]
/-- what polar + cT give on span(T1, T2) + rowZ U_eta -/
def LN (t : aC) : Prop := cW t = 0 ∧ pQ t = 0 ∧ pR t = 0 ∧ yW t = 0 ∧ ∀ m, Q1 (uB m) t = 0 ∧ R1 (uB m) t = 0 ∧ Y1 (uB m) t = 0

''' + cores + r'''

theorem subCoreAll {c0 c1 c2 ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0)
    (R0 : c0 = ω ∨ c0 = -1 - ω) (R1' : c1 = ω ∨ c1 = -1 - ω) (R2 : c2 = ω ∨ c2 = -1 - ω)
    (x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 : ℂ)
    (H : ∀ α β, LN (MS c0 c1 c2 x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 α β)) : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  have h' : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by linear_combination hω
  rcases R0 with h0 | h0 <;> rcases R1' with h1 | h1 <;> rcases R2 with h2 | h2 <;> subst c0 c1 c2
  · exact subCore_www ω ω ω hω rfl rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_wwW ω ω (-1 - ω) hω rfl rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_wWw ω (-1 - ω) ω hω rfl rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_Www ω (-1 - ω) (-1 - ω) h' (by ring) rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_Www (-1 - ω) ω ω hω rfl rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_wWw (-1 - ω) ω (-1 - ω) h' (by ring) rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_wwW (-1 - ω) (-1 - ω) ω h' rfl (by ring) x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H
  · exact subCore_www (-1 - ω) (-1 - ω) (-1 - ω) h' rfl rfl x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 H

lemma decompI {L : Submodule ℂ aC} {i : Fin 4} {x : Ac.Af.bI} (hx : x ∈ Ac.Af.W L i) :
    ∃ c : ℂ, ∃ t ∈ L, ∀ r : Fin 3, ∀ j, t (Equiv.swap 0 i r.succ, j) = x (r, j) - c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨c, t, ht, fun r j => ?_⟩
  simp [Ac.Af.bH, Ac.Af.iX]

end Br
end PEqualNP.Outside.L_gct_215'''
out = src[:874] + BR.split('\n') + src[874:]
txt = '\n'.join(out)
SUB = r'''lemma aA_smul (s:ℂ) (v:bI) (r:Fin 3) (j:Fin 5):aA (s•v) r j=s*aA v r j:=by
 simp only[aA,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum];ring
/-- SubLevel: with U_eta in U L i, a nonzero e ∈ E and some k ∈ K with aV k 0 ≠ 0 cannot coexist. -/
lemma P7sub {L:Submodule ℂ aC} (hL:aD L) {i:Fin 4}
  (hU:∀w:aH,w 0+w 1+w 2=0→w 3+w 4=0→w∈U L i)
  {ω:ℂ} (hω:ω^2+ω+1=0) {c:Fin 5→ℂ}
  (R:∀j∈({0,1,2}:Finset (Fin 5)),c j=ω∨c j= -1-ω)
  (l:∀v∈W L i,∀j∈({0,1,2}:Finset (Fin 5)),∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3))
  {e k:bI} (he:e∈W L i) (he':e∈LinearMap.ker (aK {3,4})) (he0:aV e 0=0)
  (hk:k∈W L i) (hk':k∈LinearMap.ker (aK {3,4})) (hk0:aV k 0≠0):e=0:=by
 classical
 -- scale k so that aV k 0 = 1
 set κ:=aV k 0
 let k1:bI:=κ⁻¹•k
 have hk1:k1∈W L i:=(W L i).smul_mem _ hk
 have hk1':k1∈LinearMap.ker (aK {3,4}):=(LinearMap.ker _).smul_mem _ hk'
 have hk10:aV k1 0=1:=by
  simp only[k1,aV,aA_smul];rw[←mul_add,←mul_add];exact inv_mul_cancel₀ hk0
 -- aA in coordinates (opaque x, y)
 obtain⟨X0,hX0⟩:∃ x,aA e 0 0=x:=⟨_,rfl⟩;obtain⟨X1,hX1⟩:∃ x,aA e 0 1=x:=⟨_,rfl⟩;obtain⟨X2,hX2⟩:∃ x,aA e 0 2=x:=⟨_,rfl⟩
 obtain⟨Y0,hY0⟩:∃ x,aA k1 0 0=x:=⟨_,rfl⟩;obtain⟨Y1,hY1⟩:∃ x,aA k1 0 1=x:=⟨_,rfl⟩;obtain⟨Y2,hY2⟩:∃ x,aA k1 0 2=x:=⟨_,rfl⟩
 have z34 {v:bI} (hv:v∈LinearMap.ker (aK {3,4})) (r:Fin 3):aA v r 3=0∧aA v r 4=0:=
  ⟨Br.kerIff.mp hv 3 (by decide) r,Br.kerIff.mp hv 4 (by decide) r⟩
 have AE (r:Fin 3) (j:Fin 5):aA e r j=Br.aEm (c 0) (c 1) (c 2) X0 X1 X2 r j:=by
  fin_cases j
  ·simpa[Br.aEm,Br.fC,he0,mul_comm,hX0,hX1,hX2] using l e he 0 (by decide) r
  ·simpa[Br.aEm,Br.fC,he0,mul_comm,hX0,hX1,hX2] using l e he 1 (by decide) r
  ·simpa[Br.aEm,Br.fC,he0,mul_comm,hX0,hX1,hX2] using l e he 2 (by decide) r
  ·simpa[Br.aEm] using (z34 he' r).1
  ·simpa[Br.aEm] using (z34 he' r).2
 have AK (r:Fin 3) (j:Fin 5):aA k1 r j=Br.aKm (c 0) (c 1) (c 2) Y0 Y1 Y2 r j:=by
  fin_cases j
  ·simpa[Br.aKm,Br.fC,hk10,mul_comm,hY0,hY1,hY2] using l k1 hk1 0 (by decide) r
  ·simpa[Br.aKm,Br.fC,hk10,mul_comm,hY0,hY1,hY2] using l k1 hk1 1 (by decide) r
  ·simpa[Br.aKm,Br.fC,hk10,mul_comm,hY0,hY1,hY2] using l k1 hk1 2 (by decide) r
  ·simpa[Br.aKm] using (z34 hk1' r).1
  ·simpa[Br.aKm] using (z34 hk1' r).2
 have EE (r:Fin 3) (j:Fin 5):e (r,j)=Br.cQm (Br.aEm (c 0) (c 1) (c 2) X0 X1 X2) r j:=by
  rw[cQ e r j,Fin.sum_univ_five,AE r j,AE r 0,AE r 1,AE r 2,AE r 3,AE r 4];rfl
 have EK (r:Fin 3) (j:Fin 5):k1 (r,j)=Br.cQm (Br.aKm (c 0) (c 1) (c 2) Y0 Y1 Y2) r j:=by
  rw[cQ k1 r j,Fin.sum_univ_five,AK r j,AK r 0,AK r 1,AK r 2,AK r 3,AK r 4];rfl
 -- row-0 picture: L' = L moved by the row swap 0 <-> i
 obtain⟨hD',hrow,-⟩:=Br.transport hL i 1
 set L':=L.map (Ac.Ad.re (Equiv.swap 0 i) 1)
 have hR (w:aH) (h1:w 0+w 1+w 2=0) (h2:w 3+w 4=0):Br.rowZ w∈L':=by
  simpa using hrow w (uE.mp (hU w h1 h2))
 -- gauged lift: in L', row 0 = (p,0,0,q,0), bottom = v - d
 have lift {v:bI} (hv:v∈W L i):∃ d p q:ℂ,∃ T∈L',(∀ j,T (0,j)= (![p,0,0,q,0]:Fin 5→ℂ) j)∧∀ r:Fin 3,∀ j,T (r.succ,j)=v (r,j)-d:=by
  obtain⟨d,t,ht,htv⟩:=Br.decompI hv
  set t':aC:=Ac.Ad.re (Equiv.swap 0 i) 1 t
  have ht':t'∈L':=⟨t,ht,rfl⟩
  have tv (r:Fin 4) (j:Fin 5):t' (r,j)=t (Equiv.swap 0 i r,j):=by simp[t',Ac.Ad.re]
  let g:aH:= ![t' (0,0)-(t' (0,0)+t' (0,1)+t' (0,2)),t' (0,1),t' (0,2),t' (0,3)-(t' (0,3)+t' (0,4)),t' (0,4)]
  refine⟨d,t' (0,0)+t' (0,1)+t' (0,2),t' (0,3)+t' (0,4),t'-Br.rowZ g,L'.sub_mem ht' (hR g (by simp[g]<;>ring) (by simp[g]<;>ring)),?_,?_⟩
  ·intro j;fin_cases j<;>simp[g,Br.rowZ]<;>ring
  ·intro r j;simp[Br.rowZ,tv,htv]
 obtain⟨d1,p1,q1,T1,hT1,t10,t1b⟩:=lift he
 obtain⟨d2,p2,q2,T2,hT2,t20,t2b⟩:=lift hk1
 have hMS (α β:ℂ):Br.MS (c 0) (c 1) (c 2) X0 X1 X2 Y0 Y1 Y2 d1 d2 p1 q1 p2 q2 α β=α•T1+β•T2:=by
  funext ⟨r,j⟩
  induction r using Fin.cases with
  |zero=>simp only[Br.MS,Br.liftM,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t10 j,t20 j,Matrix.cons_val_zero]
  |succ r=>
   simp only[Br.MS,Br.liftM,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t1b r j,t2b r j,EE,EK,Matrix.cons_val_succ]
   fin_cases r<;>rfl
 have H (α β:ℂ):Br.LN (Br.MS (c 0) (c 1) (c 2) X0 X1 X2 Y0 Y1 Y2 d1 d2 p1 q1 p2 q2 α β):=by
  rw[hMS]
  have hV:α•T1+β•T2∈L':=L'.add_mem (L'.smul_mem α hT1) (L'.smul_mem β hT2)
  obtain⟨g1,g2,g3,g4⟩:=Ac.Ad.cT hD' hV
  refine⟨g1,g2,g3,g4,fun m=>?_⟩
  have hu:Br.rowZ (Br.uB m)∈L':=by fin_cases m<;>exact hR _ (by simp[Br.uB]) (by simp[Br.uB])
  obtain⟨-,-,-,a,b,c'⟩:=Br.polar hD' hu hV
  exact⟨a,b,c'⟩
 obtain⟨x0,x1,x2⟩:=Br.subCoreAll hω (R 0 (by decide)) (R 1 (by decide)) (R 2 (by decide)) _ _ _ _ _ _ _ _ _ _ _ _ H
 subst x0 x1 x2
 apply aE0;intro r j;rw[AE r j];fin_cases j<;>simp[Br.aEm,aA]
'''
i0 = txt.index('def P7e3 (a b c:ℂ)')
txt = txt[:i0] + SUB + txt[i0:]
old_sig = "  (hG:∀v∈W L i,G v 0=G v 1):False:=by\n let K:Submodule ℂ bI:=W L i⊓LinearMap.ker (aK {3,4})"
assert txt.count(old_sig) == 1
txt = txt.replace(old_sig, "  (hG:∀v∈W L i,G v 0=G v 1)\n  (hU:∀w:aH,w 0+w 1+w 2=0→w 3+w 4=0→w∈U L i):False:=by\n let K:Submodule ℂ bI:=W L i⊓LinearMap.ker (aK {3,4})")
old_de = "have de:Module.finrank ℂ (LinearMap.ker t)=Module.finrank ℂ E:=((LinearMap.ker (P7gL 0 1 1 1)).submoduleOfEquivInf K).finrank_eq;sorry"
assert txt.count(old_de) == 1
new_de = old_de[:-len('sorry')] + r'''
  have dK:2≤Module.finrank ℂ K:=by omega
  by_contra hE;push_neg at hE
  have rt:1≤Module.finrank ℂ (LinearMap.range t):=by omega
  have hE1:0<Module.finrank ℂ E:=by omega
  obtain⟨⟨kk,hkK⟩,hkt⟩:∃ z:K,t z≠0:=by
   by_contra! hz;have:LinearMap.range t=⊥:=by
    rw[LinearMap.range_eq_bot];ext z;exact hz z
   rw[this,finrank_bot] at rt;omega
  obtain⟨⟨ee,heE⟩,hee⟩:=(Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=E)).mp hE1
  have hk0:aV kk 0≠0:=by simpa[t,P7gL,aV] using hkt
  have he0:aV ee 0=0:=by simpa[P7gL,aV] using heE.2
  exact hee (Subtype.ext (P7sub hL hU hω R l heE.1.1 heE.1.2 he0 hkK.1 hkK.2 hk0))'''
txt = txt.replace(old_de, new_de)
old_call = "exact P7aCs a e w hω d b fun v g=>s v g 0 (by decide) 1 (by decide)"
assert txt.count(old_call) == 1
new_call = r'''have hU:∀w:aH,w 0+w 1+w 2=0→w 3+w 4=0→w∈U L' i:=by
   have nn:eQ (eQ (U L' i))=U L' i:=
    (Submodule.eq_of_le_of_finrank_eq
      (fun w n=>eK.mpr fun z o=>by simpa[mul_comm] using eK.mp o w n)
      (by have:=mM (U L' i);have:=mM (eQ (U L' i));omega)).symm
   intro w h1 h2;rw[←nn];apply eK.mpr;intro z hz
   have z01:=t z hz 0 (by decide) 1 (by decide);have z02:=t z hz 0 (by decide) 2 (by decide)
   have z34:z 3=z 4:=by
    have:=eK.mp hz _ J;simp[Fin.sum_univ_five,Pi.single_apply] at this;linear_combination this
   rw[Fin.sum_univ_five,←z01,←z02,←z34];linear_combination z 0*h1+z 3*h2
  exact P7aCs a e w hω d b (fun v g=>s v g 0 (by decide) 1 (by decide)) hU'''
txt = txt.replace(old_call, new_call)
txt += '\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7aCs\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7pN\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7sub\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7sV\n'
open('Port7c.lean', 'w').write(txt)
print('written', len(txt.split('\n')), 'lines')
