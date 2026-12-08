import P7mS3
import L482Bridge
import L482Wire
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av
lemma P7aEl {L:Submodule ℂ aC} (hL:aD L) {i:Fin 4}
  (o:Module.finrank ℂ (W L i)=5)
  {ω:ℂ} (hω:ω^2+ω+1=0) {c:Fin 5→ℂ}
  (d:∀j∈({0,1,2,3}:Finset (Fin 5)),c j=ω∨c j= -1-ω)
  (g:∀v∈W L i,∀j∈({0,1,2,3}:Finset (Fin 5)),∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3))
  (s:∀v∈W L i,∀j∈({0,1,2,3}:Finset (Fin 5)),∀k∈({0,1,2,3}:Finset (Fin 5)),
    G v j=G v k):False:=by
 classical
 let a (j:Fin 5):Bool:=decide (c j=ω)
 obtain⟨τ,hτ4,p,q⟩:=P7aCt (a 0) (a 1) (a 2) (a 3);have b (j:Fin 5):j∈({0,1,2,3}:Finset (Fin 5))↔τ j∈({0,1,2,3}:Finset (Fin 5)):=by
  have n (k:Fin 5):k∈({0,1,2,3}:Finset (Fin 5))↔k≠4:=by fin_cases k<;>decide
  rw[n,n];exact⟨fun h e=>h (τ.injective (e.trans hτ4.symm)),fun h e=>h (e▸hτ4)⟩
 have f (j k:Fin 5) (hj:j∈({0,1,2,3}:Finset (Fin 5))) (hk:k∈({0,1,2,3}:Finset (Fin 5)))
   (h:(![a 0,a 1,a 2,a 3,false]:Fin 5→Bool) (τ j)=
     (![a 0,a 1,a 2,a 3,false]:Fin 5→Bool) (τ k)):c (τ j)=c (τ k):=by
  have l (m:Fin 5) (hm:m∈({0,1,2,3}:Finset (Fin 5))):(![a 0,a 1,a 2,a 3,false]:Fin 5→Bool) m=a m:=by fin_cases m<;>simp at hm ⊢
  rw[l _ ((b j).mp hj),l _ ((b k).mp hk)] at h;by_cases e:c (τ j)=ω
  ·rw[e,show c (τ k)=ω by simpa[a,e] using h.symm]
  ·rw[(d _ ((b j).mp hj)).resolve_left e,(d _ ((b k).mp hk)).resolve_left (by simpa[a,e] using h.symm)]
 exact P7aAk hL o hω d g s τ hτ4 (f 1 0 (by decide) (by decide) p)
  (q.imp (f 2 0 (by decide) (by decide)) (f 2 3 (by decide) (by decide)))
/-- line-482 gap core (RED): branch B = {0,1,2} of P7pN, both ranks 3. All hypotheses in scope at the call site. -/
lemma P7gap {L:Submodule ℂ aC} (hL:aD L) (h7:aX L=7) {i:Fin 4} (Z:u L i=3)
  (J:Pi.single 3 (1:ℂ)-Pi.single 4 1∈U L i)
  (t:∀z∈eQ (U L i),∀j∈({0,1,2}:Finset (Fin 5)),∀k∈({0,1,2}:Finset (Fin 5)),z j=z k)
  (e:Module.finrank ℂ (W L i)=5)
  (rA:Module.finrank ℂ ((W L i).map (aK {0,1,2}))=3)
  (rB:Module.finrank ℂ ((W L i).map (aK {3,4}))=3):False:=by
 exact Br.P7gap_of_zero Br.gap0 hL h7 Z J t e rA rB
/-- vZ counting hypothesis at old line 482: r{0,1,2} + r{3,4} ≤ dim W; the only non-bookkeeping case is P7gap. -/
lemma P7l482 {L:Submodule ℂ aC} (hL:aD L) (h7:aX L=7) {i:Fin 4} (Z:u L i=3)
  (J:Pi.single 3 (1:ℂ)-Pi.single 4 1∈U L i)
  (t:∀z∈eQ (U L i),∀j∈({0,1,2}:Finset (Fin 5)),∀k∈({0,1,2}:Finset (Fin 5)),z j=z k)
  (e:Module.finrank ℂ (W L i)=5)
  (w:Module.finrank ℂ ((W L i).map (aK {3,4}))≤3)
  (G:Module.finrank ℂ ((W L i).map (aK {0,1,2}))<4):
  Module.finrank ℂ ((W L i).map (aK {0,1,2}))+Module.finrank ℂ ((W L i).map (aK {3,4}))≤Module.finrank ℂ (W L i):=by
 rw[e];by_contra c;exact P7gap hL h7 Z J t e (by omega) (by omega)
abbrev MidCase7u3 := ∀ L : Submodule ℂ aC, aD L → aX L = 7 → ∀ i, u L i = 3 → False

lemma P7sV:MidCase7u3:=by
 intro L hL E i C
 classical
 obtain⟨L',B,a,N,M,F,t⟩:=P7pN hL E C;have e:Module.finrank ℂ (W L' i)=5:=by have:=jP a i;omega
 have u (v:bI) (g:v∈W L' i):=t _ ((oM a).2 v g).2;have s (v:bI) (g:v∈W L' i):=t _ ((oM a).2 v g).1;rcases F with⟨rfl,J⟩|rfl
 ·have w:Module.finrank ℂ ((W L' i).map (aK {3,4}))≤3:=by
   have h:=dO a J {3,4} fun k=>by fin_cases k<;>simp
   norm_num at h;omega
  have n:4≤Module.finrank ℂ ((W L' i).map (aK {0,1,2})):=by
   by_contra! G
   let A:Finset (Fin 5):={0,1,2}
   have q:Aᶜ={3,4}:=by decide
   let X:bI:=fun p=>if p.2=3∨p.2=4 then 1 else 0
   have x (r:Fin 3) (k:Fin 5):aA X r k=(if k=3∨k=4 then 1 else 0)-1:=by simp only[aA,X,Fin.sum_univ_five];fin_cases k<;>norm_num
   have l:aK A X=aK A ((2/3:ℂ)•(1:bI)):=by
    funext ⟨k,r⟩;have f:=(A.equivFin.symm k).2;change aA X r (A.equivFin.symm k).1=aA ((2/3:ℂ)•(1:bI)) r (A.equivFin.symm k).1
    generalize (A.equivFin.symm k).1=j at f ⊢;rw[x]
    fin_cases j<;>simp[A] at f<;>norm_num[aA]
   have m:aK Aᶜ X=0:=by
    funext ⟨k,r⟩;have f:=(Aᶜ.equivFin.symm k).2;change aA X r (Aᶜ.equivFin.symm k).1=0
    generalize (Aᶜ.equivFin.symm k).1=j at f ⊢;rw[x]
    fin_cases j<;>simp[A] at f<;>norm_num
   change Module.finrank ℂ ((W L' i).map (aK A))<4 at G;exact iY a (by decide:(3:Fin 5)≠4)<|
    vZ (W L' i) A (by rw[q];exact P7l482 a N M J t e w G)
     (l.symm▸⟨_,(W L' i).smul_mem _ (fN _ _),rfl⟩)
     (m.symm▸Submodule.zero_mem _)
  obtain⟨ω,c,hω,d,b⟩:=P7qR (fN L' i) (by decide) n u;have hU:∀w:aH,w 0+w 1+w 2=0→w 3+w 4=0→w∈U L' i:=by
   have nn:eQ (eQ (U L' i))=U L' i:=
    (Submodule.eq_of_le_of_finrank_eq
      (fun w n=>eK.mpr fun z o=>by simpa[mul_comm] using eK.mp o w n)
      (by have:=mM (U L' i);have:=mM (eQ (U L' i));omega)).symm
   intro w h1 h2;rw[←nn];apply eK.mpr;intro z hz
   have z01:=t z hz 0 (by decide) 1 (by decide);have z02:=t z hz 0 (by decide) 2 (by decide)
   have z34:z 3=z 4:=by
    have:=eK.mp hz _ J;simp[Fin.sum_univ_five,Pi.single_apply] at this;linear_combination this
   rw[Fin.sum_univ_five,←z01,←z02,←z34];linear_combination z 0*h1+z 3*h2
  exact P7aCs a e w hω d b (fun v g=>s v g 0 (by decide) 1 (by decide)) hU
 ·have n:4≤Module.finrank ℂ ((W L' i).map (aK {0,1,2,3})):=by
   have o:W L' i⊓LinearMap.ker (aK {0,1,2,3})≤W L' i⊓LinearMap.ker (jQ 4):=by
    rintro z ⟨K,y⟩;refine⟨K,funext fun⟨k,r⟩=> ?_⟩;have H:(4:Fin 5).succAbove k∈({0,1,2,3}:Finset (Fin 5)):=by fin_cases k<;>decide
    simpa[jQ,aA] using mN (show aK _ z=aK _ 0 by rw[map_zero];exact y) H r
   have O:=(Submodule.finrank_mono o).trans (fJ a i 4);have P:=cX (W L' i) (aK {0,1,2,3});omega
  obtain⟨ω,c,hω,d,b⟩:=P7qR (fN L' i) (by decide) n u;exact P7aEl a e hω d b s

end Ac.Af
end PEqualNP.Outside.L_gct_215

#print axioms Ac.Af.P7sV
#print axioms Ac.Af.P7l482
#print axioms Ac.Af.P7gap
#print axioms Ac.Af.P7pN

#print axioms PEqualNP.Outside.L_gct_215.Br.P7geo
#print axioms PEqualNP.Outside.L_gct_215.Br.her_11111
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7pN

#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7aCs
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7sub
#print axioms PEqualNP.Outside.L_gct_215.Br.subCoreAll
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7aAk
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7gV
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7pN
#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7sV

