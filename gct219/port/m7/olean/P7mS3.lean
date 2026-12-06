import P7mS2
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av
set_option maxHeartbeats 8000000 in
lemma P7aAk {L:Submodule ℂ aC} (hL:aD L) {i:Fin 4}
  (b0:Module.finrank ℂ (W L i)=5)
  {ω:ℂ} (hω:ω^2+ω+1=0) {c:Fin 5→ℂ}
  (A:∀j∈({0,1,2,3}:Finset (Fin 5)),c j=ω∨c j= -1-ω)
  (F:∀v∈W L i,∀j∈({0,1,2,3}:Finset (Fin 5)),∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3))
  (T:∀v∈W L i,∀j∈({0,1,2,3}:Finset (Fin 5)),∀k∈({0,1,2,3}:Finset (Fin 5)),
    G v j=G v k)
  (τ:Equiv.Perm (Fin 5)) (hτ4:τ 4=4) (Z:c (τ 1)=c (τ 0))
  (a7:c (τ 2)=c (τ 0)∨c (τ 2)=c (τ 3)):False:=by
 classical
 have d (j:Fin 5):j∈({0,1,2,3}:Finset (Fin 5))↔τ j∈({0,1,2,3}:Finset (Fin 5)):=by
  have a2 (k:Fin 5):k∈({0,1,2,3}:Finset (Fin 5))↔k≠4:=by fin_cases k<;>decide
  rw[a2,a2];exact⟨fun h e=>h (τ.injective (e.trans hτ4.symm)),fun h e=>h (e▸hτ4)⟩
 let w:=c (τ 0)
 have hτ0m:τ 0∈({0,1,2,3}:Finset (Fin 5)):=(d 0).mp (by decide);have Q:w^2+w+1=0:=by rcases A _ hτ0m with h | h<;>dsimp[w]<;>rw[h]<;>linear_combination hω
 have a5 (j:Fin 5) (o:j∈({0,1,2,3}:Finset (Fin 5))):c (τ j)=w∨c (τ j)= -1-w:=by
  rcases A _ hτ0m with h|h<;>rcases A _ ((d j).mp o) with k|k
  ·exact Or.inl (k.trans h.symm)
  ·exact Or.inr (by dsimp[w];rw[k,h])
  ·exact Or.inr (by dsimp[w];rw[k,h];ring)
  ·exact Or.inl (k.trans h.symm)
 let V:bI→ₗ[ℂ] ℂ:=P7gL 0 (1/3) (1/3) (1/3)
 have u (v:bI):V v=aV v 0/3:=by simp[V,P7gL,aV];ring
 let q (j:Fin 5):bI→ₗ[ℂ] ℂ:=P7gL j 1 0 0-V
 let f:bI→ₗ[ℂ] ℂ×(Fin 4→ℂ):=V.prod (LinearMap.pi fun k:Fin 4=>q (τ k.castSucc))
 have x:W L i⊓LinearMap.ker f≤W L i⊓LinearMap.ker (jQ 4):=by
  rintro z ⟨g,hz⟩;refine⟨g,funext fun⟨k,r⟩=> ?_⟩;have o:k.castSucc∈({0,1,2,3}:Finset (Fin 5)):=by fin_cases k<;>decide
  have U:aV z 0/3=0:=(u z).symm.trans (congrArg Prod.fst hz);have a9:aA z 0 k.castSucc=0:=by
   have N:(τ.symm k.castSucc).1<4:=by
    have:=(d _).mpr (by rw[τ.apply_symm_apply];exact o)
    generalize τ.symm k.castSucc=m at this;fin_cases m<;>simp at this ⊢
   have e:aA z 0 (τ (⟨(τ.symm k.castSucc).1,N⟩:Fin 4).castSucc)-aV z 0/3=0:=by simpa[f,q,P7gL,u] using congrFun (congrArg Prod.snd hz) ⟨_,N⟩
   simp only[Fin.castSucc_mk,Fin.eta,τ.apply_symm_apply] at e;linear_combination e+U
  have B:(4:Fin 5).succAbove k=k.castSucc:=by fin_cases k<;>decide
  simpa[jQ,B,U,a9] using F z g _ o r
 have b1:Module.finrank ℂ (W L i⊓LinearMap.ker f:Submodule ℂ bI)≤1:=(Submodule.finrank_mono x).trans (fJ hL i 4);have rn:Module.finrank ℂ ((W L i).map f)+Module.finrank ℂ (W L i⊓LinearMap.ker f:Submodule ℂ bI)=
   Module.finrank ℂ (W L i):=by
  rw[←LinearMap.range_domRestrict,←((LinearMap.ker f).submoduleOfEquivInf (W L i)).finrank_eq];exact(f.domRestrict (W L i)).finrank_range_add_finrank_ker
 have dr:Module.finrank ℂ ((W L i).map f)≤5:=by simpa[Module.finrank_prod,Module.finrank_fin_fun] using((W L i).map f).finrank_le
 let s:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) (1/3) (1/3)
 let a:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) ((-1-w)/3) (w/3)
 let b:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) (w/3) ((-1-w)/3)
 have S (z:bI) (n:Fin 3):aA z n 4=P7kJ w (s z) (a z) (b z) n:=by
  fin_cases n<;>simp[s,a,b,P7gL,P7kJ]
  ·ring
  ·linear_combination(2*(aA z 1 4-aA z 2 4)/3)*Q
  ·linear_combination(2*(aA z 2 4-aA z 1 4)/3)*Q
 have J (z:bI) (g:z∈W L i) (U:(f z).1=0) (j:Fin 5) (n:Fin 3):
   aA z n (τ j)=P7kJ w (if j=4 then s z else 0)
    (if o:j=4 then a z else if c (τ j)=w then(f z).2 ⟨j.1,by omega⟩ else 0)
    (if o:j=4 then b z else if c (τ j)=w then 0 else(f z).2 ⟨j.1,by omega⟩) n:=by
  by_cases o:j=4
  ·subst o;simpa[hτ4] using S z n
  ·have N:j∈({0,1,2,3}:Finset (Fin 5)):=by fin_cases j<;>simp at o ⊢
   have a1:aV z 0/3=0:=(u z).symm.trans U;have a0:(f z).2 ⟨j.1,by omega⟩=q (τ j) z:=by simp[f]
   rw[F z g (τ j) ((d j).mp N) n];rcases a5 j N with h|h
   ·rw[h];fin_cases n<;>simp[o,a0,P7kJ,q,P7gL,u,a1]<;>ring
   ·have a8: -1-w≠w:=fun e=>by
     have:(3:ℂ)=0:=by linear_combination(1+2*w)*e+4*Q
     norm_num at this
    rw[h];fin_cases n<;>simp[o,a8,a0,P7kJ,q,P7gL,u,a1]<;>ring
 have X:c (τ 0)=w:=rfl
 by_cases K0:(W L i⊓LinearMap.ker f:Submodule ℂ bI)= ⊥
 ·-- kernel 0 (closed)
  have a4:(W L i).map f= ⊤ :=Submodule.eq_top_of_finrank_eq
   (by rw[Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self];rw[K0,finrank_bot] at rn;omega)
  have R (y:ℂ×(Fin 4→ℂ)):∃z∈W L i,f z=y:=by simpa[Submodule.mem_map] using(show y∈(W L i).map f by rw[a4];trivial)
  obtain⟨z0,O0,h0⟩:=R (0,![1,0,0,0]);obtain⟨z1,O1,h1⟩:=R (0,![0,1,0,0]);obtain⟨z2,O2,h2⟩:=R (0,![0,0,1,0]);obtain⟨z3,O3,h3⟩:=R (0,![0,0,0,1])
  obtain⟨sx0,es0⟩:∃x,s z0=x:=⟨_,rfl⟩;obtain⟨sx1,es1⟩:∃x,s z1=x:=⟨_,rfl⟩;obtain⟨sx2,es2⟩:∃x,s z2=x:=⟨_,rfl⟩;obtain⟨sx3,es3⟩:∃x,s z3=x:=⟨_,rfl⟩
  obtain⟨ax0,ea0⟩:∃x,a z0=x:=⟨_,rfl⟩;obtain⟨ax1,ea1⟩:∃x,a z1=x:=⟨_,rfl⟩;obtain⟨ax2,ea2⟩:∃x,a z2=x:=⟨_,rfl⟩;obtain⟨ax3,ea3⟩:∃x,a z3=x:=⟨_,rfl⟩
  obtain⟨bx0,eb0⟩:∃x,b z0=x:=⟨_,rfl⟩;obtain⟨bx1,eb1⟩:∃x,b z1=x:=⟨_,rfl⟩;obtain⟨bx2,eb2⟩:∃x,b z2=x:=⟨_,rfl⟩;obtain⟨bx3,eb3⟩:∃x,b z3=x:=⟨_,rfl⟩
  by_cases E:c (τ 2)=w
  ·by_cases E3:c (τ 3)=w
   ·have HP (t0 t1 t2 t3:ℂ):(P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t3) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0)+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t3) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+t2+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t3) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0)+P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t3) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t2+t1+t3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-t3) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0)+P7dP w (0-0) (t0-t3) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t3) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t3+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0):=by
     have g:(t0•z0+t1•z1+t2•z2+t3•z3)∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem t3 O3)
     have hf:f (t0•z0+t1•z1+t2•z2+t3•z3)=(0,![t0,t1,t2,t3]):=by rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,h3];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp)
     have hs:s (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*sx0+t1*sx1+t2*sx2+t3*sx3):=by simp only[map_add,map_smul,smul_eq_mul,es0,es1,es2,es3]
     have ha:a (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*ax0+t1*ax1+t2*ax2+t3*ax3):=by simp only[map_add,map_smul,smul_eq_mul,ea0,ea1,ea2,ea3]
     have hb:b (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*bx0+t1*bx1+t2*bx2+t3*bx3):=by simp only[map_add,map_smul,smul_eq_mul,eb0,eb1,eb2,eb3]
     have e:∀j r,aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ j)=P7kJ w (![0,0,0,0,s (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![t0,t1,t2,t3,a (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![0,0,0,0,b (t0•z0+t1•z1+t2•z2+t3•z3)] j) r:=fun j r=>by rw[J _ g (congrArg Prod.fst hf)];fin_cases j<;>simp[X,Z,E,E3,hf]
     refine⟨?_,?_,?_⟩
     ·have c:=P7gV τ (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t1) (t2) (t3) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (0) (0) (b (t0•z0+t1•z1+t2•z2+t3•z3)) e (T _ g _ ((d 1).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
     ·have c:=P7gV ((Equiv.swap 1 2).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t2) (t1) (t3) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (0) (0) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 2).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
     ·have c:=P7gV ((Equiv.swap 1 3).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t3) (t2) (t1) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (0) (0) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 3).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
    exact P7akC1 Q HP
   ·have HP (t0 t1 t2 t3:ℂ):(P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3)+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+t2+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3)+P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t2) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t2+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0)+P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t2) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+t2+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t3+0+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0):=by
     have g:(t0•z0+t1•z1+t2•z2+t3•z3)∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem t3 O3)
     have hf:f (t0•z0+t1•z1+t2•z2+t3•z3)=(0,![t0,t1,t2,t3]):=by rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,h3];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp)
     have hs:s (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*sx0+t1*sx1+t2*sx2+t3*sx3):=by simp only[map_add,map_smul,smul_eq_mul,es0,es1,es2,es3]
     have ha:a (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*ax0+t1*ax1+t2*ax2+t3*ax3):=by simp only[map_add,map_smul,smul_eq_mul,ea0,ea1,ea2,ea3]
     have hb:b (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*bx0+t1*bx1+t2*bx2+t3*bx3):=by simp only[map_add,map_smul,smul_eq_mul,eb0,eb1,eb2,eb3]
     have e:∀j r,aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ j)=P7kJ w (![0,0,0,0,s (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![t0,t1,t2,0,a (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![0,0,0,t3,b (t0•z0+t1•z1+t2•z2+t3•z3)] j) r:=fun j r=>by rw[J _ g (congrArg Prod.fst hf)];fin_cases j<;>simp[X,Z,E,E3,hf]
     refine⟨?_,?_,?_⟩
     ·have c:=P7gV τ (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t1) (t2) (0) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (0) (t3) (b (t0•z0+t1•z1+t2•z2+t3•z3)) e (T _ g _ ((d 1).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
     ·have c:=P7gV ((Equiv.swap 1 2).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t2) (t1) (0) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (0) (t3) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 2).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
     ·have c:=P7gV ((Equiv.swap 1 3).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (0) (t2) (t1) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (t3) (0) (0) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 3).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
    exact P7akC2 Q HP
  ·have a6:c (τ 3)≠w:=fun e=>E ((a7.resolve_left E).trans e)
   have HP (t0 t1 t2 t3:ℂ):(P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3)+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-t1) (0-0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+t1+0+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+0+t2+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-0) (0-t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3)+P7dP w (0-0) (t0-0) (0-t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-0) (0-t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+t1+0+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t2+0+t3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0)∧(P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0)+P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+0) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+t2) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))+P7dP w (0-0) (t0-0) (0-t3) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+0) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+t1) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+0) (-(0+0+0+0+(t0*sx0+t1*sx1+t2*sx2+t3*sx3))/3+(t0*sx0+t1*sx1+t2*sx2+t3*sx3)) (-(t0+0+0+t1+(t0*ax0+t1*ax1+t2*ax2+t3*ax3))/3+(t0*ax0+t1*ax1+t2*ax2+t3*ax3)) (-(0+t3+t2+0+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))/3+(t0*bx0+t1*bx1+t2*bx2+t3*bx3))=0):=by
    have g:(t0•z0+t1•z1+t2•z2+t3•z3)∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem t3 O3)
    have hf:f (t0•z0+t1•z1+t2•z2+t3•z3)=(0,![t0,t1,t2,t3]):=by rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,h3];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp)
    have hs:s (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*sx0+t1*sx1+t2*sx2+t3*sx3):=by simp only[map_add,map_smul,smul_eq_mul,es0,es1,es2,es3]
    have ha:a (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*ax0+t1*ax1+t2*ax2+t3*ax3):=by simp only[map_add,map_smul,smul_eq_mul,ea0,ea1,ea2,ea3]
    have hb:b (t0•z0+t1•z1+t2•z2+t3•z3)=(t0*bx0+t1*bx1+t2*bx2+t3*bx3):=by simp only[map_add,map_smul,smul_eq_mul,eb0,eb1,eb2,eb3]
    have e:∀j r,aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ j)=P7kJ w (![0,0,0,0,s (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![t0,t1,0,0,a (t0•z0+t1•z1+t2•z2+t3•z3)] j) (![0,0,t2,t3,b (t0•z0+t1•z1+t2•z2+t3•z3)] j) r:=fun j r=>by rw[J _ g (congrArg Prod.fst hf)];fin_cases j<;>simp[X,Z,E,a6,hf]
    refine⟨?_,?_,?_⟩
    ·have c:=P7gV τ (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (t1) (0) (0) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (0) (t2) (t3) (b (t0•z0+t1•z1+t2•z2+t3•z3)) e (T _ g _ ((d 1).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
    ·have c:=P7gV ((Equiv.swap 1 2).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (0) (t1) (0) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (t2) (0) (t3) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 2).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
    ·have c:=P7gV ((Equiv.swap 1 3).trans τ) (0) (0) (0) (0) (s (t0•z0+t1•z1+t2•z2+t3•z3)) (t0) (0) (0) (t1) (a (t0•z0+t1•z1+t2•z2+t3•z3)) (0) (t3) (t2) (0) (b (t0•z0+t1•z1+t2•z2+t3•z3)) (fun j r=>by change aA (t0•z0+t1•z1+t2•z2+t3•z3) r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d 3).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c
   exact P7akC3 Q HP
 ·-- kernel 1: W.map f is a hyperplane (no a4); chart proof, certificate cores in K1Cores (k1/olean)
  obtain⟨r,⟨P,hr⟩,a3⟩:=Submodule.exists_mem_ne_zero_of_ne_bot K0
  have H (B:s r=0) (K:a r=0) (M:b r=0):False:=by
   apply a3;funext ⟨n,j⟩;rw[cQ r n j];have zt (k:Fin 5):aA r n k=0:=by
    by_cases hk:k=4
    ·subst k;rw[S,B,K,M];fin_cases n<;>simp[P7kJ]
    ·obtain⟨l,rfl⟩:k∈Set.range (4:Fin 5).succAbove:=by simpa using hk
     exact congrFun (x ⟨P,hr⟩).2 (l,n)
   simp[zt]
  have k1:Module.finrank ℂ (W L i⊓LinearMap.ker f:Submodule ℂ bI)=1:=le_antisymm b1 (Nat.one_le_iff_ne_zero.mpr fun h=>K0 (Submodule.finrank_eq_zero.mp h))
  have m4:Module.finrank ℂ ((W L i).map f)=4:=by omega
  have one:(1:bI)∈W L i:=Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have f1:f 1=((-3/2:ℂ),0):=Prod.ext (by simp[f,u,aV,k1aA1]<;>norm_num) (funext fun k=>by simp[f,q,P7gL,u,aV,k1aA1]<;>norm_num)
  have lt:(W L i).map f<⊤:=lt_of_le_of_ne le_top fun h=>by
   have h5:=congrArg (fun S:Submodule ℂ (ℂ×(Fin 4→ℂ))=>Module.finrank ℂ S) h
   simp only[finrank_top,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self] at h5;omega
  obtain⟨φ,hφ0,hle⟩:=Submodule.exists_le_ker_of_lt_top _ lt
  have kr:Module.finrank ℂ (LinearMap.ker φ)≤4:=by
   have e:=φ.finrank_range_add_finrank_ker
   have p:Module.finrank ℂ (LinearMap.range φ)≠0:=fun h=>hφ0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
   simp only[Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self] at e;omega
  have heq:(W L i).map f=LinearMap.ker φ:=Submodule.eq_of_le_of_finrank_le hle (by omega)
  have mem (y:Fin 4→ℂ) (hy:φ (0,y)=0):∃z∈W L i,f z=(0,y):=by
   have h:((0:ℂ),y)∈(W L i).map f:=by rw[heq];exact hy
   simpa[Submodule.mem_map] using h
  have φy (y:Fin 4→ℂ):φ (0,y)=∑k,y k*φ (0,Pi.single k 1):=by
   have e:((0:ℂ),y)=∑k,y k•((0:ℂ),(Pi.single k 1:Fin 4→ℂ)):=Prod.ext (by simp[Prod.fst_sum]) (funext fun j=>by simp[Prod.snd_sum,Finset.sum_apply,Pi.single_apply])
   rw[e,map_sum];simp only[map_smul,smul_eq_mul]
  have p0:φ (1,0)=0:=by
   have h:=hle (Submodule.mem_map_of_mem one);rw[LinearMap.mem_ker,f1] at h
   have e:((-3/2:ℂ),(0:Fin 4→ℂ))=(-3/2:ℂ)•((1:ℂ),(0:Fin 4→ℂ)):=Prod.ext (by simp) (by simp)
   rw[e,map_smul,smul_eq_mul] at h;simpa using h
  obtain⟨m,hm⟩:∃m,φ (0,Pi.single m 1)≠0:=by
   by_contra hc;push_neg at hc;apply hφ0;apply LinearMap.ext;rintro⟨x0,y⟩
   have e:(x0,y)=x0•((1:ℂ),(0:Fin 4→ℂ))+((0:ℂ),y):=Prod.ext (by simp) (by simp)
   rw[e,map_add,map_smul,p0,φy];simp[hc]
  let pm (k:Fin 4):ℂ:=φ (0,Pi.single k 1)
  let yv (i:Fin 3):Fin 4→ℂ:=Pi.single (k1fr m i) 1+(-pm (k1fr m i)/pm m)•Pi.single m 1
  have hy (i:Fin 3):φ (0,yv i)=0:=by
   have n:=k1fr_ne m i
   rw[φy];simp only[yv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_ite,mul_one,mul_zero]
   change pm (k1fr m i)+-pm (k1fr m i)/pm m*pm m=0
   have hm':pm m≠0:=hm
   rw[div_mul_cancel₀ _ hm'];ring
  obtain⟨z0,O0,h0⟩:=mem _ (hy 0);obtain⟨z1,O1,h1⟩:=mem _ (hy 1);obtain⟨z2,O2,h2⟩:=mem _ (hy 2)
  obtain⟨sx0,es0⟩:∃x,s z0=x:=⟨_,rfl⟩
  obtain⟨sx1,es1⟩:∃x,s z1=x:=⟨_,rfl⟩
  obtain⟨sx2,es2⟩:∃x,s z2=x:=⟨_,rfl⟩
  obtain⟨ax0,ea0⟩:∃x,a z0=x:=⟨_,rfl⟩
  obtain⟨ax1,ea1⟩:∃x,a z1=x:=⟨_,rfl⟩
  obtain⟨ax2,ea2⟩:∃x,a z2=x:=⟨_,rfl⟩
  obtain⟨bx0,eb0⟩:∃x,b z0=x:=⟨_,rfl⟩
  obtain⟨bx1,eb1⟩:∃x,b z1=x:=⟨_,rfl⟩
  obtain⟨bx2,eb2⟩:∃x,b z2=x:=⟨_,rfl⟩
  obtain⟨Y00,eY00⟩:∃x,yv 0 0=x:=⟨_,rfl⟩
  obtain⟨Y01,eY01⟩:∃x,yv 0 1=x:=⟨_,rfl⟩
  obtain⟨Y02,eY02⟩:∃x,yv 0 2=x:=⟨_,rfl⟩
  obtain⟨Y03,eY03⟩:∃x,yv 0 3=x:=⟨_,rfl⟩
  obtain⟨Y10,eY10⟩:∃x,yv 1 0=x:=⟨_,rfl⟩
  obtain⟨Y11,eY11⟩:∃x,yv 1 1=x:=⟨_,rfl⟩
  obtain⟨Y12,eY12⟩:∃x,yv 1 2=x:=⟨_,rfl⟩
  obtain⟨Y13,eY13⟩:∃x,yv 1 3=x:=⟨_,rfl⟩
  obtain⟨Y20,eY20⟩:∃x,yv 2 0=x:=⟨_,rfl⟩
  obtain⟨Y21,eY21⟩:∃x,yv 2 1=x:=⟨_,rfl⟩
  obtain⟨Y22,eY22⟩:∃x,yv 2 2=x:=⟨_,rfl⟩
  obtain⟨Y23,eY23⟩:∃x,yv 2 3=x:=⟨_,rfl⟩
  have hm4:∀k:Fin 4,k=0∨k=1∨k=2∨k=3:=by decide
  have fin (r':bI) (P':r'∈W L i) (hr':f r'=0) (sr ar br:ℂ) (esr:s r'=sr) (ear:a r'=ar) (ebr:b r'=br) (hn:ar=1∨(ar=0∧sr=1)∨(ar=0∧sr=0∧br=1)):False:=by
   have hfv (t0 t1 t2 mu:ℂ):f (t0•z0+t1•z1+t2•z2+mu•r')=(0,![t0*Y00+t1*Y10+t2*Y20,t0*Y01+t1*Y11+t2*Y21,t0*Y02+t1*Y12+t2*Y22,t0*Y03+t1*Y13+t2*Y23]):=by
    rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,hr'];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp[←eY00,←eY01,←eY02,←eY03,←eY10,←eY11,←eY12,←eY13,←eY20,←eY21,←eY22,←eY23])
   have gv (t0 t1 t2 mu:ℂ):t0•z0+t1•z1+t2•z2+mu•r'∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem mu P')
   have gmem (la t0 t1 t2 mu:ℂ):la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r')∈W L i:=(W L i).add_mem ((W L i).smul_mem la one) (gv t0 t1 t2 mu)
   have hs (t0 t1 t2 mu:ℂ):s (t0•z0+t1•z1+t2•z2+mu•r')=t0*sx0+t1*sx1+t2*sx2+mu*sr:=by simp only[map_add,map_smul,smul_eq_mul,es0,es1,es2,esr]
   have ha (t0 t1 t2 mu:ℂ):a (t0•z0+t1•z1+t2•z2+mu•r')=t0*ax0+t1*ax1+t2*ax2+mu*ar:=by simp only[map_add,map_smul,smul_eq_mul,ea0,ea1,ea2,ear]
   have hb (t0 t1 t2 mu:ℂ):b (t0•z0+t1•z1+t2•z2+mu•r')=t0*bx0+t1*bx1+t2*bx2+mu*br:=by simp only[map_add,map_smul,smul_eq_mul,eb0,eb1,eb2,ebr]
   by_cases E:c (τ 2)=w
   ·by_cases E3:c (τ 3)=w
    ·have HP:K1HP_P1 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:=by
      intro la t0 t1 t2 mu
      have e:∀j n,aA (la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r')) n (τ j)=P7kJ w (![(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr))] j) (![(t0*Y00+t1*Y10+t2*Y20),(t0*Y01+t1*Y11+t2*Y21),(t0*Y02+t1*Y12+t2*Y22),(t0*Y03+t1*Y13+t2*Y23),(t0*ax0+t1*ax1+t2*ax2+mu*ar)] j) (![(0),(0),(0),(0),(t0*bx0+t1*bx1+t2*bx2+mu*br)] j) n:=fun j n=>by
       rw[k1aA,J _ (gv t0 t1 t2 mu) (congrArg Prod.fst (hfv t0 t1 t2 mu)),K1kJ];fin_cases j<;>simp[X,Z,E,E3,hfv,hs,ha,hb]
      refine⟨?_,?_,?_⟩
      ·exact P7gV τ (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y01+t1*Y11+t2*Y21) (t0*Y02+t1*Y12+t2*Y22) (t0*Y03+t1*Y13+t2*Y23) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (0) (0) (t0*bx0+t1*bx1+t2*bx2+mu*br) e (T _ (gmem la t0 t1 t2 mu) _ ((d 1).mp (by decide)) _ hτ0m)
      ·exact P7gV ((Equiv.swap 1 2).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y02+t1*Y12+t2*Y22) (t0*Y01+t1*Y11+t2*Y21) (t0*Y03+t1*Y13+t2*Y23) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (0) (0) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 2).mp (by decide)) _ hτ0m)
      ·exact P7gV ((Equiv.swap 1 3).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y03+t1*Y13+t2*Y23) (t0*Y02+t1*Y12+t2*Y22) (t0*Y01+t1*Y11+t2*Y21) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (0) (0) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 3).mp (by decide)) _ hτ0m)
     rcases hn with hn1|⟨hn1,hn2⟩|⟨hn1,hn2,hn3⟩<;>rcases hm4 m with rfl|rfl|rfl|rfl
     ·exact K1C_P1_01 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P1_11 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P1_21 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P1_31 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1
     ·exact K1C_P1_00 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P1_10 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P1_20 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P1_30 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P1_02 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P1_12 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P1_22 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P1_32 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2 hn3
    ·have HP:K1HP_P2 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:=by
      intro la t0 t1 t2 mu
      have e:∀j n,aA (la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r')) n (τ j)=P7kJ w (![(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr))] j) (![(t0*Y00+t1*Y10+t2*Y20),(t0*Y01+t1*Y11+t2*Y21),(t0*Y02+t1*Y12+t2*Y22),(0),(t0*ax0+t1*ax1+t2*ax2+mu*ar)] j) (![(0),(0),(0),(t0*Y03+t1*Y13+t2*Y23),(t0*bx0+t1*bx1+t2*bx2+mu*br)] j) n:=fun j n=>by
       rw[k1aA,J _ (gv t0 t1 t2 mu) (congrArg Prod.fst (hfv t0 t1 t2 mu)),K1kJ];fin_cases j<;>simp[X,Z,E,E3,hfv,hs,ha,hb]
      refine⟨?_,?_,?_⟩
      ·exact P7gV τ (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y01+t1*Y11+t2*Y21) (t0*Y02+t1*Y12+t2*Y22) (0) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (0) (t0*Y03+t1*Y13+t2*Y23) (t0*bx0+t1*bx1+t2*bx2+mu*br) e (T _ (gmem la t0 t1 t2 mu) _ ((d 1).mp (by decide)) _ hτ0m)
      ·exact P7gV ((Equiv.swap 1 2).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y02+t1*Y12+t2*Y22) (t0*Y01+t1*Y11+t2*Y21) (0) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (0) (t0*Y03+t1*Y13+t2*Y23) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 2).mp (by decide)) _ hτ0m)
      ·exact P7gV ((Equiv.swap 1 3).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (0) (t0*Y02+t1*Y12+t2*Y22) (t0*Y01+t1*Y11+t2*Y21) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (t0*Y03+t1*Y13+t2*Y23) (0) (0) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 3).mp (by decide)) _ hτ0m)
     rcases hn with hn1|⟨hn1,hn2⟩|⟨hn1,hn2,hn3⟩<;>rcases hm4 m with rfl|rfl|rfl|rfl
     ·exact K1C_P2_01 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P2_11 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P2_21 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
     ·exact K1C_P2_31 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1
     ·exact K1C_P2_00 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P2_10 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P2_20 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P2_30 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2
     ·exact K1C_P2_02 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P2_12 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P2_22 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
     ·exact K1C_P2_32 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2 hn3
   ·have a6:c (τ 3)≠w:=fun e=>E ((a7.resolve_left E).trans e)
    have HP:K1HP_P3 w Y00 Y01 Y02 Y03 Y10 Y11 Y12 Y13 Y20 Y21 Y22 Y23 sx0 sx1 sx2 ax0 ax1 ax2 bx0 bx1 bx2 sr ar br:=by
     intro la t0 t1 t2 mu
     have e:∀j n,aA (la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r')) n (τ j)=P7kJ w (![(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la),(-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr))] j) (![(t0*Y00+t1*Y10+t2*Y20),(t0*Y01+t1*Y11+t2*Y21),(0),(0),(t0*ax0+t1*ax1+t2*ax2+mu*ar)] j) (![(0),(0),(t0*Y02+t1*Y12+t2*Y22),(t0*Y03+t1*Y13+t2*Y23),(t0*bx0+t1*bx1+t2*bx2+mu*br)] j) n:=fun j n=>by
      rw[k1aA,J _ (gv t0 t1 t2 mu) (congrArg Prod.fst (hfv t0 t1 t2 mu)),K1kJ];fin_cases j<;>simp[X,Z,E,a6,hfv,hs,ha,hb]
     refine⟨?_,?_,?_⟩
     ·exact P7gV τ (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (t0*Y01+t1*Y11+t2*Y21) (0) (0) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (0) (t0*Y02+t1*Y12+t2*Y22) (t0*Y03+t1*Y13+t2*Y23) (t0*bx0+t1*bx1+t2*bx2+mu*br) e (T _ (gmem la t0 t1 t2 mu) _ ((d 1).mp (by decide)) _ hτ0m)
     ·exact P7gV ((Equiv.swap 1 2).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (0) (t0*Y01+t1*Y11+t2*Y21) (0) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (t0*Y02+t1*Y12+t2*Y22) (0) (t0*Y03+t1*Y13+t2*Y23) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 2).mp (by decide)) _ hτ0m)
     ·exact P7gV ((Equiv.swap 1 3).trans τ) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la) (-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr)) (t0*Y00+t1*Y10+t2*Y20) (0) (0) (t0*Y01+t1*Y11+t2*Y21) (t0*ax0+t1*ax1+t2*ax2+mu*ar) (0) (t0*Y03+t1*Y13+t2*Y23) (t0*Y02+t1*Y12+t2*Y22) (0) (t0*bx0+t1*bx1+t2*bx2+mu*br) (fun j r=>by change aA _ r (τ (Equiv.swap 1 3 j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d 3).mp (by decide)) _ hτ0m)
    rcases hn with hn1|⟨hn1,hn2⟩|⟨hn1,hn2,hn3⟩<;>rcases hm4 m with rfl|rfl|rfl|rfl
    ·exact K1C_P3_01 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
    ·exact K1C_P3_11 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
    ·exact K1C_P3_21 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1
    ·exact K1C_P3_31 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1
    ·exact K1C_P3_00 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
    ·exact K1C_P3_10 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
    ·exact K1C_P3_20 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2
    ·exact K1C_P3_30 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2
    ·exact K1C_P3_02 Q HP (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
    ·exact K1C_P3_12 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
    ·exact K1C_P3_22 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY03];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY13];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY23];simp[yv,k1fr]) hn1 hn2 hn3
    ·exact K1C_P3_32 Q HP (by rw[←eY00];simp[yv,k1fr]) (by rw[←eY01];simp[yv,k1fr]) (by rw[←eY02];simp[yv,k1fr]) (by rw[←eY10];simp[yv,k1fr]) (by rw[←eY11];simp[yv,k1fr]) (by rw[←eY12];simp[yv,k1fr]) (by rw[←eY20];simp[yv,k1fr]) (by rw[←eY21];simp[yv,k1fr]) (by rw[←eY22];simp[yv,k1fr]) hn1 hn2 hn3
  by_cases ha0:a r=0
  ·by_cases hs0:s r=0
   ·have hb0:b r≠0:=fun e=>H hs0 ha0 e
    exact fin ((b r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inr (Or.inr ⟨by simp[ha0],by simp[hs0],by simp[hb0]⟩))
   ·exact fin ((s r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inr (Or.inl ⟨by simp[ha0],by simp[hs0]⟩))
  ·exact fin ((a r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inl (by simp[ha0]))
end Ac.Af
end PEqualNP.Outside.L_gct_215
