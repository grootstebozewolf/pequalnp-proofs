import P7mS1
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av
lemma P7pN {L:Submodule ℂ aC} (hL:aD L) (h7:aX L=7)
  {i:Fin 4} (Z:u L i=3):
  ∃
   (L':Submodule ℂ aC) (B:Finset (Fin 5)),
   aD L'∧aX L'=7∧u L' i=3∧
   ((B={0,1,2}∧Pi.single 3 (1:ℂ)-Pi.single 4 1∈U L' i)∨B={0,1,2,3})∧
   ∀z∈eQ (U L' i),∀j∈B,∀k∈B,z j=z k:=by
 classical
 have dn:=mM (U L i);rw[tE,Z] at dn;obtain⟨η,a,b,_,r,p,E⟩:=qX _ (by omega) (oM (i:=i) hL).1;have M (w:aH) (s:∑j,w j=0) (t:∑j,w j*η j=0):w∈U L i:=by
  have nn:eQ (eQ (U L i))=U L i:=
   (Submodule.eq_of_le_of_finrank_eq
     (fun w n=>eK.mpr fun z o=>by simpa[mul_comm] using eK.mp o w n)
     (by have:=mM (U L i);have:=mM (eQ (U L i));omega)).symm
  rw[←nn];apply eK.mpr;intro z o
  calc
   ∑
    j,z j*w j=∑j,(w j*z a+w j*η j*(z b-z a)):=
    sum_congr rfl fun j _=>by rw[E z o j];ring
   _=0:=by rw[sum_add_distrib,←sum_mul,←sum_mul,s,t];ring
 have G (x y:Fin 5) (e:η x=η y):Pi.single x (1:ℂ)-Pi.single y 1∈U L i:=M _ (by simp[sum_sub_distrib]) (by simp[sub_mul,sum_sub_distrib,Pi.single_apply,ite_mul,e]);have P:∀c,η c=0∨η c=1:=by
  intro c;by_contra! H;have R (k:Fin 5):∃w∈U L i,w k≠0:=by
   by_contra! h
   let z:aH:=Pi.single k 1
   have o:z∈eQ (U L i):=eK.mpr fun w n=>by simp[z,Pi.single_apply,mul_ite,h w n]
   have C:=E z o c;have K:=E z o k;by_cases ka:k=a
   ·subst k;have cb:c≠a:=fun e=>H.1 (e▸r)
    have ba:b≠a:=fun e=>by rw[e,r] at p;exact zero_ne_one p
    simp[z,cb,ba] at C;exact H.2 (by linear_combination C)
   by_cases kb:k=b
   ·subst k;have cb:c≠b:=fun e=>H.2 (e▸p)
    simp[z,cb,Ne.symm ka] at C;exact H.1 C.symm
   simp[z,Ne.symm ka,Ne.symm kb] at K
  apply Br.P7geo hL η M (by have:=jP hL i;omega) ?_ ?_ a b c (by simp[r,p]) (by simpa[r] using H.1.symm) (by simpa[p] using H.2.symm)
  ·intro S d;obtain⟨j,q⟩:=card_eq_one.mp (show Sᶜ.card=1 by simp[card_compl,d]);obtain⟨w,n,a5⟩:=R j;have a6:Function.Injective ((aK S).domRestrict (W L i)):=fun x y h=>
    gJ hL n a5<| funext fun⟨k,s⟩=>by
     have m:j.succAbove k∈S:=by by_contra hn;exact Fin.succAbove_ne j k (mem_singleton.mp (q▸mem_compl.mpr hn))
     simpa[aK,jQ] using congrFun h (S.equivFin ⟨_,m⟩,s)
   have:=jP hL i;rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj a6];omega
  ·intro x y z e f g;have Q:x≠y:=fun h=>e (congrArg η h)
   have xz:x≠z:=fun h=>f (congrArg η h)
   have yz:y≠z:=fun h=>g (congrArg η h)
   let w:aH:=Pi.single x (η y-η z)+Pi.single y (η z-η x)+Pi.single z (η x-η y)
   have n:=M w (by simp[w,Pi.add_apply,sum_add_distrib])
    (by simp[w,add_mul,sum_add_distrib,Pi.single_apply,ite_mul];ring)
   have h:=dO hL n {x,y,z} fun k=>by clear E r p;by_cases hx:k=x<;>by_cases hy:k=y<;>by_cases o:k=z<;>simp_all[w,sub_ne_zero,Ne.symm]
   simp[Q,xz,yz] at h;omega
 let F:=univ.filter (η · =0)
 have cb:=card_compl F;simp only[Fintype.card_fin] at cb;have a7:=card_pos.mpr (show F.Nonempty from⟨a,by simp[F,r]⟩);have a8:=card_pos.mpr (show Fᶜ.Nonempty from⟨b,by simp[F,p]⟩);obtain⟨A,dm,a9,sd,se⟩:
   ∃
    A:Finset (Fin 5),3≤A.card∧A.card<5∧
    (∀j∈A,∀k∈A,η j=η k)∧∀j∈Aᶜ,∀k∈Aᶜ,η j=η k:=by
  have s0:∀j∈F,∀k∈F,η j=η k:=fun j q k J=>by simp only[F,mem_filter,mem_univ,true_and] at q J;rw[q,J]
  have s1:∀j∈Fᶜ,∀k∈Fᶜ,η j=η k:=fun j q k J=>by
   have X:∀m∈Fᶜ,η m=1:=by simpa[F] using fun m=>(P m).resolve_left
   rw[X j q,X k J]
  by_cases h:3≤F.card
  ·exact⟨F,h,by omega,s0,s1⟩
  ·exact⟨Fᶜ,by omega,by omega,s1,by simpa using s0⟩
 let B:Finset (Fin 5):=if A.card=3 then{0,1,2} else{0,1,2,3}
 have hB:B.card=A.card:=by dsimp[B];split_ifs with h;simp[h];simp;omega
 obtain⟨σ,hσ⟩:=Equiv.Perm.exists_map_finset_eq B A hB;have memσ (j:Fin 5):j∈B↔σ j∈A:=by simp[←hσ]
 obtain⟨a4,a3,a0,N⟩:=P7aCq hL h7 Z σ;refine⟨L.map (P7pP σ),B,a4,a3,a0,?_,?_⟩
 ·by_cases v:A.card=3
  ·refine Or.inl ⟨by simp[B,v],?_⟩;have a1:σ 3∈Aᶜ:=mem_compl.mpr fun h=>by have:=(memσ 3).mpr h;simp[B,v] at this
   have a2:σ 4∈Aᶜ:=mem_compl.mpr fun h=>by have:=(memσ 4).mpr h;simp[B,v] at this
   rw[N];exact⟨_,G _ _ (se _ a1 _ a2),funext fun k=>by simp[Pi.single_apply,σ.injective.eq_iff]⟩
  ·exact Or.inr (by simp[B,v])
 ·intro z o j q k J;have O:z∘σ.symm∈eQ (U L i):=eK.mpr fun w n=>by
   have h:=eK.mp o (w∘σ) (N▸⟨w,n,rfl⟩);simp only[Function.comp_apply] at h ⊢
   rw[←Equiv.sum_comp σ (fun l=>w l*z (σ.symm l))];simpa using h
  have T:=E _ O (σ j);have V:=E _ O (σ k);simp only[Function.comp_apply,Equiv.symm_apply_apply] at T V;rw[T,V,sd _ ((memσ j).mp q) _ ((memσ k).mp J)]
lemma P7qR {P:Submodule ℂ bI} (V:(1:bI)∈P)
  {B:Finset (Fin 5)} (o:(0:Fin 5)∈B)
  (hr:4≤Module.finrank ℂ (P.map (aK B)))
  (y:∀v∈P,∀j∈B,∀k∈B,q v j=q v k):
  ∃
   (ω:ℂ) (c:Fin 5→ℂ),ω^2+ω+1=0∧(∀j∈B,c j=ω∨c j= -1-ω)∧
   ∀
    v∈P,∀j∈B,∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3):=by
 classical
 let F:=(LinearMap.funLeft ℂ ℂ (fun r:Fin 3=>(B.equivFin ⟨0,o⟩,r))).domRestrict (P.map (aK B))
 have R:LinearMap.ker F≠ ⊥ :=fun h=>by have:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h);rw[Module.finrank_fin_fun] at this;exact absurd (hr.trans this) (by decide)
 obtain⟨z,G,a0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot R;obtain⟨u,hu,O⟩:=z.2;have N (r:Fin 3):aA u r 0=0:=by have h:z.1 (B.equivFin ⟨0,o⟩,r)=0:=congrFun G r;simpa[←O,aK] using h
 obtain⟨j,x,C,E⟩:∃j∈B,∃r:Fin 3,aA u r j≠0:=by by_contra! H;exact a0 (Subtype.ext (O▸funext fun⟨k,r⟩=>H _ (B.equivFin.symm k).2 r))
 have m (v w:bI) (r:Fin 3) (k:Fin 5):aA (v+w) r k=aA v r k+aA w r k:=congrFun (map_add (aA1 k) v w) r;have Q (v:bI) (a:v∈P):q (u+v) j=q v j:=by rw[y _ (P.add_mem hu a) j x 0 o,y v a j x 0 o];simp[q,m,N]
 have i:q u j=0:=by rw[y u hu j x 0 o];simp[q,N]
 let h (s:Fin 3):=aA u s j
 have g:h 0+h 1+h 2=0:=by have e:= Q 1 V;rw[add_comm u 1,aHe] at e;simp only[q,iS] at e i;dsimp[h];linear_combination(i-e)/6
 have t:h 0^2+h 0*h 1+h 1^2=0:=by simp only[q] at i;dsimp[h] at g ⊢;linear_combination-i/2+(h 0+h 1)*g
 have p:h 0≠0:=fun G=>by
  have Z:h 1=0:=by simpa[G] using t
  have a2:h 2=0:=by simpa[G,Z] using g
  change h C≠0 at E;fin_cases C<;>contradiction
 let ω:=h 1/h 0
 have hω:ω^2+ω+1=0:=by dsimp[ω];field_simp[p];linear_combination t
 have A:h 1=ω*h 0:=by dsimp[ω];field_simp[p]
 have J:h 2=(-1-ω)*h 0:=by linear_combination g-A
 have T (v:bI) (a:v∈P) (k:Fin 5) (b:k∈B):aV v k=aV v 0:=by have e:=y (1+v) (P.add_mem V a) k b 0 o;have f:=y v a k b 0 o;simp only[q,iS] at e;unfold q at f;unfold aV;linear_combination(f-e)/6
 let d (v:bI) (r:Fin 3) (k:Fin 5):=aA v r k-aV v 0/3
 have qd (v:bI) (a:v∈P) (k:Fin 5) (b:k∈B):
   q v k=6*(aV v 0/3)^2-2*((d v 0 k)^2+d v 0 k*d v 1 k+(d v 1 k)^2):=by
  dsimp[d];rw[←T v a k b];unfold q aV;ring
 have X:(1+2*ω)≠0:=fun e=>by
  have:(-3:ℂ)=0:=by linear_combination(1+2*ω)*e-4*hω
  norm_num at this
 have sq (v:bI) (a:v∈P) (k:Fin 5) (b:k∈B):
   (d v 1 k-ω*d v 0 k)*(d v 1 k-(-1-ω)*d v 0 k)=0:=by
  have kK:h 0*(aA v 0 j+ω*aA v 1 j+(-1-ω)*aA v 2 j)=0:=by have e:= Q v a;simp only[q,m] at e i;dsimp[h] at g A J;linear_combination(i-e)/2+(aA v 0 j+aA v 1 j+aA v 2 j)*g-aA v 1 j*A-aA v 2 j*J
  have a1:=(mul_eq_zero.mp kK).resolve_left p;have dj:d v 1 j=ω*d v 0 j:=by
   have e:(1+2*ω)*(d v 1 j-ω*d v 0 j)=0:=by dsimp[d];rw[←T v a j x];unfold aV;linear_combination a1-2*(aA v 0 j-(aA v 0 j+aA v 1 j+aA v 2 j)/3)*hω
   linear_combination(mul_eq_zero.mp e).resolve_left X
  have e:=y v a k b j x;rw[qd v a k b,qd v a j x,dj] at e;linear_combination-e/2+(d v 0 j)^2*hω-(d v 0 k)^2*hω
 have l (k:Fin 5) (b:k∈B):∃c:ℂ,(c=ω∨c= -1-ω)∧∀v∈P,d v 1 k=c*d v 0 k:=by
  have n (v:bI) (a:v∈P):=(mul_eq_zero.mp (sq v a k b)).imp sub_eq_zero.mp sub_eq_zero.mp;by_cases S:∀v∈P,d v 1 k=ω*d v 0 k
  ·exact⟨ω,Or.inl rfl,S⟩
  push Not at S;obtain⟨v,a,K⟩:=S
  refine⟨-1-ω,Or.inr rfl,fun w hw=>by_contra fun M=> ?_⟩;have ve:=(n v a).resolve_left K;have we:=(n w hw).resolve_right M;have U (r:Fin 3):d (v+w) r k=d v r k+d w r k:=by dsimp[d,aV];simp only[m];ring
  rcases n (v+w) (P.add_mem a hw) with e|e<;>rw[U,U] at e
  ·exact K (by linear_combination e-we)
  ·exact M (by linear_combination e-ve)
 let c (k:Fin 5):ℂ:=if b:k∈B then(l k b).choose else ω
 refine⟨ω,c,hω,fun k b=>by simpa[c,b] using(l k b).choose_spec.1,fun v a k b r=> ?_⟩;have e:d v 1 k=c k*d v 0 k:=by simpa[c,b] using(l k b).choose_spec.2 v a
 dsimp[d] at e;rw[←T v a k b] at e ⊢;unfold aV at e ⊢
 fin_cases r<;>[simp;(simp;linear_combination e);(simp;linear_combination-e)]
lemma P7aEj (w s p q:ℂ) (r:Fin 3):P7kJ (-1-w) s q p r=P7kJ w s p q r:=by fin_cases r<;>simp[P7kJ]<;>ring
lemma P7gW {w:ℂ} (B:w^2+w+1=0) (σ:Equiv.Perm (Fin 5))
  {M:bI} {S X Y:Fin 5→ℂ} (x:∀j r,aA M r (σ j)=P7kJ w (S j) (X j) (Y j) r)
  (A:S 0=S 1) (m:Y 0=0) (n:Y 1=0) (o:G M (σ 1)=G M (σ 0)):
  let g:= -(∑j,S j)/3
  let h:= -(∑j,X j)/3
  let i:= -(∑j,Y j)/3
  let e (u v:Fin 5):=6*(h+X u)*(h+X v)-3*((g+S u)*(i+Y v)+(g+S v)*(i+Y u))
  (X 0-X 1)*(e 2 3+e 2 4+e 3 4)=0:=by
 let N:=P7vF σ M
 have y (j:Fin 5) (r:Fin 3):aA N r j=P7kJ w (S j) (X j) (Y j) r:=by rw[P7vC,x]
 let g:= -(∑j,S j)/3;let h:= -(∑j,X j)/3;let i:= -(∑j,Y j)/3
 have d (j:Fin 5):(fun r=>N (r,j))=P7kJ w (g+S j) (h+X j) (i+Y j):=by funext r;rw[cQ N r j];simp only[y,Fin.sum_univ_five,g,h,i];fin_cases r<;>simp[P7kJ]<;>ring
 have sub:(fun r=>N (r,0))-(fun r=>N (r,1))=P7kJ w 0 (X 0-X 1) 0:=by rw[d,d];funext r;fin_cases r<;>simp[P7kJ,A,m,n]<;>ring
 have f:let c (j:Fin 5) (r:Fin 3):=N (r,j)
  G
   N 1-G N 0=P7dd (c 0-c 1) (c 2) (c 3)+P7dd (c 0-c 1) (c 2) (c 4)+
   P7dd (c 0-c 1) (c 3) (c 4):=by simp[P7dd,G,cJ,Fin.sum_univ_five];ring
 have k (z s p q t a b:ℂ):
   P7dd (P7kJ w 0 z 0) (P7kJ w s p q) (P7kJ w t a b)=z*(6*p*a-3*(s*b+t*q)):=by
  simp[P7dd,P7kJ];linear_combination z*(2*s*b+2*t*q-6*p*a+2*p*b+2*q*a+2*q*b-2*s*a-2*p*t)*B
 have l:G N 1-G N 0=0:=by simp[N,P7aEi,o]
 dsimp only at f;rw[l,sub,d 2,d 3,d 4,k,k,k] at f;dsimp only[g,h,i] at f ⊢;linear_combination-f
lemma aA_smul (s:ℂ) (v:bI) (r:Fin 3) (j:Fin 5):aA (s•v) r j=s*aA v r j:=by
 simp only[aA,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum];ring
lemma aA_add (u v:bI) (r:Fin 3) (j:Fin 5):aA (u+v) r j=aA u r j+aA v r j:=by
 simp only[aA,Pi.add_apply,Finset.sum_add_distrib];ring
lemma aA_one (r:Fin 3) (j:Fin 5):aA (1:bI) r j= -3/2:=by
 simp[aA,Fin.sum_univ_five];norm_num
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
 have one_mem:(1:bI)∈W L i:=Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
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
 rcases hX with h|h|h
 ·have ι:X0*(X0)⁻¹=1:=mul_inv_cancel₀ h
  refine fin ((X0)⁻¹•e) ((-3:ℂ)•k1+(-2/3:ℂ)•(1:bI)+(3*Y0-1)•((X0)⁻¹•e)) ((W L i).smul_mem _ he)
   ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem _ hk1) ((W L i).smul_mem _ one_mem)) ((W L i).smul_mem _ ((W L i).smul_mem _ he)))
   (X0*(X0)⁻¹) (X1*(X0)⁻¹) (X2*(X0)⁻¹) (1-3*Y0+(3*Y0-1)*(X0*(X0)⁻¹)) (1-3*Y1+(3*Y0-1)*(X1*(X0)⁻¹)) (1-3*Y2+(3*Y0-1)*(X2*(X0)⁻¹)) ?_ ?_ ?_
  ·intro r j;simp only[aA_smul,AE];fin_cases j<;>simp[Br.aEm]<;>ring
  ·intro r j;simp only[aA_add,aA_smul,aA_one,AK,AE];fin_cases j<;>simp[Br.aSm,Br.aKm,Br.aEm,Br.fC]<;>ring
  ·exact Or.inl ⟨ι,by rw[ι];ring⟩
 ·have ι:X1*(X1)⁻¹=1:=mul_inv_cancel₀ h
  refine fin ((X1)⁻¹•e) ((-3:ℂ)•k1+(-2/3:ℂ)•(1:bI)+(3*Y1-1)•((X1)⁻¹•e)) ((W L i).smul_mem _ he)
   ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem _ hk1) ((W L i).smul_mem _ one_mem)) ((W L i).smul_mem _ ((W L i).smul_mem _ he)))
   (X0*(X1)⁻¹) (X1*(X1)⁻¹) (X2*(X1)⁻¹) (1-3*Y0+(3*Y1-1)*(X0*(X1)⁻¹)) (1-3*Y1+(3*Y1-1)*(X1*(X1)⁻¹)) (1-3*Y2+(3*Y1-1)*(X2*(X1)⁻¹)) ?_ ?_ ?_
  ·intro r j;simp only[aA_smul,AE];fin_cases j<;>simp[Br.aEm]<;>ring
  ·intro r j;simp only[aA_add,aA_smul,aA_one,AK,AE];fin_cases j<;>simp[Br.aSm,Br.aKm,Br.aEm,Br.fC]<;>ring
  ·exact Or.inr (Or.inl ⟨ι,by rw[ι];ring⟩)
 ·have ι:X2*(X2)⁻¹=1:=mul_inv_cancel₀ h
  refine fin ((X2)⁻¹•e) ((-3:ℂ)•k1+(-2/3:ℂ)•(1:bI)+(3*Y2-1)•((X2)⁻¹•e)) ((W L i).smul_mem _ he)
   ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem _ hk1) ((W L i).smul_mem _ one_mem)) ((W L i).smul_mem _ ((W L i).smul_mem _ he)))
   (X0*(X2)⁻¹) (X1*(X2)⁻¹) (X2*(X2)⁻¹) (1-3*Y0+(3*Y2-1)*(X0*(X2)⁻¹)) (1-3*Y1+(3*Y2-1)*(X1*(X2)⁻¹)) (1-3*Y2+(3*Y2-1)*(X2*(X2)⁻¹)) ?_ ?_ ?_
  ·intro r j;simp only[aA_smul,AE];fin_cases j<;>simp[Br.aEm]<;>ring
  ·intro r j;simp only[aA_add,aA_smul,aA_one,AK,AE];fin_cases j<;>simp[Br.aSm,Br.aKm,Br.aEm,Br.fC]<;>ring
  ·exact Or.inr (Or.inr ⟨ι,by rw[ι];ring⟩)
def P7e3 (a b c:ℂ):ℂ:=a*b*c-(a+b+c)*(a*b+b*c+c*a)+8/27*(a+b+c)^3
lemma P7aCs {L:Submodule ℂ aC} (hL:aD L) {i:Fin 4}
  (a2:Module.finrank ℂ (W L i)=5)
  (a3:Module.finrank ℂ ((W L i).map (aK {3,4}))≤3)
  {ω:ℂ} (hω:ω^2+ω+1=0) {c:Fin 5→ℂ}
  (R:∀j∈({0,1,2}:Finset (Fin 5)),c j=ω∨c j= -1-ω)
  (l:∀v∈W L i,∀j∈({0,1,2}:Finset (Fin 5)),∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3))
  (hG:∀v∈W L i,G v 0=G v 1)
  (hU:∀w:aH,w 0+w 1+w 2=0→w 3+w 4=0→w∈U L i):False:=by
 let K:Submodule ℂ bI:=W L i⊓LinearMap.ker (aK {3,4})
 let E:Submodule ℂ bI:=K⊓LinearMap.ker (P7gL 0 1 1 1)
 have a1:2≤Module.finrank ℂ E:=by
  have d1:Module.finrank ℂ ((W L i).map (aK {3,4}))+Module.finrank ℂ K=Module.finrank ℂ (W L i):=cX (W L i) (aK {3,4})
  let t:=(P7gL 0 1 1 1).domRestrict K
  have d2:=t.finrank_range_add_finrank_ker;have dl:Module.finrank ℂ (LinearMap.range t)≤1:=by simpa using(LinearMap.range t).finrank_le
  have de:Module.finrank ℂ (LinearMap.ker t)=Module.finrank ℂ E:=((LinearMap.ker (P7gL 0 1 1 1)).submoduleOfEquivInf K).finrank_eq;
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
  exact hee (Subtype.ext (P7sub hL hU hω R l heE.1.1 heE.1.2 he0 hkK.1 hkK.2 hk0))
 have B (j:Fin 5) (hj:j∈({0,1,2}:Finset (Fin 5))):c j^2+c j+1=0:=by rcases R j hj with h | h<;>rw[h]<;>linear_combination hω
 let x:E→ₗ[ℂ] (Fin 3→ℂ):=(LinearMap.pi fun j:Fin 3=>P7gL j.castSucc.castSucc 1 0 0).domRestrict E
 have C (z:E) (r:Fin 3) (j:Fin 5):
   aA z.1 r j= ![x z 0* ![1,c 0,-1-c 0] r,x z 1* ![1,c 1,-1-c 1] r,x z 2* ![1,c 2,-1-c 2] r,0,0] j:=by
  have V:aV z.1 0=0:=by simpa[P7gL,aV] using z.2.2
  have hb (k:Fin 5) (hk:k∈({3,4}:Finset (Fin 5))):aA z.1 r k=0:=by simpa[aK] using congrFun (show aK {3,4} z.1=0 from z.2.1.2) (({3,4}:Finset _).equivFin ⟨k,hk⟩,r)
  fin_cases j
  ·simpa[V,x,P7gL,mul_comm] using l _ z.2.1.1 0 (by decide) r
  ·simpa[V,x,P7gL,mul_comm] using l _ z.2.1.1 1 (by decide) r
  ·simpa[V,x,P7gL,mul_comm] using l _ z.2.1.1 2 (by decide) r
  ·exact hb 3 (by decide)
  ·exact hb 4 (by decide)
 have P (z:E) (d:ℂ) (J:d^2+d+1=0)
   (N:∀j:Fin 3,x z j≠0→c j.castSucc.castSucc=d):P7e3 (x z 0) (x z 1) (x z 2)=0:=by
  let p:aH:=fun j=> ![x z 0,x z 1,x z 2,0,0] j-(x z 0+x z 1+x z 2)/3
  have A:jF ![1,d,-1-d] p=z.1:=by
   funext ⟨r,j⟩;rw[cQ z.1 r j];have F (k:Fin 3):x z k* ![1,c k.castSucc.castSucc,-1-c k.castSucc.castSucc] r=x z k* ![1,d,-1-d] r:=by by_cases h:x z k=0<;>[simp[h];rw[N k h]]
   have h0:x z 0* ![1,c 0,-1-c 0] r=x z 0* ![1,d,-1-d] r:=F 0;have h1:x z 1* ![1,c 1,-1-c 1] r=x z 1* ![1,d,-1-d] r:=F 1;have h2:x z 2* ![1,c 2,-1-c 2] r=x z 2* ![1,d,-1-d] r:=F 2;simp only[Fin.sum_univ_five,C,h0,h1,h2,jF,p];fin_cases j<;>simp<;>ring
  have nz:d≠0:=by rintro rfl;norm_num at J
  have a0: -1-d≠0:=fun h=>by
   have e:d= -1:=by linear_combination-h
   rw[e] at J;norm_num at J
  have em:=vY hL (A.symm▸z.2.1.1) (by simp) (by simp;linear_combination-J)
   (by simpa using mul_ne_zero nz a0)
  have ep:vX p=P7e3 (x z 0) (x z 1) (x z 2):=by simp(config:={decide:=true}) [vX,P7e3,Fin.sum_univ_five,p];ring
  rwa [ep] at em
 let f:E→ₗ[ℂ] (Fin 2→ℂ):=(LinearMap.funLeft ℂ ℂ (Fin.castSucc:Fin 2→Fin 3)).comp x
 have O:Function.Injective f:=by
  rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro z N;have a:x z 0=0:=congrFun N 0;have b:x z 1=0:=congrFun N 1;have q:x z 2=0:=by simpa[P7e3,a,b] using P z (c 2) (B 2 (by decide)) fun j hj=>by fin_cases j<;>simp_all
  apply Subtype.ext;funext ⟨r,j⟩;rw[cQ z.1];have zt (k):aA z.1 r k=0:=by rw[C];fin_cases k<;>simp[a,b,q]
  simp[zt]
 have df:=LinearMap.finrank_le_finrank_of_injective O;rw[Module.finrank_fin_fun] at df;have Q:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f)
  (by rw[Module.finrank_fin_fun];omega)).mp O
 obtain⟨p,hp⟩:= Q ![1,0];obtain⟨q,hq⟩:= Q ![0,1];have o:x p 0=1:=congrFun hp 0;have s:x p 1=0:=congrFun hp 1;have u:x q 0=0:=congrFun hq 0;have w:x q 1=1:=congrFun hq 1;have n (σ:Equiv.Perm (Fin 5)) (v:bI) {c₀ y:ℂ} (hc₀:c₀^2+c₀+1=0)
   (hg:G v (σ 1)=G v (σ 0))
   (hv:∀k r,aA v r (σ k)= ![![1,c₀,-1-c₀] r,0,y* ![1,c 2,-1-c 2] r,0,0] k):
   c₀=c 2∧y^2=1:=by
  by_cases A:c₀=c 2
  ·refine⟨A,?_⟩;have g:=P7gW hc₀ σ (M:=v) (S:=0) (X:= ![1,0,y,0,0]) (Y:=0)
    (fun k r=>by rw[hv];fin_cases k<;>fin_cases r<;>simp[P7kJ,←A]<;>ring) rfl rfl rfl hg
   simp[Fin.sum_univ_five] at g;linear_combination-g/2
  ·exfalso;have dc:c 2= -1-c₀:=by
    have z2:(c 2-c₀)*(c 2+1+c₀)=0:=by linear_combination B 2 (by decide)-hc₀
    linear_combination(mul_eq_zero.mp z2).resolve_left (sub_ne_zero.mpr (Ne.symm A))
   have g:=P7gW hc₀ σ (M:=v) (S:=0) (X:= ![1,0,0,0,0]) (Y:= ![0,0,y,0,0])
    (fun k r=>by rw[hv];fin_cases k<;>fin_cases r<;>simp[P7kJ,dc]<;>ring) rfl rfl rfl hg
   simp[Fin.sum_univ_five] at g;norm_num at g
 have Z:=n 1 p.1 (y:=x p 2) (B 0 (by decide)) (hG _ p.2.1.1).symm fun k r=>by rw[C];fin_cases k<;>simp[o,s]
 have aq:=n (Equiv.swap 0 1) q.1 (y:=x q 2) (B 1 (by decide)) (hG _ q.2.1.1) fun k r=>by rw[C];fin_cases k<;>simp[u,w,Equiv.swap_apply_def]
 have m (z:E):=P z (c 2) (B 2 (by decide)) fun j _=>by fin_cases j<;>simp[Z.1,aq.1]
 have H (a:ℂ) (ha:a^2=1) (h:P7e3 1 0 a=0):a= -1:=by unfold P7e3 at h;linear_combination(27*h-(8*a-3)*ha)/5
 have T:=H (x p 2) Z.2 (by simpa[o,s] using m p);have U:=H (x q 2) aq.2 (by simpa[P7e3,u,w] using m q);have h:=m (p+q);norm_num[P7e3,map_add,o,s,T,u,w,U] at h
lemma P7aGi {w:ℂ} (g:w^2+w+1=0) (σ:Equiv.Perm (Fin 5))
  {M:bI} {s a b:ℂ}
  (e:∀j r,aA M r (σ j)=P7kJ w (![0,0,0,0,s] j) (![1,2,3,0,a] j) (![0,0,0,0,b] j) r)
  (h:G M (σ 1)=G M (σ 0)) (i:G M (σ 2)=G M (σ 0)):a=12∧s*b=108:=by
 have c:=P7gW g σ e rfl rfl rfl h;have d:=P7gW g ((Equiv.swap 1 2).trans σ) (M:=M)
  (S:= ![0,0,0,0,s]) (X:= ![1,3,2,0,a]) (Y:= ![0,0,0,0,b])
  (fun j r=>by change aA M r (σ (Equiv.swap 1 2 j))=_;rw[e];fin_cases j<;>rfl) rfl rfl rfl i
 norm_num[Fin.sum_univ_five] at c d;have f:a=12:=by linear_combination-(c+d)/2
 exact⟨f,by linear_combination-c/2+(a+9)*f⟩
lemma P7aHu {w:ℂ} (f:w^2+w+1=0) (σ:Equiv.Perm (Fin 5))
  {M:bI} {s a b:ℂ}
  (e:∀j r,aA M r (σ j)=P7kJ w (![0,0,0,0,s] j) (![1,-1,0,0,a] j) (![0,0,1,0,b] j) r)
  (g:G M (σ 1)=G M (σ 0)) (h:G M (σ 3)=G M (σ 2)):
  2*(-a^2)=s*(1-2*b)∧2*(1-b^2)=s*(-2*a):=by
 have c:=P7gW f σ e rfl rfl rfl g;have d:=P7gW (w:= -1-w) (by linear_combination f) (((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans σ)
  (M:=M) (S:= ![0,0,0,0,s]) (X:= ![1,0,0,0,b]) (Y:= ![0,0,1,-1,a])
  (fun j r=>by
    change aA M r (σ (((Equiv.swap 0 2).trans (Equiv.swap 1 3)) j))=_;rw[e,P7aEj];fin_cases j<;>rfl) rfl rfl rfl h
 norm_num[Fin.sum_univ_five] at c d;exact⟨by linear_combination c,by linear_combination d⟩
lemma P7aEk (d a b D A B:ℂ)
  (h:∀k:ℂ,2*(-(a+k*A)^2)=(d+k*D)*(1-2*(b+k*B))∧
    2*(1-(b+k*B)^2)=(d+k*D)*(-2*(a+k*A))):D =0∧A=0∧B=0:=by
 have f:A^2=D *B:=by linear_combination-((h 1).1+(h (-1)).1-2*(h 0).1)/4
 have g:B^2=D *A:=by linear_combination-((h 1).2+(h (-1)).2-2*(h 0).2)/4
 by_cases e:D =0
 ·simpa[e] using And.intro f g
 let k:= -d/D
 have c:d+k*D =0:=by dsimp[k];field_simp;ring
 have z:a+k*A=0:=by simpa[c] using(h k).1
 have l:D *(1-2*(b+k*B))=0:=by linear_combination-((h (k+1)).1-(h (k-1)).1)/2-4*A*z+2*B*c
 have m:=(mul_eq_zero.mp l).resolve_left e;have n:=(h k).2;rw[c,zero_mul] at n;exact(one_ne_zero (by linear_combination(2*n-(1+2*(b+k*B))*m)/3:(1:ℂ)=0)).elim
lemma P7aCt (a b c d:Bool):
  let v:Fin 5→Bool:= ![a,b,c,d,false]
  ∃
   τ:Equiv.Perm (Fin 5),τ 4=4∧v (τ 1)=v (τ 0)∧
   (v (τ 2)=v (τ 0)∨v (τ 2)=v (τ 3)):=by
 cases a<;>cases b<;>cases c<;>cases d<;>
  first
  | exact⟨1,by decide⟩
  | exact⟨Equiv.swap 2 3,by decide⟩
  | exact⟨Equiv.swap 1 3,by decide⟩
  | exact⟨Equiv.swap 0 3,by decide⟩
lemma P7dk (w a1 a2 a3 b1 b2 b3 c1 c2 c3:ℂ):P7dd (P7kJ w a1 a2 a3) (P7kJ w b1 b2 b3) (P7kJ w c1 c2 c3)=P7dP w a1 a2 a3 b1 b2 b3 c1 c2 c3:=by
 unfold P7dd P7dP;simp[P7kJ]<;>ring
/-- General G-difference: no Y = 0 / S 0 = S 1 assumptions (generalises P7gW). -/
lemma P7gV {w:ℂ} (σ:Equiv.Perm (Fin 5)) {M:bI} (S0 S1 S2 S3 S4 X0 X1 X2 X3 X4 Y0 Y1 Y2 Y3 Y4:ℂ)
  (x:∀j r,aA M r (σ j)=P7kJ w (![S0,S1,S2,S3,S4] j) (![X0,X1,X2,X3,X4] j) (![Y0,Y1,Y2,Y3,Y4] j) r)
  (o:G M (σ 1)=G M (σ 0)):
  P7dP w (S0-S1) (X0-X1) (Y0-Y1) (-(S0+S1+S2+S3+S4)/3+S2) (-(X0+X1+X2+X3+X4)/3+X2) (-(Y0+Y1+Y2+Y3+Y4)/3+Y2) (-(S0+S1+S2+S3+S4)/3+S3) (-(X0+X1+X2+X3+X4)/3+X3) (-(Y0+Y1+Y2+Y3+Y4)/3+Y3)
  +P7dP w (S0-S1) (X0-X1) (Y0-Y1) (-(S0+S1+S2+S3+S4)/3+S2) (-(X0+X1+X2+X3+X4)/3+X2) (-(Y0+Y1+Y2+Y3+Y4)/3+Y2) (-(S0+S1+S2+S3+S4)/3+S4) (-(X0+X1+X2+X3+X4)/3+X4) (-(Y0+Y1+Y2+Y3+Y4)/3+Y4)
  +P7dP w (S0-S1) (X0-X1) (Y0-Y1) (-(S0+S1+S2+S3+S4)/3+S3) (-(X0+X1+X2+X3+X4)/3+X3) (-(Y0+Y1+Y2+Y3+Y4)/3+Y3) (-(S0+S1+S2+S3+S4)/3+S4) (-(X0+X1+X2+X3+X4)/3+X4) (-(Y0+Y1+Y2+Y3+Y4)/3+Y4)=0:=by
 let N:=P7vF σ M
 have y (j:Fin 5) (r:Fin 3):aA N r j=P7kJ w (![S0,S1,S2,S3,S4] j) (![X0,X1,X2,X3,X4] j) (![Y0,Y1,Y2,Y3,Y4] j) r:=by rw[P7vC,x]
 have d (j:Fin 5):(fun r=>N (r,j))=P7kJ w (-(S0+S1+S2+S3+S4)/3+![S0,S1,S2,S3,S4] j) (-(X0+X1+X2+X3+X4)/3+![X0,X1,X2,X3,X4] j) (-(Y0+Y1+Y2+Y3+Y4)/3+![Y0,Y1,Y2,Y3,Y4] j):=by
  funext r;rw[cQ N r j];simp only[y,Fin.sum_univ_five];fin_cases r<;>simp[P7kJ]<;>ring
 have sub:(fun r=>N (r,0))-(fun r=>N (r,1))=P7kJ w (S0-S1) (X0-X1) (Y0-Y1):=by rw[d,d];funext r;fin_cases r<;>simp[P7kJ]<;>ring
 have f:let c (j:Fin 5) (r:Fin 3):=N (r,j)
  G N 1-G N 0=P7dd (c 0-c 1) (c 2) (c 3)+P7dd (c 0-c 1) (c 2) (c 4)+P7dd (c 0-c 1) (c 3) (c 4):=by simp[P7dd,G,cJ,Fin.sum_univ_five];ring
 have l:G N 1-G N 0=0:=by simp[N,P7aEi,o]
 dsimp only at f;rw[l,sub,d 2,d 3,d 4,P7dk,P7dk,P7dk] at f;rw[show (![S0,S1,S2,S3,S4]:Fin 5→ℂ) 2=S2 from rfl] at f;rw[show (![S0,S1,S2,S3,S4]:Fin 5→ℂ) 3=S3 from rfl] at f;rw[show (![S0,S1,S2,S3,S4]:Fin 5→ℂ) 4=S4 from rfl] at f;rw[show (![X0,X1,X2,X3,X4]:Fin 5→ℂ) 2=X2 from rfl] at f;rw[show (![X0,X1,X2,X3,X4]:Fin 5→ℂ) 3=X3 from rfl] at f;rw[show (![X0,X1,X2,X3,X4]:Fin 5→ℂ) 4=X4 from rfl] at f;rw[show (![Y0,Y1,Y2,Y3,Y4]:Fin 5→ℂ) 2=Y2 from rfl] at f;rw[show (![Y0,Y1,Y2,Y3,Y4]:Fin 5→ℂ) 3=Y3 from rfl] at f;rw[show (![Y0,Y1,Y2,Y3,Y4]:Fin 5→ℂ) 4=Y4 from rfl] at f;linear_combination-f
lemma K1kJ (w c s p q:ℂ) (n:Fin 3):c+P7kJ w s p q n=P7kJ w (c+s) p q n:=by
 fin_cases n<;>simp[P7kJ]<;>ring
end Ac.Af
end PEqualNP.Outside.L_gct_215
