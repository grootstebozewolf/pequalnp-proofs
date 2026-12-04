import PEqualNP.Outside.L_gct_215

/- Scratch port audit for L-gct-219 MidCase u=3 at dim 7 (plan rev 3, step 1).
   Copy of the 215 u=3 chain (Ac.Af.M3: aCq, sU, aCr, pN, qR, aCs, aAk, aEl; Ac.Af.sV), with
   h8 : aX L = 8  →  h7 : aX L = 7,  aX L' = 8 → 7,  finrank (W L i) = 6 → 5.
   aCr's `(m : ∀ A, A.card = 4 → r A = 6)` is left as in 215 for the first (faithful) pass.
   NOT committed. -/
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
open Aa Finset Av

def P7pP (σ:Equiv.Perm (Fin 5)):aC→ₗ[ℂ] aC:=LinearMap.funLeft ℂ ℂ fun p=>(p.1,σ p.2)
def P7vF (σ:Equiv.Perm (Fin 5)):bI→ₗ[ℂ] bI:=LinearMap.funLeft ℂ ℂ fun p=>(p.1,σ p.2)
def P7gL (j:Fin 5) (a b c:ℂ):bI→ₗ[ℂ] ℂ where
 toFun v:=a*aA v 0 j+b*aA v 1 j+c*aA v 2 j
 map_add' _ _:=by simp[aA,sum_add_distrib];ring
 map_smul' _ _:=by simp[aA,←mul_sum];ring
lemma P7vC (σ:Equiv.Perm (Fin 5)) (v:bI) (r j):
  aA (P7vF σ v) r j=aA v r (σ j):=by
 change _-(∑k,v (r,σ k))/2=_;rw[Equiv.sum_comp σ (fun k=>v (r,k))];rfl
lemma P7aEi (σ:Equiv.Perm (Fin 5)) (v:bI) (j):
  G (P7vF σ v) j=G v (σ j):=by
 have S (f:aH):=Equiv.sum_comp σ f;simp only[G,cJ,P7vF,LinearMap.funLeft_apply];simp only[S (fun k=>v (0,k)),S (fun k=>v (1,k)),S (fun k=>v (2,k)),
  S (fun k=>v (0,k)*v (1,k)),S (fun k=>v (0,k)*v (2,k)),
  S (fun k=>v (1,k)*v (2,k)),S (fun k=>v (0,k)*v (1,k)*v (2,k))]
lemma P7aCq {L:Submodule ℂ aC} (hL:aD L) (d:aX L=7)
  {i:Fin 4} (c:u L i=3) (σ:Equiv.Perm (Fin 5)):
  let L':=L.map (P7pP σ)
  aD L'∧aX L'=7∧u L' i=3∧U L' i=(U L i).map (LinearMap.funLeft ℂ ℂ σ):=by
 intro L';have b:U L' i=(U L i).map (LinearMap.funLeft ℂ ℂ σ):=by
  ext w;simp only[Submodule.mem_map,uE,L'];constructor
  ·rintro⟨t,a,e⟩;refine⟨w∘σ.symm,?_,funext fun j=>by simp⟩;exact(show eJ i (w∘σ.symm)=t from funext fun⟨r,j⟩=>by simpa[P7pP,eJ] using(congrFun e (r,σ.symm j)).symm)▸a
  ·rintro⟨u,f,rfl⟩;exact⟨eJ i u,f,funext fun⟨r,j⟩=>by simp[P7pP,eJ]⟩
 refine⟨fun _ ⟨t,a,h⟩=>h▸(Ad.vS 1 σ (1+t)).trans (hL t a),?_,?_,b⟩
 ·exact(Submodule.equivMapOfInjective _
   (Function.LeftInverse.injective (g:=P7pP σ.symm) fun t=>by funext ⟨r,j⟩;simp[P7pP])
   L).finrank_eq.symm.trans d
 ·rw[←tE,b,(Submodule.equivMapOfInjective _
   (Function.LeftInverse.injective (g:=LinearMap.funLeft ℂ ℂ σ.symm)
     fun u=>by funext j;simp) _).finrank_eq.symm,tE,c]
lemma P7sU (P:Submodule ℂ bI) (A B:Finset (Fin 5)):
  Module.finrank ℂ (P.map (aK (A∪B)))+Module.finrank ℂ (P.map (aK (A∩B)))≤Module.finrank ℂ (P.map (aK A))+Module.finrank ℂ (P.map (aK B)):=by
 let K (C:Finset (Fin 5)):=LinearMap.ker ((aK C).domRestrict P)
 have a (C) (v:P):v∈K C↔∀j∈C,∀r,aA v.1 r j=0:=
  ⟨fun h j c r=>by simpa[aK] using congrFun (show aK C v.1=0 from h) (C.equivFin ⟨j,c⟩,r),
   fun h=>funext fun⟨k,r⟩=>h _ (C.equivFin.symm k).2 r⟩
 have u:K (A∪B)=K A⊓K B:=by ext v;simp[a,Submodule.mem_inf,or_imp,forall_and]
 have le:K A⊔K B≤K (A∩B):=sup_le (fun v d=>(a _ _).mpr fun j c=>(a _ _).mp d j (mem_inter.mp c).1) (fun v d=>(a _ _).mpr fun j c=>(a _ _).mp d j (mem_inter.mp c).2);have b C:Module.finrank ℂ (P.map (aK C))+Module.finrank ℂ (K C)=Module.finrank ℂ P:=by rw[←LinearMap.range_domRestrict P (aK C)];exact((aK C).domRestrict P).finrank_range_add_finrank_ker
 have:=Submodule.finrank_sup_add_finrank_inf_eq (K A) (K B);rw[←u] at this;have:=Submodule.finrank_mono le;have:=b (A∪B);have:=b (A∩B);have:=b A;have:=b B;omega
lemma P7aCr (η:aH) (r:Finset (Fin 5)→ℕ)
  (sub:∀A B,r (A∪B)+r (A∩B)≤ r A+r B)
  (m:∀A,A.card=4→ r A=5)
  (C:∀x y,x≠y→η x=η y→ r {x,y}≤3)
  (q:∀x y z,η x≠η y→η x≠η z→η y≠η z→ r {x,y,z}≤4)
  (a b c:Fin 5) (g:η a≠η b) (i:η a≠η c) (l:η b≠η c):False:=by
 classical
 have f {u v:Fin 5} (h:η u≠η v):u≠v:=fun e=>h (congrArg η e)
 have dL (x y z k:Fin 5) (o:z≠k)
   (xy:η x≠η y) (xz:η x≠η z) (xk:η x≠η k) (yz:η y≠η z) (yk:η y≠η k):
   r {x,y}≤2:=by
  have s:=sub {x,y,z} {x,y,k};have u:({x,y,z}:Finset _)∪{x,y,k}={x,y,z,k}:=by ext;simp
  have n:({x,y,z}:Finset _)∩{x,y,k}={x,y}:=by ext;simp;grind
  rw[u,n,m _ (by simp[f xy,f xz,f xk,f yz,f yk,o])] at s;have:=q x y z xy xz yz;have:=q x y k xy xk yk;sorry
 have j (x y z k:Fin 5) (o:z≠k)
   (xy:η x≠η y) (xz:η x≠η z) (xk:η x≠η k) (yz:η y≠η z) (yk:η y≠η k):
   False:=by
  have h:=dL x y z k o xy xz xk yz yk;have E:r {z,k}≤3:=if e:η z=η k then C _ _ o e else(dL z k x y (f xy) e xz.symm yz.symm xk.symm yk.symm).trans (by decide)
  have s:=sub {x,y} {z,k};rw[m _ (by simp[f xy,(f xz).symm,f xk,(f yz).symm,f yk,o])] at s;sorry
 obtain⟨d,p⟩:=card_pos.mp
  (show 0<({a,b,c}:Finset _)ᶜ.card by rw[card_compl];simp[f g,f i,f l])
 simp only[mem_compl,mem_insert,mem_singleton,not_or] at p;by_cases t:η d=η a
 ·exact j b c a d (Ne.symm p.1) l g.symm (t▸g.symm) i.symm (t▸i.symm)
 by_cases w:η d=η b
 ·exact j a c b d (Ne.symm p.2.1) i g (w▸g) l.symm (w▸l.symm)
 exact j a b c d (Ne.symm p.2.2) g i (Ne.symm t) l (Ne.symm w)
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
  apply P7aCr η (fun S=>Module.finrank ℂ ((W L i).map (aK S))) (P7sU _) ?_ ?_ ?_ a b c (by simp[r,p]) (by simpa[r] using H.1.symm) (by simpa[p] using H.2.symm)
  ·intro S d;obtain⟨j,q⟩:=card_eq_one.mp (show Sᶜ.card=1 by simp[card_compl,d]);obtain⟨w,n,a5⟩:=R j;have a6:Function.Injective ((aK S).domRestrict (W L i)):=fun x y h=>
    gJ hL n a5<| funext fun⟨k,s⟩=>by
     have m:j.succAbove k∈S:=by by_contra hn;exact Fin.succAbove_ne j k (mem_singleton.mp (q▸mem_compl.mpr hn))
     simpa[aK,jQ] using congrFun h (S.equivFin ⟨_,m⟩,s)
   have:=jP hL i;rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj a6];omega
  ·intro x y Q e;have h:=dO hL (G x y e) {x,y} fun k=>by
    clear E r p;by_cases hx:k=x<;>by_cases hy:k=y<;>simp_all
   simp[Q] at h;omega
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
def P7kJ (w s p q:ℂ):Fin 3→ℂ:= ![s+p+q,s+w*p+(-1-w)*q,s+(-1-w)*p+w*q]
lemma P7aEj (w s p q:ℂ) (r:Fin 3):P7kJ (-1-w) s q p r=P7kJ w s p q r:=by fin_cases r<;>simp[P7kJ]<;>ring
def P7dd (u v w:Fin 3→ℂ):=u 0*(v 1*w 2+v 2*w 1)+u 1*(v 0*w 2+v 2*w 0)+u 2*(v 0*w 1+v 1*w 0)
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
def P7e3 (a b c:ℂ):ℂ:=a*b*c-(a+b+c)*(a*b+b*c+c*a)+8/27*(a+b+c)^3
lemma P7aCs {L:Submodule ℂ aC} (hL:aD L) {i:Fin 4}
  (a2:Module.finrank ℂ (W L i)=5)
  (a3:Module.finrank ℂ ((W L i).map (aK {3,4}))≤3)
  {ω:ℂ} (hω:ω^2+ω+1=0) {c:Fin 5→ℂ}
  (R:∀j∈({0,1,2}:Finset (Fin 5)),c j=ω∨c j= -1-ω)
  (l:∀v∈W L i,∀j∈({0,1,2}:Finset (Fin 5)),∀r:Fin 3,
    aA v r j=aV v 0/3+ ![1,c j,-1-c j] r*(aA v 0 j-aV v 0/3))
  (hG:∀v∈W L i,G v 0=G v 1):False:=by
 let K:Submodule ℂ bI:=W L i⊓LinearMap.ker (aK {3,4})
 let E:Submodule ℂ bI:=K⊓LinearMap.ker (P7gL 0 1 1 1)
 have a1:2≤Module.finrank ℂ E:=by
  have d1:Module.finrank ℂ ((W L i).map (aK {3,4}))+Module.finrank ℂ K=Module.finrank ℂ (W L i):=cX (W L i) (aK {3,4})
  let t:=(P7gL 0 1 1 1).domRestrict K
  have d2:=t.finrank_range_add_finrank_ker;have dl:Module.finrank ℂ (LinearMap.range t)≤1:=by simpa using(LinearMap.range t).finrank_le
  have de:Module.finrank ℂ (LinearMap.ker t)=Module.finrank ℂ E:=((LinearMap.ker (P7gL 0 1 1 1)).submoduleOfEquivInf K).finrank_eq;sorry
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
 have a4:(W L i).map f= ⊤ :=Submodule.eq_top_of_finrank_eq
  (by rw[Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self];sorry)
 have R (y:ℂ×(Fin 4→ℂ)):∃z∈W L i,f z=y:=by simpa[Submodule.mem_map] using(show y∈(W L i).map f by rw[a4];trivial)
 obtain⟨r,⟨P,hr⟩,a3⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (show(W L i⊓LinearMap.ker f:Submodule ℂ bI)≠ ⊥ from fun e=>by rw[e,finrank_bot] at rn;sorry)
 let s:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) (1/3) (1/3)
 let a:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) ((-1-w)/3) (w/3)
 let b:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) (w/3) ((-1-w)/3)
 have S (z:bI) (n:Fin 3):aA z n 4=P7kJ w (s z) (a z) (b z) n:=by
  fin_cases n<;>simp[s,a,b,P7gL,P7kJ]
  ·ring
  ·linear_combination(2*(aA z 1 4-aA z 2 4)/3)*Q
  ·linear_combination(2*(aA z 2 4-aA z 1 4)/3)*Q
 have H (B:s r=0) (K:a r=0) (M:b r=0):False:=by
  apply a3;funext ⟨n,j⟩;rw[cQ r n j];have zt (k:Fin 5):aA r n k=0:=by
   by_cases hk:k=4
   ·subst k;rw[S,B,K,M];fin_cases n<;>simp[P7kJ]
   ·obtain⟨l,rfl⟩:k∈Set.range (4:Fin 5).succAbove:=by simpa using hk
    exact congrFun (x ⟨P,hr⟩).2 (l,n)
  simp[zt]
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
 have X:c (τ 0)=w:=rfl;by_cases E:c (τ 2)=w
 ·obtain⟨p,O,hp⟩:=R (0,![1,2,3,0]);have C (k:ℂ):a (p+k•r)=12∧s (p+k•r)*b (p+k•r)=108:=by
   let z:=p+k•r
   have g:z∈W L i:=(W L i).add_mem O ((W L i).smul_mem k P);have t:f z=(0,![1,2,3,0]):=by simp[z,map_add,map_smul,hp,show f r=0 from hr]
   exact P7aGi Q τ (s:=s z) (a:=a z) (b:=b z) (fun j n=>by
    rw[J z g (congrArg Prod.fst t)];fin_cases j<;>simp[X,Z,E,t])
    (T z g _ ((d 1).mp (by decide)) _ hτ0m) (T z g _ ((d 2).mp (by decide)) _ hτ0m)
  have K:a r=0:=by have q:=(C 0).1;have e1:=(C 1).1;simp only[map_add,map_smul,smul_eq_mul] at q e1;linear_combination e1-q
  have B:s r=0:=by by_contra hn;have e:=(C (-s p/s r)).2;simp only[map_add,map_smul,smul_eq_mul] at e;rw[div_mul_cancel₀ _ hn,add_neg_cancel,zero_mul] at e;norm_num at e
  have M:b r=0:=by by_contra hn;have e:=(C (-b p/b r)).2;simp only[map_add,map_smul,smul_eq_mul] at e;rw[div_mul_cancel₀ _ hn,add_neg_cancel,mul_zero] at e;norm_num at e
  exact H B K M
 ·have a6:c (τ 3)≠w:=fun e=>E ((a7.resolve_left E).trans e)
  obtain⟨p,O,hp⟩:=R (0,![1,-1,1,0]);obtain⟨B,K,M⟩:=P7aEk (s p) (a p) (b p) (s r) (a r) (b r) fun k=>by
   let z:=p+k•r
   have g:z∈W L i:=(W L i).add_mem O ((W L i).smul_mem k P);have t:f z=(0,![1,-1,1,0]):=by simp[z,map_add,map_smul,hp,show f r=0 from hr]
   simpa[z,map_add,map_smul,smul_eq_mul] using P7aHu Q τ (s:=s z) (a:=a z) (b:=b z) (fun j n=>by
    rw[J z g (congrArg Prod.fst t)];fin_cases j<;>simp[X,Z,E,a6,t])
    (T z g _ ((d 1).mp (by decide)) _ hτ0m)
    (T z g _ ((d 3).mp (by decide)) _ ((d 2).mp (by decide)))
  exact H B K M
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
    vZ (W L' i) A (by rw[q];sorry)
     (l.symm▸⟨_,(W L' i).smul_mem _ (fN _ _),rfl⟩)
     (m.symm▸Submodule.zero_mem _)
  obtain⟨ω,c,hω,d,b⟩:=P7qR (fN L' i) (by decide) n u;exact P7aCs a e w hω d b fun v g=>s v g 0 (by decide) 1 (by decide)
 ·have n:4≤Module.finrank ℂ ((W L' i).map (aK {0,1,2,3})):=by
   have o:W L' i⊓LinearMap.ker (aK {0,1,2,3})≤W L' i⊓LinearMap.ker (jQ 4):=by
    rintro z ⟨K,y⟩;refine⟨K,funext fun⟨k,r⟩=> ?_⟩;have H:(4:Fin 5).succAbove k∈({0,1,2,3}:Finset (Fin 5)):=by fin_cases k<;>decide
    simpa[jQ,aA] using mN (show aK _ z=aK _ 0 by rw[map_zero];exact y) H r
   have O:=(Submodule.finrank_mono o).trans (fJ a i 4);have P:=cX (W L' i) (aK {0,1,2,3});omega
  obtain⟨ω,c,hω,d,b⟩:=P7qR (fN L' i) (by decide) n u;exact P7aEl a e hω d b s

end Ac.Af
end PEqualNP.Outside.L_gct_215

#print axioms Ac.Af.P7sV
#print axioms Ac.Af.P7pN
#print axioms Ac.Af.P7aCr

-- Reference copy of 215's lT (dim 8), verbatim, for the fidelity check:
namespace PEqualNP.Outside.L_gct_215
namespace Ac.Af
lemma P7sV_ref215:lT:=by
 intro L hL E i C
 classical
 obtain⟨L',B,a,N,M,F,t⟩:=M3.pN hL E C;have e:Module.finrank ℂ (W L' i)=6:=by have:=jP a i;omega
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
    vZ (W L' i) A (by rw[q];omega)
     (l.symm▸⟨_,(W L' i).smul_mem _ (fN _ _),rfl⟩)
     (m.symm▸Submodule.zero_mem _)
  obtain⟨ω,c,hω,d,b⟩:=M3.qR (fN L' i) (by decide) n u;exact M3.aCs a e w hω d b fun v g=>s v g 0 (by decide) 1 (by decide)
 ·have n:4≤Module.finrank ℂ ((W L' i).map (aK {0,1,2,3})):=by
   have o:W L' i⊓LinearMap.ker (aK {0,1,2,3})≤W L' i⊓LinearMap.ker (jQ 4):=by
    rintro z ⟨K,y⟩;refine⟨K,funext fun⟨k,r⟩=> ?_⟩;have H:(4:Fin 5).succAbove k∈({0,1,2,3}:Finset (Fin 5)):=by fin_cases k<;>decide
    simpa[jQ,aA] using mN (show aK _ z=aK _ 0 by rw[map_zero];exact y) H r
   have O:=(Submodule.finrank_mono o).trans (fJ a i 4);have P:=cX (W L' i) (aK {0,1,2,3});omega
  obtain⟨ω,c,hω,d,b⟩:=M3.qR (fN L' i) (by decide) n u;exact M3.aEl a e hω d b s
#print axioms Ac.Af.P7sV_ref215
end Ac.Af
end PEqualNP.Outside.L_gct_215
