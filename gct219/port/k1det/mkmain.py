"""Deterministic generator: m7/Port7m_k1.lean (green: imports K1Cores) and m7/Port7m_k1red.lean (red: K1Defs + sorry core stubs)."""
import sys, re
sys.argv += []
exec(open('mkk1.py').read().split('# choose certificates')[0])
BASE = '../m7/Port7m_green.lean'
src = open(BASE).read().split('\n')
i0 = next(i for i, l in enumerate(src) if l.startswith(' ·-- kernel 1 (a4 sorry stays)'))
i1 = next(i for i, l in enumerate(src) if l.startswith('lemma P7aEl'))
assert src[i0-1].strip() != '' and i0 < i1
YS = [f'Y{i}{k}' for i in range(3) for k in range(4)]
def pblock(pat, ind, hy_names):
    S, X, Y = args(pat)
    sp_ = ' '.join(S + X + Y)
    def perm(k):
        p = PERM[k]; return ' '.join([S[j] for j in p] + [X[j] for j in p] + [Y[j] for j in p])
    vec = lambda V: '![' + ','.join(V) + ']'
    hyps_simp = ','.join(hy_names)
    o = []
    o.append(f'have HP:K1HP_{pat} {HPARGS}:=by')
    o.append(f' intro la t0 t1 t2 mu')
    o.append(f' have e:∀j n,aA (la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r\')) n (τ j)=P7kJ w ({vec(S)} j) ({vec(X)} j) ({vec(Y)} j) n:=fun j n=>by')
    o.append(f'  rw[k1aA,J _ (gv t0 t1 t2 mu) (congrArg Prod.fst (hfv t0 t1 t2 mu)),K1kJ];fin_cases j<;>simp[X,Z,{hyps_simp},hfv,hs,ha,hb]')
    o.append(f' refine⟨?_,?_,?_⟩')
    o.append(f' ·exact P7gV τ {perm(1)} e (T _ (gmem la t0 t1 t2 mu) _ ((d 1).mp (by decide)) _ hτ0m)')
    for k, sw in ((2, '1 2'), (3, '1 3')):
        o.append(f' ·exact P7gV ((Equiv.swap {sw}).trans τ) {perm(k)} (fun j r=>by change aA _ r (τ (Equiv.swap {sw} j))=_;rw[e];fin_cases j<;>rfl) (T _ (gmem la t0 t1 t2 mu) _ ((d {k}).mp (by decide)) _ hτ0m)')
    o.append('rcases hn with hn1|⟨hn1,hn2⟩|⟨hn1,hn2,hn3⟩<;>rcases hm4 m with rfl|rfl|rfl|rfl')
    for n, rh in ((1, 'hn1'), (0, 'hn1 hn2'), (2, 'hn1 hn2 hn3')):
        for m in range(4):
            ch = ' '.join(f'(by rw[←e{h.split("=")[0]}];simp[yv,k1fr])' for h in hyps(m, n) if h.startswith('Y'))
            o.append(f'·exact K1C_{pat}_{m}{n} Q HP {ch} {rh}')
    return [ind + l for l in o]
K = []
K.append(' ·-- kernel 1: W.map f is a hyperplane (no a4); chart proof, certificate cores in K1Cores (k1/olean)')
K.append('''  obtain⟨r,⟨P,hr⟩,a3⟩:=Submodule.exists_mem_ne_zero_of_ne_bot K0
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
  obtain⟨z0,O0,h0⟩:=mem _ (hy 0);obtain⟨z1,O1,h1⟩:=mem _ (hy 1);obtain⟨z2,O2,h2⟩:=mem _ (hy 2)''')
for v in 'sab':
    for i in range(3):
        K.append(f'  obtain⟨{v}x{i},e{v}{i}⟩:∃x,{v} z{i}=x:=⟨_,rfl⟩')
for y in YS:
    K.append(f'  obtain⟨{y},e{y}⟩:∃x,yv {y[1]} {y[2]}=x:=⟨_,rfl⟩')
K.append('  have hm4:∀k:Fin 4,k=0∨k=1∨k=2∨k=3:=by decide')
K.append("  have fin (r':bI) (P':r'∈W L i) (hr':f r'=0) (sr ar br:ℂ) (esr:s r'=sr) (ear:a r'=ar) (ebr:b r'=br) (hn:ar=1∨(ar=0∧sr=1)∨(ar=0∧sr=0∧br=1)):False:=by")
vec = '![' + ','.join(f't0*Y0{k}+t1*Y1{k}+t2*Y2{k}' for k in range(4)) + ']'
K.append(f"   have hfv (t0 t1 t2 mu:ℂ):f (t0•z0+t1•z1+t2•z2+mu•r')=(0,{vec}):=by")
K.append(f"    rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,hr'];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp[{','.join('←e'+y for y in YS)}])")
K.append("   have gv (t0 t1 t2 mu:ℂ):t0•z0+t1•z1+t2•z2+mu•r'∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem mu P')")
K.append("   have gmem (la t0 t1 t2 mu:ℂ):la•(1:bI)+(t0•z0+t1•z1+t2•z2+mu•r')∈W L i:=(W L i).add_mem ((W L i).smul_mem la one) (gv t0 t1 t2 mu)")
for v, r in (('s', 'sr'), ('a', 'ar'), ('b', 'br')):
    K.append(f"   have h{v} (t0 t1 t2 mu:ℂ):{v} (t0•z0+t1•z1+t2•z2+mu•r')=t0*{v}x0+t1*{v}x1+t2*{v}x2+mu*{r}:=by simp only[map_add,map_smul,smul_eq_mul,e{v}0,e{v}1,e{v}2,e{v}r]")
K.append('   by_cases E:c (τ 2)=w')
K.append('   ·by_cases E3:c (τ 3)=w')
K.append('    ·' + pblock('P1', '     ', ['E', 'E3'])[0][5:]); K += pblock('P1', '     ', ['E', 'E3'])[1:]
K.append('    ·' + pblock('P2', '     ', ['E', 'E3'])[0][5:]); K += pblock('P2', '     ', ['E', 'E3'])[1:]
K.append('   ·have a6:c (τ 3)≠w:=fun e=>E ((a7.resolve_left E).trans e)')
K += pblock('P3', '    ', ['E', 'a6'])
K.append('''  by_cases ha0:a r=0
  ·by_cases hs0:s r=0
   ·have hb0:b r≠0:=fun e=>H hs0 ha0 e
    exact fin ((b r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inr (Or.inr ⟨by simp[ha0],by simp[hs0],by simp[hb0]⟩))
   ·exact fin ((s r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inr (Or.inl ⟨by simp[ha0],by simp[hs0]⟩))
  ·exact fin ((a r)⁻¹•r) ((W L i).smul_mem _ P) (by rw[map_smul,hr,smul_zero]) _ _ _ rfl rfl rfl (Or.inl (by simp[ha0]))''')
body = src[:i0] + '\n'.join(K).split('\n') + src[i1:]
txt = '\n'.join(body)
txt = txt.replace('set_option maxHeartbeats 1000000 in\nlemma P7aAk ', 'lemma K1kJ (w c s p q:ℂ) (n:Fin 3):c+P7kJ w s p q n=P7kJ w (c+s) p q n:=by\n fin_cases n<;>simp[P7kJ]<;>ring\nset_option maxHeartbeats 1000000 in\nlemma P7aAk ')
txt = txt.replace('set_option maxHeartbeats 1000000 in\nlemma P7aAk ', 'set_option maxHeartbeats 8000000 in\nlemma P7aAk ')
green = txt.replace('import SubCores\n', 'import SubCores\nimport K1Cores\n', 1)
assert green != txt
open('../k1det_m7/Port7m_k1.lean', 'w').write(green)
# red: stubs with sorry, inserted before P7aAk
stubs = []
for pat in PATS:
    for m in range(4):
        for n in range(3):
            hb = ' '.join(f'(c{i}:{h})' for i, h in enumerate(hyps(m, n)))
            stubs.append(f'lemma K1C_{pat}_{m}{n} {VB} (Q:w^2+w+1=0) (HP:K1HP_{pat} {HPARGS}) {hb}:False:=by sorry')
red = txt.replace('import SubCores\n', 'import SubCores\nimport K1Defs\n', 1)
red = red.replace('set_option maxHeartbeats 8000000 in\nlemma P7aAk ', '\n'.join(stubs) + '\nset_option maxHeartbeats 8000000 in\nlemma P7aAk ', 1)
open('../k1det_m7/Port7m_k1red.lean', 'w').write(red)
print('written', len(green.split(chr(10))), len(red.split(chr(10))))
