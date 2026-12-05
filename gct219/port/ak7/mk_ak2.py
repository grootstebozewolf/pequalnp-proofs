import sympy as sp, json, re
src = open('../wire/Port7w.lean').read()
w = sp.Symbol('w'); a = sp.symbols('a1 a2 a3'); b = sp.symbols('b1 b2 b3'); c = sp.symbols('c1 c2 c3')
kJ = lambda S, X, Y: [S+X+Y, S+w*X+(-1-w)*Y, S+(-1-w)*X+w*Y]
dd = lambda u, v, x: u[0]*(v[1]*x[2]+v[2]*x[1]) + u[1]*(v[0]*x[2]+v[2]*x[0]) + u[2]*(v[0]*x[1]+v[1]*x[0])
L = lambda e: str(e).replace('**', '^')
dP = sp.expand(dd(kJ(*a), kJ(*b), kJ(*c)))
pre = f'''def P7dP (w a1 a2 a3 b1 b2 b3 c1 c2 c3:ℂ):ℂ:={L(dP)}
lemma P7dk (w a1 a2 a3 b1 b2 b3 c1 c2 c3:ℂ):P7dd (P7kJ w a1 a2 a3) (P7kJ w b1 b2 b3) (P7kJ w c1 c2 c3)=P7dP w a1 a2 a3 b1 b2 b3 c1 c2 c3:=by
 unfold P7dd P7dP;simp[P7kJ]<;>ring
/-- General G-difference: no Y = 0 / S 0 = S 1 assumptions (generalises P7gW). -/
lemma P7gV {{w:ℂ}} (σ:Equiv.Perm (Fin 5)) {{M:bI}} (S0 S1 S2 S3 S4 X0 X1 X2 X3 X4 Y0 Y1 Y2 Y3 Y4:ℂ)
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
'''
cert = json.load(open('ak0pt2.json'))
V = '(t0•z0+t1•z1+t2•z2+t3•z3)'
SV, AV, BV = f's {V}', f'a {V}', f'b {V}'
SL, AL, BL = '(t0*sx0+t1*sx1+t2*sx2+t3*sx3)', '(t0*ax0+t1*ax1+t2*ax2+t3*ax3)', '(t0*bx0+t1*bx1+t2*bx2+t3*bx3)'
def concl(Sx, Xx, Yx):
    g = f"(-({'+'.join(Sx)})/3+"; h = f"(-({'+'.join(Xx)})/3+"; i = f"(-({'+'.join(Yx)})/3+"
    d0 = f'({Sx[0]}-{Sx[1]}) ({Xx[0]}-{Xx[1]}) ({Yx[0]}-{Yx[1]})'
    col = lambda j: f'{g}{Sx[j]}) {h}{Xx[j]}) {i}{Yx[j]})'
    return f'P7dP w {d0} {col(2)} {col(3)}+P7dP w {d0} {col(2)} {col(4)}+P7dP w {d0} {col(3)} {col(4)}=0'
CORES = []
exec(open('ak0pt.py').read().split('pts = []')[0].replace('def perm(k)', 'def _perm(k)').replace('def eq(', 'def eqP(').replace('p = perm(k)', 'p = _perm(k)'))
def perm(k): return [{1: k, k: 1}.get(j, j) for j in range(5)]
pats = {'P1': 'wwww', 'P2': 'wwwW', 'P3': 'wwWW'}
simps = {'P1': 'X,Z,E,E3,hf', 'P2': 'X,Z,E,E3,hf', 'P3': 'X,Z,E,a6,hf'}
symmap = {**{f'sg{k}': f'sx{k}' for k in range(4)}, **{f'al{k}': f'ax{k}' for k in range(4)}, **{f'be{k}': f'bx{k}' for k in range(4)}}
def lean_poly(s):
    e = sp.sympify(s); e = e.xreplace({sp.Symbol(k): sp.Symbol(v) for k, v in symmap.items()})
    return '(' + L(e) + ')'
def block(name, ind):
    pat = pats[name]
    S = ['0', '0', '0', '0', SV]; X = [f't{j}' if pat[j] == 'w' else '0' for j in range(4)] + [AV]; Y = ['0' if pat[j] == 'w' else f't{j}' for j in range(4)] + [BV]
    Sl = S[:4] + [SL]; Xl = X[:4] + [AL]; Yl = Y[:4] + [BL]
    cs = []
    for k in (1, 2, 3):
        p = perm(k); cs.append(concl([Sl[p[j]] for j in range(5)], [Xl[p[j]] for j in range(5)], [Yl[p[j]] for j in range(5)]))
    o = []
    o.append(f'have HP (t0 t1 t2 t3:ℂ):({cs[0]})∧({cs[1]})∧({cs[2]}):=by')
    o.append(f' have g:{V}∈W L i:=(W L i).add_mem ((W L i).add_mem ((W L i).add_mem ((W L i).smul_mem t0 O0) ((W L i).smul_mem t1 O1)) ((W L i).smul_mem t2 O2)) ((W L i).smul_mem t3 O3)')
    o.append(f' have hf:f {V}=(0,![t0,t1,t2,t3]):=by rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h0,h1,h2,h3];exact Prod.ext (by simp) (funext fun k=>by fin_cases k<;>simp)')
    o.append(f' have hs:{SV}={SL}:=by simp only[map_add,map_smul,smul_eq_mul,es0,es1,es2,es3]')
    o.append(f' have ha:{AV}={AL}:=by simp only[map_add,map_smul,smul_eq_mul,ea0,ea1,ea2,ea3]')
    o.append(f' have hb:{BV}={BL}:=by simp only[map_add,map_smul,smul_eq_mul,eb0,eb1,eb2,eb3]')
    o.append(f" have e:∀j r,aA {V} r (τ j)=P7kJ w (![{','.join(S)}] j) (![{','.join(X)}] j) (![{','.join(Y)}] j) r:=fun j r=>by rw[J _ g (congrArg Prod.fst hf)];fin_cases j<;>simp[{simps[name]}]")
    o.append(' refine⟨?_,?_,?_⟩')
    for k in (1, 2, 3):
        p = perm(k)
        args = ' '.join(f'({S[p[j]]})' for j in range(5)) + ' ' + ' '.join(f'({X[p[j]]})' for j in range(5)) + ' ' + ' '.join(f'({Y[p[j]]})' for j in range(5))
        if k == 1:
            o.append(f' ·have c:=P7gV τ {args} e (T _ g _ ((d 1).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c')
        else:
            o.append(f' ·have c:=P7gV ((Equiv.swap 1 {k}).trans τ) {args} (fun j r=>by change aA {V} r (τ (Equiv.swap 1 {k} j))=_;rw[e];fin_cases j<;>rfl) (T _ g _ ((d {k}).mp (by decide)) _ hτ0m);rw[hs,ha,hb] at c;first|exact c|linear_combination c')
    o.append(f'exact P7akC{name[1]} Q HP')
    core = []
    U = ' '.join(f'{p}x{k}' for p in 'sab' for k in range(4))
    js = []; acc = 0
    for n_, (k, pt, cof) in enumerate(cert[name]['pts']):
        sel = {1: '.1', 2: '.2.1', 3: '.2.2'}[k]
        ex = sp.expand(eqP(pats[name], pt, k))
        acc += sp.sympify(cof)*ex
        if ex == 0: continue
        hyp = cs[k-1]
        for tv, val in zip(('t0','t1','t2','t3'), pt): hyp = re.sub(r'\b'+tv+r'\b', f'({val})', hyp)
        core.append(f'lemma P7akC{name[1]}i{n_} {{w {U}:ℂ}} (h:{hyp}):({lean_poly(str(ex))}:ℂ)=0:=by')
        core.append(f' unfold P7dP at h;linear_combination h')
        js.append((n_, f'j{n_}', cof, sel, pt))
    w_ = sp.Symbol('w')
    chk = sp.expand(acc + sp.sympify(cert[name]['cofB'])*(w_**2+w_+1) - 1)
    assert chk == 0, (name, chk)
    core.append('set_option maxHeartbeats 1000000 in')
    core.append(f'lemma P7akC{name[1]} {{w {U}:ℂ}} (Q:w^2+w+1=0) (HP:∀t0 t1 t2 t3:ℂ,({cs[0]})∧({cs[1]})∧({cs[2]})):False:=by')
    for n_, jn, cof, sel, pt in js:
        core.append(f" have {jn}:=P7akC{name[1]}i{n_} (HP {' '.join(f'({x})' for x in pt)}){sel}")
    lc = '+'.join(f'{lean_poly(cf)}*{n}' for _, n, cf, _, _ in js) + f"+{lean_poly(cert[name]['cofB'])}*Q"
    core.append(f' exact absurd (show (1:ℂ)=0 by linear_combination {lc}) one_ne_zero')
    CORES.append('\n'.join(core))
    return '\n'.join(ind + x for x in o)
# body replacement
start = src.index(' have a4:(W L i).map f= ⊤ :=Submodule.eq_top_of_finrank_eq')
end = src.index('lemma P7aEl')
old = src[start:end]
oS = old.index(' let s:bI→ₗ[ℂ] ℂ:=P7gL 4 (1/3) (1/3) (1/3)'); oH = old.index(' have H (B:s r=0)'); oJ = old.index(' have J (z:bI)'); oX = old.index(' have X:c (τ 0)=w:=rfl;by_cases E:c (τ 2)=w')
sab_S = old[oS:oH]; H = old[oH:oJ]; Jt = old[oJ:oX]; rest = old[oX:].replace(' have X:c (τ 0)=w:=rfl;by_cases E:c (τ 2)=w', ' by_cases E:c (τ 2)=w', 1)
a4R = old[:oS].split(' obtain⟨r,⟨P,hr⟩,a3⟩')[0]
k1 = (a4R + ' obtain⟨r,⟨P,hr⟩,a3⟩:=Submodule.exists_mem_ne_zero_of_ne_bot K0\n' + H + rest)
k1 = '\n'.join(' ' + ln if ln.strip() else ln for ln in k1.split('\n'))
k0 = []
k0.append('  have a4:(W L i).map f= ⊤ :=Submodule.eq_top_of_finrank_eq')
k0.append('   (by rw[Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self];rw[K0,finrank_bot] at rn;omega)')
k0.append('  have R (y:ℂ×(Fin 4→ℂ)):∃z∈W L i,f z=y:=by simpa[Submodule.mem_map] using(show y∈(W L i).map f by rw[a4];trivial)')
k0.append('  obtain⟨z0,O0,h0⟩:=R (0,![1,0,0,0]);obtain⟨z1,O1,h1⟩:=R (0,![0,1,0,0]);obtain⟨z2,O2,h2⟩:=R (0,![0,0,1,0]);obtain⟨z3,O3,h3⟩:=R (0,![0,0,0,1])')
for nm, fn in (('s', 's'), ('a', 'a'), ('b', 'b')):
    k0.append('  ' + ';'.join(f'obtain⟨{nm}x{k},e{nm}{k}⟩:∃x,{fn} z{k}=x:=⟨_,rfl⟩' for k in range(4)))
k0.append('  by_cases E:c (τ 2)=w')
k0.append('  ·by_cases E3:c (τ 3)=w')
k0.append('   ·' + block('P1', '    ').lstrip())
k0.append('   ·' + block('P2', '    ').lstrip())
k0.append('  ·have a6:c (τ 3)≠w:=fun e=>E ((a7.resolve_left E).trans e)')
k0.append('   ' + block('P3', '   ').lstrip())
new = (sab_S + Jt + ' have X:c (τ 0)=w:=rfl\n by_cases K0:(W L i⊓LinearMap.ker f:Submodule ℂ bI)= ⊥\n ·-- kernel 0 (closed)\n' + '\n'.join(k0) + '\n ·-- kernel 1 (a4 sorry stays)\n' + k1.rstrip() + '\n')
out = src[:start] + new + src[end:]
i0 = out.index('lemma P7aAk {L:Submodule'); out = out[:i0] + pre + '\n'.join(CORES) + '\nset_option maxHeartbeats 1000000 in\n' + out[i0:]
out = out.replace('open PEqualNP.Outside.L_gct_215\n', 'open PEqualNP.Outside.L_gct_215\n', 1)
out += '\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7aAk\n#print axioms PEqualNP.Outside.L_gct_215.Ac.Af.P7gV\n'
open('Port7a.lean', 'w').write(out)
hd=open('T1.lean').read(); hd=hd[:hd.index('set_option maxHeartbeats 2000000 in')]
open('T1b.lean','w').write(hd+'\n'.join(CORES)+'\n\nend Ac.Af\nend PEqualNP.Outside.L_gct_215\n')
print('written', len(out.splitlines()), 'lines; sorry tokens:', len(re.findall(r'\bsorry\b', out)))
