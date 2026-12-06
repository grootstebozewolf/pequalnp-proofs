"""Generate SubCores.lean: csF-coordinate SubLevel cores, certificate lemmas (from certs12.pkl)."""
import sys, re, pickle, itertools, sympy as sp
from model import *; from leandefs import HDR, DEFS, FTR
import functools
_cg = functools.lru_cache(None)(coeffgens)
from est3 import costs
BUDGET = 20000
L = lambda e: str(e).replace('**', '^')
certs = pickle.load(open('certs12.pkl', 'rb'))
ONLY = sys.argv[1].split(',') if len(sys.argv) > 1 and sys.argv[1] else None   # e.g. www0,wwW1
OUT = sys.argv[2] if len(sys.argv) > 2 else 'SubCores.lean'
DEG = {'cW': 1, 'pQ': 2, 'pR': 3, 'yW': 4, 'Q1': 1, 'R1': 2, 'Y1': 3}
XF = {'Q1', 'R1', 'Y1'}
X = [[sp.Symbol(f'X{i}_{j}') for j in range(5)] for i in range(4)]
Y = [[sp.Symbol(f'Y{i}_{j}') for j in range(5)] for i in range(4)]
T = [[sp.Symbol(f'T{i}_{j}') for j in range(5)] for i in range(4)]
xs = [sp.Symbol(f'x{j}') for j in range(5)]
A, B = sp.symbols('A B')
def lt(s):  # sympy text -> Lean entry syntax
    s = L(s)
    s = re.sub(r'([XYT])(\d)_(\d)', lambda m: f'{ {"X":"X","Y":"Y","T":"t"}[m.group(1)] } ({m.group(2)}, {m.group(3)})'.replace(' (', ' (', 1), s)
    s = re.sub(r'\bx(\d)\b', lambda m: f'x {m.group(1)}', s)
    return s
def rawform(name, t):
    return {'cW': cW, 'pQ': pQ, 'pR': pR, 'yW': yW}[name](t) if name not in XF else {'Q1': Q1, 'R1': R1, 'Y1': Y1}[name](xs, t)
DEFS2 = DEFS[:DEFS.index('/-- csF coordinates')] + DEFS[DEFS.index('def uB'):]
out = [HDR, DEFS2]
# explicit lift matrices
out.append('''/-- e'-lift and vs-lift in csF coordinates, as explicit matrices -/
noncomputable def M0F (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : aC := fun p =>
  (![![p0, 0, 0, q0, 0],
     ![e0 - (e0 + e1 + e2)/3 - l0, e1 - (e0 + e1 + e2)/3 - l0, e2 - (e0 + e1 + e2)/3 - l0, -(e0 + e1 + e2)/3 - l0, -(e0 + e1 + e2)/3 - l0],
     ![c0*e0 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, c1*e1 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, c2*e2 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, -(c0*e0 + c1*e1 + c2*e2)/3 - l0, -(c0*e0 + c1*e1 + c2*e2)/3 - l0],
     ![(-1-c0)*e0 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, (-1-c1)*e1 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, (-1-c2)*e2 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0]] : Fin 4 → Fin 5 → ℂ) p.1 p.2
noncomputable def M1F (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : aC := fun p =>
  (![![p1, 0, 0, q1, 0],
     ![s0 - (s0 + s1 + s2 + 2)/3 - l1, s1 - (s0 + s1 + s2 + 2)/3 - l1, s2 - (s0 + s1 + s2 + 2)/3 - l1, 1 - (s0 + s1 + s2 + 2)/3 - l1, 1 - (s0 + s1 + s2 + 2)/3 - l1],
     ![c0*s0 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, c1*s1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, c2*s2 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1],
     ![(-1-c0)*s0 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, (-1-c1)*s1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, (-1-c2)*s2 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1]] : Fin 4 → Fin 5 → ℂ) p.1 p.2
/-- csF matrix: a0 • (e'-lift) + a1 • (vs-lift) -/
noncomputable def MSF (c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 : ℂ) : aC :=
  a0 • M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 + a1 • M1F c0 c1 c2 s0 s1 s2 l1 p1 q1''')
# generic expansions + polarisation pieces
SIMPS = {'cW': 'cW, s5, Fin.sum_univ_four', 'pQ': 'pQ, s5, Fin.sum_univ_four', 'pR': 'pR, s5, Fin.sum_univ_four', 'yW': 'yW, s5',
         'Q1': 'Q1, s5', 'R1': 'R1, s5', 'Y1': 'Y1, s5'}
GEN = {}
for name, d in DEG.items():
    out.append(f'--@@GEN {name}')
    xa = 'x ' if name in XF else ''; xb = '(x : Fin 5 → ℂ) ' if name in XF else ''
    E = sp.expand(rawform(name, T))
    out.append(f'set_option maxHeartbeats 12000000 in\nset_option maxRecDepth 100000 in\nlemma {name}_exp {xb}(t : aC) : {name} {xa}t = {lt(E)} := by\n  simp (config := {{decide := true}}) only [{SIMPS[name]}, ite_true, ite_false, add_zero, zero_add]\n  ring')
    Pz = sp.Poly(sp.expand(rawform(name, [[A*X[i][j] + B*Y[i][j] for j in range(5)] for i in range(4)])), A, B)
    rhs = []
    for i in range(d + 1):
        piece = Pz.coeff_monomial(A**i * B**(d - i))
        out.append(f'set_option maxRecDepth 100000 in\ndef {name}_{i} {xb}(X Y : aC) : ℂ := {lt(piece) if piece != 0 else "0"}')
        rhs.append(f'a0^{i}*a1^{d-i}*{name}_{i} {xa}X Y')
    out.append(f'set_option maxHeartbeats 12000000 in\nset_option maxRecDepth 100000 in\nlemma {name}_pol {xb}(X Y : aC) (a0 a1 : ℂ) : {name} {xa}(a0 • X + a1 • Y) = {" + ".join(rhs)} := by\n'
               f'  rw [{name}_exp]; simp only [{", ".join(f"{name}_{i}" for i in range(d+1))}, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring')
def cs(x): return '(-1-w)' if x != w else 'w'
PTS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]
COMP = {'cW': '.1', 'pQ': '.2.1', 'pR': '.2.2.1', 'yW': '.2.2.2.1'}
def comp(name, m):
    if m is None: return COMP[name]
    return {'Q1': '.1', 'R1': '.2.1', 'Y1': '.2.2'}[name]
ENTL = ', '.join([f'M0F_{i}{j}' for i in range(4) for j in range(5)]+[f'M1F_{i}{j}' for i in range(4) for j in range(5)]+[f'uB_{m}{j}' for m in range(3) for j in range(5)])
ENT = 'Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four'
cores = {}
EVC = {}
for (pt, k), mult in certs.items():
    tag = f'{pt}{k}'
    if ONLY and tag not in ONLY: continue
    c = pats[pt]; e, s, (l0, l1, p0, q0, p1, q1) = vars_k(k)
    V = [v for v in 'e0 e1 e2 s0 s1 s2'.split() if v not in (f'e{k}', f's{k}')] + ['l0', 'l1', 'p0', 'q0', 'p1', 'q1']
    VB = '{w ' + ' '.join(V) + ':ℂ}'
    cl = [cs(x) for x in c]
    m0 = f'(M0F {" ".join(cl)} ({e[0]}) ({e[1]}) ({e[2]}) l0 p0 q0)'; m1 = f'(M1F {" ".join(cl)} ({s[0]}) ({s[1]}) ({s[2]}) l1 p1 q1)'
    M0 = MSF(c, e, s, l0, l1, p0, q0, p1, q1, 1, 0); M1 = MSF(c, e, s, l0, l1, p0, q0, p1, q1, 0, 1)
    body = []; gfacts = []; lcterms = []; wcof = sp.sympify(mult.get('w', '0'))
    needed = sorted({(kk[0], kk[1]) for kk in mult if kk != 'w'}, key=str)
    # point facts
    body.append(f'lemma core_{tag} {VB} (Q:w^2+w+1=0) (H:∀ a0 a1:ℂ, LN (MSF {" ".join(cl)} ({e[0]}) ({e[1]}) ({e[2]}) ({s[0]}) ({s[1]}) ({s[2]}) l0 l1 p0 q0 p1 q1 a0 a1)):False:=by')
    for (name, m) in needed:
        d = DEG[name]; xa = f'(uB {m}) ' if name in XF else ''
        for pi_, (A0, A1) in enumerate(PTS[:d + 1]):
            acc = f'(H ({A0}) ({A1})){COMP[name] if m is None else ".2.2.2.2 " + str(m) + ")" + comp(name, m)}'
            if m is not None: acc = f'((H ({A0}) ({A1})).2.2.2.2 {m}){comp(name, m)}'
            body.append(f' have z_{name}{m if m is not None else ""}_{pi_}:={acc};rw[MSF,{name}_pol] at z_{name}{m if m is not None else ""}_{pi_}')
    lemmas = []
    for kk, cof in mult.items():
        if kk == 'w': continue
        name, m, i = kk; d = DEG[name]; xa = f'(uB {m}) ' if name in XF else ''; nm = f'{name}{m if m is not None else ""}'
        # unreduced piece value
        Pz = sp.Poly(sp.expand(form(name, m, [[A*M0[r][j] + B*M1[r][j] for j in range(5)] for r in range(4)])), A, B)
        gu = sp.expand(Pz.coeff_monomial(A**i * B**(d - i)))
        q, rr = sp.div(sp.Poly(gu, w), sp.Poly(w**2 + w + 1, w))
        gr = sp.expand(rr.as_expr()); qe = sp.expand(q.as_expr())
        G = {g[0]: g[2] for g in _cg(pt, k)}
        assert sp.expand(gr - G[kk]) == 0, (tag, kk)
        ln = f'ev_{tag}_{nm}_{i}'
        lemmas.append(f'--@@EV {ln}\nset_option maxHeartbeats 8000000 in\nset_option maxRecDepth 100000 in\nlemma {ln} {VB} : {name}_{i} {xa}{m0} {m1} = {L(gu) if gu != 0 else "0"} := by\n'
                      f'  simp only [{name}_{i}, {ENTL}]; ring')
        # extraction: solve for piece i from points
        Mx = sp.Matrix([[A0**ii * A1**(d - ii) for ii in range(d + 1)] for (A0, A1) in PTS[:d + 1]])
        lam = (Mx.T).inv()[:, i]  # sum_p lam_p * row_p = e_i
        lc = ' + '.join(f'({L(lam[p])})*z_{nm}_{p}' for p in range(d + 1) if lam[p] != 0)
        gname = f'g_{nm}_{i}'
        body.append(f' have {gname}:({L(gr) if gr != 0 else "0"}:ℂ)=0:=by rw[←sub_eq_zero.mpr ({ln} (w:=w))];linear_combination {lc} - ({L(qe)})*Q') if False else None
        body.append(f' have k_{nm}_{i}:{name}_{i} {xa}{m0} {m1}=0:=by linear_combination {lc}')
        body.append(f' rw[{ln}] at k_{nm}_{i}')
        lcterms.append((sp.sympify(cof), f'k_{nm}_{i}', qe))
    qtot = wcof - sum(cf*qe for cf, _, qe in lcterms)
    lcs = ' + '.join(f'({L(cf)})*{h}' for cf, h, _ in lcterms) + f' + ({L(sp.expand(qtot))})*Q'
    body.append(f' exact absurd (show (1:ℂ)=0 by linear_combination {lcs}) one_ne_zero')
    CST = costs(pt, k); evcost = {f'ev_{tag}_{kk[0]}{kk[1] if kk[1] is not None else ""}_{kk[2]}': v for kk, v in CST.items()}
    EVC.update(evcost)
    out.append(f'--@@CORE {tag}')
    out += lemmas
    out.append('set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n' + '\n'.join(b for b in body if b))
    cores[tag] = (V, cl)
out.append(FTR)
open(OUT, 'w').write('\n'.join(out))
print('written', OUT, len('\n'.join(out)), 'chars; cores', list(cores))
# ---- split into modules ----
txt = '\n'.join(out)
parts = re.split(r'\n--@@(GEN|CORE) (\S+)\n', txt)
pre = parts[0]  # HDR + DEFS2 + M0F/M1F/MSF
secs = [(parts[i], parts[i+1], parts[i+2]) for i in range(1, len(parts), 3)]
ftr = FTR
def strip(b): return b.replace(FTR, '')
body_of = {(k, n): strip(b) for k, n, b in secs}
groups = [('SubG1', ['cW', 'pQ', 'Q1']), ('SubG2', ['pR']), ('SubG3', ['yW']), ('SubG4', ['R1']), ('SubG5', ['Y1'])]
hdr_mod = lambda imp: HDR.replace('import PEqualNP.Outside.L_gct_215\n', 'import PEqualNP.Outside.L_gct_215\n' + (f'import {imp}\n' if imp else ''))
prev = None
import os; os.makedirs('olean', exist_ok=True)
for gname, forms in groups:
    head = hdr_mod(prev if prev is not None else 'SubDefs')
    open(f'olean/{gname}.lean', 'w').write(head + '\n' + '\n'.join(body_of[('GEN', f)] for f in forms) + FTR)
    prev = gname
import glob
for f in glob.glob('olean/SubC_*.lean') + glob.glob('olean/SubE_*.lean'): os.remove(f)
MODS = {}
for k, n, b in secs:
    if k == 'CORE':
        evs = re.split(r'--@@EV (\S+)\n', b)
        coretxt = evs[-1]; i_ = coretxt.index('set_option maxHeartbeats 4000000 in'); last_ev = coretxt[:i_]; coretxt = coretxt[i_:]
        evs[-1] = last_ev
        items = [(evs[j], evs[j+1]) for j in range(1, len(evs), 2)]
        groups_, cur, cc = [], [], 0
        for nm_, txt_ in items:
            c_ = EVC[nm_]
            if cur and cc + c_ > BUDGET: groups_.append(cur); cur, cc = [], 0
            cur.append(txt_); cc += c_
        if cur: groups_.append(cur)
        names_ = []
        for gi, g in enumerate(groups_):
            mn = f'SubE_{n}_{gi}'; names_.append(mn)
            open(f'olean/{mn}.lean', 'w').write(hdr_mod('SubG5') + '\n' + ''.join(g) + FTR)
        hdr_c = HDR.replace('import PEqualNP.Outside.L_gct_215\n', 'import PEqualNP.Outside.L_gct_215\n' + ''.join(f'import {m}\n' for m in names_))
        if coretxt.endswith(FTR): coretxt = coretxt[:-len(FTR)]  # last section carries global FTR
        if coretxt.endswith('\n' + FTR): coretxt = coretxt[:-len(FTR)-1]
        open(f'olean/SubC_{n}.lean', 'w').write(hdr_c + '\n' + coretxt + FTR)
        MODS[n] = names_
import json; json.dump(MODS, open('olean/mods.json', 'w'), indent=1)
import subprocess; subprocess.run(['python3', 'mkdefs.py'], check=True)
print('modules written')
