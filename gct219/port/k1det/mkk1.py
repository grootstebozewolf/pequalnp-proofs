"""Deterministic generator for the P7aAk kernel-1 certificate modules (k1/olean) and the main-proof branch text."""
import pickle, itertools, json, os, sys, sympy as sp
from model import *
OUT = 'olean'
C = pickle.load(open('coeffs.pkl', 'rb'))
VARS = [f'Y{i}{k}' for i in range(3) for k in range(4)] + [f'sx{i}' for i in range(3)] + [f'ax{i}' for i in range(3)] + [f'bx{i}' for i in range(3)] + ['sr', 'ar', 'br']
VB = '{w ' + ' '.join(VARS) + ':ℂ}'
HPARGS = 'w ' + ' '.join(VARS)
L = lambda e: str(e).replace('**', '^')
def args(pat):
    S = ['(-3/2*la)'] * 4 + ['(-3/2*la+(t0*sx0+t1*sx1+t2*sx2+mu*sr))']
    yv = lambda j: f'(t0*Y0{j}+t1*Y1{j}+t2*Y2{j})'
    X = [yv(j) if PATS[pat][j] == 'w' else '(0)' for j in range(4)] + ['(t0*ax0+t1*ax1+t2*ax2+mu*ar)']
    Yd = [yv(j) if PATS[pat][j] == 'W' else '(0)' for j in range(4)] + ['(t0*bx0+t1*bx1+t2*bx2+mu*br)']
    return S, X, Yd
def gv(S, X, Y):
    d = f'({S[0]}-{S[1]}) ({X[0]}-{X[1]}) ({Y[0]}-{Y[1]})'
    cen = lambda V, k: f'(-({V[0]}+{V[1]}+{V[2]}+{V[3]}+{V[4]})/3+{V[k]})'
    term = lambda a, b: f'P7dP w {d} {cen(S,a)} {cen(X,a)} {cen(Y,a)} {cen(S,b)} {cen(X,b)} {cen(Y,b)}'
    return f'{term(2,3)}\n  +{term(2,4)}\n  +{term(3,4)}=0'
def Etext(pat, k):
    S, X, Y = args(pat); p = PERM[k]
    return gv([S[j] for j in p], [X[j] for j in p], [Y[j] for j in p])
import re
def atpt(txt, pt):
    for v, x in zip(['la', 't0', 't1', 't2', 'mu'], pt):
        txt = re.sub(rf'\b{v}\b', f'({x})', txt)
    return txt
PROJ = {1: '.1', 2: '.2.1', 3: '.2.2'}
# points and interpolation
PTS = [tuple(1 if j == i else 0 for j in range(5)) for i in range(5)]
for i, j in itertools.combinations(range(5), 2):
    PTS.append(tuple(1 if l in (i, j) else 0 for l in range(5)))
    PTS.append(tuple(1 if l == i else (-1 if l == j else 0) for l in range(5)))
for i, j, k in itertools.combinations(range(5), 3):
    PTS.append(tuple(1 if l in (i, j, k) else 0 for l in range(5)))
M = sp.Matrix([[sp.Mul(*[pt[a] for a in al]) for al in MONS] for pt in PTS])
Minv = M.inv()
pname = lambda pt: ''.join({1: 'p', -1: 'm', 0: 'z'}[x] for x in pt)
aname = lambda al: ''.join(map(str, al))
# substitution used in Lean cores (nested r-charts)
def leansub(m, n):
    free = [j for j in range(4) if j != m]
    sub = {}
    for i in range(3):
        for ii, k in enumerate(free): sub[Y[i][k]] = 1 if ii == i else 0
    if n == 1: sub[ar] = 1
    if n == 0: sub.update({ar: 0, sr: 1})
    if n == 2: sub.update({ar: 0, sr: 0, br: 1})
    return sub
def hyps(m, n):
    free = [j for j in range(4) if j != m]
    hs = [f'Y{i}{free[ii]}={1 if ii == i else 0}' for i in range(3) for ii in range(3)]
    hs += {1: ['ar=1'], 0: ['ar=0', 'sr=1'], 2: ['ar=0', 'sr=0', 'br=1']}[n]
    return hs
# choose certificates
CH = {}
for pat in PATS:
    for m in range(4):
        for n in range(3):
            cands = [pickle.load(open(f'cert_{pat}_{m}{n}.pkl', 'rb'))]
            if n != 1 and os.path.exists(f'cert2_{pat}_{m}{n}.pkl'): cands.append(pickle.load(open(f'cert2_{pat}_{m}{n}.pkl', 'rb')))
            def cost(c): return sum(len(sp.Add.make_args(sp.sympify(c['mult'][i])))*len(sp.Add.make_args(sp.sympify(c['G'][i-1][2]))) for i in c['mult'])
            best = min(cands, key=cost); assert best['ok']
            sub = leansub(m, n)
            used = [(best['G'][i-1][0], best['G'][i-1][1], sp.expand(sp.sympify(best['mult'][i], locals={'w': w}).subs(sub))) for i in sorted(best['mult'])]
            qt = sp.expand(sp.sympify(best['qtot'], locals={'w': w}).subs(sub))
            # exact re-check with Lean-side substitution, unreduced generic coefficients
            chk = sp.expand(sum(mu_*C[(pat, k)][al].subs(sub) for k, al, mu_ in used) + qt*(w**2 + w + 1) - 1)
            assert chk == 0, (pat, m, n)
            CH[(pat, m, n)] = (used, qt, cost(best))
print('certs re-checked exactly (Lean substitution):', len(CH), 'max cost', max(v[2] for v in CH.values()), flush=True)
HDR = 'import {imp}\nopen PEqualNP.Outside.L_gct_215\nnoncomputable section\nnamespace PEqualNP.Outside.L_gct_215\nnamespace Ac.Af\nopen Aa Finset Av\n'
FTR = '\nend Ac.Af\nend PEqualNP.Outside.L_gct_215\n'
os.makedirs(OUT, exist_ok=True)
defs = HDR.format(imp='AkCores') + '\n'
for pat in PATS:
    defs += f'def K1HP_{pat} ({HPARGS}:ℂ):Prop:=∀ la t0 t1 t2 mu:ℂ,\n (' + ')\n ∧(' .join(Etext(pat, k) for k in (1, 2, 3)) + ')\n'
defs += 'def k1fr:Fin 4→Fin 3→Fin 4:=![![1,2,3],![0,2,3],![0,1,3],![0,1,2]]\nlemma k1fr_ne:∀ m i,k1fr m i≠m:=by decide\n'
defs += 'lemma k1aA (c:ℂ) (v:bI) (n:Fin 3) (j:Fin 5):aA (c•(1:bI)+v) n j=-3/2*c+aA v n j:=by\n simp[aA,Fin.sum_univ_five];ring\n'
defs += 'lemma k1aA1 (n:Fin 3) (j:Fin 5):aA (1:bI) n j=-3/2:=by\n simp[aA,Fin.sum_univ_five];norm_num\n'
defs += 'lemma k1dP (w a1 a2 a3 b1 b2 b3 c1 c2 c3:ℂ):P7dP w a1 a2 a3 b1 b2 b3 c1 c2 c3=(a1+a2+a3)*((b1+w*b2+(-1-w)*b3)*(c1+(-1-w)*c2+w*c3)+(b1+(-1-w)*b2+w*b3)*(c1+w*c2+(-1-w)*c3))+(a1+w*a2+(-1-w)*a3)*((b1+b2+b3)*(c1+(-1-w)*c2+w*c3)+(b1+(-1-w)*b2+w*b3)*(c1+c2+c3))+(a1+(-1-w)*a2+w*a3)*((b1+b2+b3)*(c1+w*c2+(-1-w)*c3)+(b1+w*b2+(-1-w)*b3)*(c1+c2+c3)):=by\n unfold P7dP;ring\n'
defs += FTR
open(f'{OUT}/K1Defs.lean', 'w').write(defs)
# cores: one module per chart; coefficients extracted from specialised point instances of HP (no big literals)
mods = {'X': [], 'C': []}
QBUDGET = int(os.environ.get('QBUDGET', '1200'))
stats = {}
for pat in PATS:
    for m in range(4):
        for n in range(3):
            used, qt, cost = CH[(pat, m, n)]
            sub = leansub(m, n)
            hs = hyps(m, n)
            hb = ' '.join(f'(c{i}:{h})' for i, h in enumerate(hs))
            pts = {}; kl = []
            CS = {}; VC = {}
            def cspec(k, be):
                if (k, be) not in CS: CS[(k, be)] = sp.expand(C[(pat, k)][be].subs(sub)) if C[(pat, k)][be] != 0 else sp.Integer(0)
                return CS[(k, be)]
            def pval(k, pt):
                if (k, pt) not in VC: VC[(k, pt)] = sp.expand(sum(cspec(k, be)*sp.Mul(*[pt[a] for a in be]) for be in MONS))
                return VC[(k, pt)]
            for j, (k, al, mu_) in enumerate(used):
                ai = MONS.index(al)
                cs = cspec(k, al)
                comb = []
                for pi, pt in enumerate(PTS):
                    lam = Minv[ai, pi]
                    if lam == 0: continue
                    v = pval(k, pt)
                    if v == 0: continue
                    comb.append((lam, pt, v))
                assert sp.expand(sum(lam*v for lam, _, v in comb) - cs) == 0
                for _, pt, _ in comb: pts[(k, pt)] = 1
                lc = ' + '.join(f'({L(lam)})*q{k}{pname(pt)}' for lam, pt, _ in comb)
                kl.append(f' have k{j}:({L(cs)}:ℂ)=0:=by linear_combination {lc}')
            spts = sorted(pts, key=lambda t: (t[0], pname(t[1])))
            maxpv = max(len(sp.Add.make_args(pval(k, pt))) for (k, pt) in spts)
            core = f'{pat}_{m}{n}'; sb = " ".join(f"c{i}" for i in range(len(hs))); ca = " ".join(f"c{i}" for i in range(len(hs)))
            ql = []
            for (k, pt) in spts:
                nm = f'K1q_{core}_{k}{pname(pt)}'
                ql.append((nm, f'set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 100000 in\nlemma {nm} {VB} (HP:K1HP_{pat} {HPARGS}) {hb}:({L(pval(k, pt))}:ℂ)=0:=by\n'
                               f' subst {sb}\n unfold K1HP_{pat} at HP\n have p:=(HP {" ".join(f"({x})" for x in pt)}){PROJ[k]}\n simp only [k1dP] at p\n linear_combination p\n',
                           len(sp.Add.make_args(pval(k, pt)))))
            groups, cur, cc = [], [], 0
            for it in ql:
                if cur and cc + it[2] > QBUDGET: groups.append(cur); cur, cc = [], 0
                cur.append(it); cc += it[2]
            if cur: groups.append(cur)
            xn = []
            for gi, g in enumerate(groups):
                xm = f'K1X_{core}_{gi}'; xn.append(xm); mods['X'].append(xm)
                open(f'{OUT}/{xm}.lean', 'w').write(HDR.format(imp='K1Defs') + '\n' + ''.join(t for _, t, _ in g) + FTR)
            qh = '\n'.join(f' have q{k}{pname(pt)}:=K1q_{core}_{k}{pname(pt)} HP {ca}' for (k, pt) in spts)
            lc = ' + '.join(f'({L(mu_)})*k{j}' for j, (_, _, mu_) in enumerate(used)) + f' + ({L(qt)})*Q'
            txt = (f'set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 100000 in\nlemma K1C_{core} {VB} (Q:w^2+w+1=0) (HP:K1HP_{pat} {HPARGS}) {hb}:False:=by\n'
                   f'{qh}\n subst {sb}\n' + '\n'.join(kl) +
                   f'\n exact absurd (show (1:ℂ)=0 by linear_combination {lc}) one_ne_zero\n')
            mn = f'K1C_{core}'; mods['C'].append(mn)
            open(f'{OUT}/{mn}.lean', 'w').write(HDR.format(imp=xn[0]).replace(f'import {xn[0]}\n', ''.join(f'import {x}\n' for x in xn)) + '\n' + txt + FTR)
            stats[mn] = (len(used), len(pts), maxpv, cost)
    print(pat, {k: v for k, v in stats.items() if pat in k}, flush=True)
top = 'import AkCores\n' + ''.join(f'import {c}\n' for c in mods['C'])
open(f'{OUT}/K1Cores.lean', 'w').write(top)
json.dump(mods, open(f'{OUT}/mods.json', 'w'), indent=1)
print('written', len(mods['C']) + len(mods['X']) + 2, 'modules')
