#!/usr/bin/env python3
"""t550u step 4: hB bridge for one fact cone.  Emits OUTNAME.lean proving, from the leaf's own hypotheses
(hp, hB via L482ExtractAll.hB_all, hNB), that every ORIGINAL generator of the cone of fact J vanishes at the
leaf point y = yv A1 A2 B1 B2 l p q, and hence (via CONE.coneJ, file from mkconeF.py with NV=44) RK.eval y 44 G_J = 0.
  * each Lean coefficient equation is mirrored as an RB.E term (explicit defs: parsed from their text; Y1C: generic
    mirror defs + homomorphism lemmas), `RB.chk` (kernel) normalises it to an integer polynomial literal;
  * pivots (hp) and the 10 linear coefficient equations (cW, Q1u) are bridged the same way;
  * each generator G_i: N_i * G_i = a * P_src + sum h_l * P_lin, checked by RF.checkCombF (kernel).
Deterministic. Usage: mkbridge.py LEAF OUTNAME CONE J"""
import sys, json, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bridgecore as B
import bridgematch as BM
import sympy as sp
leaf, outn, cone, J = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
X = BM.X
norig = c['norig']
orig, st, seen = set(), [J], set()
while st:
    g = st.pop()
    if g < norig: orig.add(g); continue
    if g in seen: continue
    seen.add(g); st.extend(e[0] for e in c['cofs'][str(g)])
orig = sorted(orig)
SRC = {0: 'pQc10', 1: 'pQc9', 2: 'pQc8', 71: 'R1u2c7', 72: 'R1u2c6', 73: 'R1u2c5',
       106: 'Y1C0003_u2', 107: 'Y1C0012_u2', 108: 'Y1C0021_u2', 109: 'Y1C0030_u2', 123: 'NB'}
assert all(g in SRC for g in orig), orig
key = lambda m: sum(e << (8 * i) for i, e in enumerate(m))
def genpoly(i): return {key(m): a for m, a in d['gens'][i]['terms']}
def astof(n):
    if n == 'NB': return ('sub', ('mul', ('v', B.IDX['z2']), ('sub', ('sub', ('c', 1), B.atom('B1', 2, 1)), B.atom('B2', 2, 1))), ('c', 1))
    if n.startswith('Y1C'): return B.Y1C_ast(int(n[-1]), n[3:7])
    return B.parse_explicit(B.defbody(n))
raw = lambda k, a: f'(Int.ofNat {a}, {k})' if a >= 0 else f'(Int.negSucc {-a - 1}, {k})'
def lit(p): return '[' + ', '.join(raw(k, int(a)) for k, a in sorted(p.items()) if a) + ']'
def topoly(p): return sp.Poly(BM.tosym(p), *X, domain='QQ')
def frompoly(P): return {key(m): Fraction(int(sp.numer(a)), int(sp.denom(a))) for m, a in P.terms()}
# ---------- linear part ----------
LIN = BM.lin_polys()
LINP = {n: B.toP(e)[1] for n, e in LIN.items()}
Lsym = {n: topoly(p) for n, p in LINP.items()}
names = list(LIN)
sol = sp.solve([Lsym[n].as_expr() for n in names], X[26:], dict=True)[0]
M = {}
lam_syms = sp.symbols(f'm0:{len(names)}')
for x in X[26:]:
    T = sp.expand(x - sol[x])
    comb = sum(ls * Lsym[n].as_expr() for ls, n in zip(lam_syms, names))
    s = sp.solve(sp.Poly(sp.expand(comb - T), *X).coeffs(), lam_syms, dict=True); assert len(s) == 1
    M[x] = {n: s[0].get(ls, 0) for ls, n in zip(lam_syms, names)}
    assert all(v.is_number for v in M[x].values())
def reduce_lin(P):
    rest = sp.expand(P.as_expr()); h = {n: 0 for n in names}
    for x in X[26:]:
        T = sp.expand(x - sol[x])
        q, r = sp.div(rest, T, x)
        assert sp.expand(q * T + r - rest) == 0 and not r.has(x)
        q = sp.expand(q); rest = sp.expand(r)
        for n, mv in M[x].items():
            if mv: h[n] = sp.expand(h[n] + q * mv)
    return h, rest
# ---------- emit ----------
L = []; w = L.append
w("import RB"); w(f"import {cone}"); w("import L482ExtractAll"); w("set_option profiler true")
w("open PEqualNP.Outside.L_gct_215 PEqualNP.Outside.L_gct_215.Br")
w("noncomputable section"); w(f"namespace {outn}"); w("open RB"); w("")
w("/-- the leaf point: 26 chart variables (cert order), then the 10 eliminated and 8 pivot entries. -/")
w("def yv (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ) : ℕ → ℂ")
for i in range(B.NV): w(f"  | {i} => {B.leanAtom(i)}")
w("  | _ => 0")
w("variable (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)")
for i in range(B.NV): w(f"theorem yv{i} : yv A1 A2 B1 B2 l p q {i} = {B.leanAtom(i)} := rfl")
w("")
tab = lambda f, R, C: '![' + ', '.join('![' + ', '.join(str(f(r, c)) for c in range(C)) + ']' for r in range(R)) + ']'
for a, C in (('A1', 3), ('A2', 3), ('B1', 2), ('B2', 2)):
    w(f"def i{a} : Fin 3 → Fin {C} → ℕ := {tab(lambda r, c: B.atom(a, r, c)[1], 3, C)}")
    w(f"def {a}E (r : Fin 3) (c : Fin {C}) : E := .v (i{a} r c)")
    w(f"theorem {a}E_eval (r : Fin 3) (c : Fin {C}) : (({a}E r c).eval (yv A1 A2 B1 B2 l p q)) = {a} r c := by")
    w(f"  fin_cases r <;> fin_cases c <;> rfl")
for a, base in (('l', 12), ('p', 16), ('q', 20)):
    w(f"def {a}E (k : Fin 4) : E := .v ({base} + k.val)")
    w(f"theorem {a}E_eval (k : Fin 4) : (({a}E k).eval (yv A1 A2 B1 B2 l p q)) = {a} k := by")
    w(f"  fin_cases k <;> rfl")
w("""def sum5 (f : Fin 5 → E) : E := .add (.add (.add (.add (f 0) (f 1)) (f 2)) (f 3)) (f 4)
theorem eval_sum5 (y : ℕ → ℂ) (f : Fin 5 → E) : (sum5 f).eval y = ∑ j : Fin 5, (f j).eval y := by
  simp [sum5, E.eval, Fin.sum_univ_five]
def dl4E (j k l n : Fin 5) : E := if j = k ∨ j = l ∨ j = n ∨ k = l ∨ k = n ∨ l = n then .c 0 else .c 1
theorem eval_dl4E (y : ℕ → ℂ) (j k l n : Fin 5) : (dl4E j k l n).eval y = dl4 j k l n := by
  unfold dl4E dl4; split_ifs <;> simp [E.eval]
def lc4E (m xs : Fin 4 → E) : E := .add (.add (.add (.mul (m 0) (xs 0)) (.mul (m 1) (xs 1))) (.mul (m 2) (xs 2))) (.mul (m 3) (xs 3))
def V482E (m : Fin 4 → E) (r : Fin 3) : Fin 5 → E :=
  ![.add (.mul (m 0) (A1E r 0)) (.mul (m 1) (A2E r 0)), .add (.mul (m 0) (A1E r 1)) (.mul (m 1) (A2E r 1)),
    .add (.mul (m 0) (A1E r 2)) (.mul (m 1) (A2E r 2)), .add (.mul (m 2) (B1E r 0)) (.mul (m 3) (B2E r 0)),
    .add (.mul (m 2) (B1E r 1)) (.mul (m 3) (B2E r 1))]
def cQmE (a : Fin 3 → Fin 5 → E) (r : Fin 3) (j : Fin 5) : E :=
  .sub (a r j) (.dv (.add (.add (.add (.add (a r 0) (a r 1)) (a r 2)) (a r 3)) (a r 4)) 3)
def M482E (m : Fin 4 → E) : Fin 4 × Fin 5 → E := fun x =>
  (![![lc4E m pE, .c 0, .c 0, lc4E m qE, .c 0],
    fun j => .add (cQmE (V482E m) 0 j) (lc4E m lE),
    fun j => .add (cQmE (V482E m) 1 j) (lc4E m lE),
    fun j => .add (cQmE (V482E m) 2 j) (lc4E m lE)] : Fin 4 → Fin 5 → E) x.1 x.2
def uBZ : Fin 3 → Fin 5 → ℤ := ![![1, -1, 0, 0, 0], ![1, 0, -1, 0, 0], ![0, 0, 0, 1, -1]]
def uBE (i : Fin 3) (j : Fin 5) : E := .c (uBZ i j)
theorem uBE_eval (y : ℕ → ℂ) (i : Fin 3) : (fun j => (uBE i j).eval y) = uB i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [uBE, uBZ, uB, E.eval]""")
UN = ['![.c 1, .c 0, .c 0, .c 0]', '![.c 0, .c 1, .c 0, .c 0]', '![.c 0, .c 0, .c 1, .c 0]', '![.c 0, .c 0, .c 0, .c 1]']
for u in range(4):
    w(f"theorem M482E_e{u + 1} : (fun x => (M482E ({UN[u]}) x).eval (yv A1 A2 B1 B2 l p q)) = M482e{u + 1} A1 A2 B1 B2 l p q := by")
    w(f"  funext ⟨r, c⟩; fin_cases r <;> fin_cases c <;>")
    w(f"    simp [M482E, M482e{u + 1}, M482, V482E, V482, cQmE, cQm, lc4E, lc4, E.eval, A1E_eval, A2E_eval, B1E_eval, B2E_eval, lE_eval, pE_eval, qE_eval]")
ymonos = sorted({n[3:7] for n in SRC.values() if n.startswith('Y1C')})
for mo in ymonos:
    acc = None
    for a, b_, c_ in B.y1k_terms(mo):
        e = f"(.mul (.mul (.mul (x j) (T{a} (1, k))) (T{b_} (2, l))) (T{c_} (3, n)))"
        acc = e if acc is None else f"(.add {acc} {e})"
    w(f"def Y1KE{mo} (x : Fin 5 → E) (T1 T2 T3 T4 : Fin 4 × Fin 5 → E) (j k l n : Fin 5) : E := {acc}")
    w(f"def Y1CE{mo} (x : Fin 5 → E) (T1 T2 T3 T4 : Fin 4 × Fin 5 → E) : E :=")
    w(f"  sum5 fun j => sum5 fun k => sum5 fun l => sum5 fun n => .mul (dl4E j k l n) (Y1KE{mo} x T1 T2 T3 T4 j k l n)")
    w(f"theorem Y1CE{mo}_eval (y : ℕ → ℂ) (x : Fin 5 → E) (T1 T2 T3 T4 : Fin 4 × Fin 5 → E) :")
    w(f"    (Y1CE{mo} x T1 T2 T3 T4).eval y = Y1C{mo} (fun j => (x j).eval y) (fun r => (T1 r).eval y) (fun r => (T2 r).eval y) (fun r => (T3 r).eval y) (fun r => (T4 r).eval y) := by")
    w(f"  simp only [Y1CE{mo}, Y1C{mo}, eval_sum5, E.eval, eval_dl4E, Y1KE{mo}, Y1K{mo}]")
w("")
CAST = "Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_ofNat, pow_two"
eqs = {}
def mirror(n, ast):
    en = 'e_' + n
    _, P = B.toP(ast)
    eqs[n] = (en, P)
    w(f"def P_{n} : RK.Poly := {lit(P)}")
    if n.startswith('Y1C'):
        w(f"def {en} : E := Y1CE{n[3:7]} (uBE {n[-1]}) (M482E ({UN[0]})) (M482E ({UN[1]})) (M482E ({UN[2]})) (M482E ({UN[3]}))")
    else:
        w(f"def {en} : E := {B.lean(ast)}")
    w(f"theorem k_{n} : chk 44 {en} P_{n} = true := by decide +kernel")
for n in names: mirror(n, LIN[n])
for g in orig: mirror(SRC[g], astof(SRC[g]))
w("")
def leanside(n):
    if n.startswith('piv_'):
        a, r, cc = n[4:6], n[6], n[7]; v = [t for t in BM.PIV if t[0] == a and t[1] == int(r) and t[2] == int(cc)][0][3]
        return f"{a} {r} {cc} - {v}"
    if n == 'NB': return "(1 - B1 2 1 - B2 2 1)⁻¹ * (1 - B1 2 1 - B2 2 1) - 1"
    if n.startswith('Y1C'):
        return f"Y1C{n[3:7]} (uB {n[-1]}) (M482e1 A1 A2 B1 B2 l p q) (M482e2 A1 A2 B1 B2 l p q) (M482e3 A1 A2 B1 B2 l p q) (M482e4 A1 A2 B1 B2 l p q)"
    return f"{n} A1 A2 B1 B2 l p q"
YV = ', '.join('yv%d' % i for i in range(B.NV))
for n, (en, P) in eqs.items():
    w(f"theorem v_{n} : ({en}).eval (yv A1 A2 B1 B2 l p q) = {leanside(n)} := by")
    if n.startswith('Y1C'):
        w(f"  rw [{en}, Y1CE{n[3:7]}_eval, uBE_eval, M482E_e1, M482E_e2, M482E_e3, M482E_e4]")
    else:
        w(f"  simp only [{en}, E.eval, {YV}, {CAST}] <;> " + (f"unfold {n} <;> " if not (n.startswith('piv_') or n == 'NB') else "") + "ring")
w("")
for g in orig:
    n = SRC[g]; G = genpoly(g)
    en, P = eqs[n]
    if n == 'NB':
        assert P == G, 'NB literal differs'; continue
    Ps = topoly(P)
    h, R = reduce_lin(Ps)
    Gs = topoly(G).as_expr()
    lam = sp.cancel(R / Gs); assert lam.is_number and lam != 0, (g, lam)
    dens = [sp.denom(1 / lam)] + [sp.denom(cf) for hl in h.values() if hl != 0 for cf in sp.Poly(sp.expand(hl / lam), *X).coeffs()]
    N = int(sp.ilcm(*dens)) if len(dens) > 1 else int(dens[0])
    a = sp.Rational(N) / lam; assert a.q == 1
    pairs = [(lit({0: int(a)}), f"P_{n}")]; npieces = 1
    tot = {k: int(a) * v for k, v in P.items()}
    for ln in names:
        if h[ln] == 0: continue
        cf = frompoly(sp.Poly(sp.expand(-h[ln] * N / lam), *X, domain='QQ'))
        assert all(v.denominator == 1 for v in cf.values())
        cfi = {k: int(v) for k, v in cf.items()}
        pairs.append((lit(cfi), f"P_{ln}")); npieces += len(cfi)
        for k1, v1 in cfi.items():
            for k2, v2 in LINP[ln].items(): tot[k1 + k2] = tot.get(k1 + k2, 0) + v1 * v2
    tot = {k: v for k, v in tot.items() if v}
    assert tot == {k: N * v for k, v in G.items()}, f'combo G{g} mismatch'
    w(f"theorem kG{g} : RF.checkCombF 44 {npieces} [{', '.join(f'({cf}, {pn})' for cf, pn in pairs)}] (scl {N} {cone}.G{g}) = true := by decide +kernel")
    eqs[f'G{g}'] = (N, [pn for _, pn in pairs])
w("")
hyp = ("(hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)\n"
       "    (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))\n"
       "    (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))\n"
       "    (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)\n    (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0)")
w(f"/-- fact {J} of the 12_24 certificate, derived in Lean from the leaf's own hypotheses (hA, hNA unused). -/")
w(f"theorem fact{J}_of_leaf {hyp} :\n    RK.eval (yv A1 A2 B1 B2 l p q) 44 {cone}.G{J} = 0 := by")
w("  have hall := hB_all A1 A2 B1 B2 l p q hB")
w("  have hL : LNcoef A1 A2 B1 B2 l p q := hall.1")
lnorder = ['cWc1','cWc2','cWc3','cWc4'] + [f'pQc{i}' for i in range(1, 11)] + sum(([f'Q1u{u}c1', f'Q1u{u}c2'] + [f'R1u{u}c{k}' for k in range(1, 8)] for u in range(3)), [])
w("  unfold LNcoef at hL")
w("  obtain ⟨" + ', '.join('h_' + x for x in lnorder) + "⟩ := hL")
w("  obtain ⟨" + ', '.join('h_Y1C' + m + '_u2' for m in B.MONOS) + "⟩ := hall.2.2.2 2")
w("  obtain ⟨" + ', '.join('h_' + n for n in names if n.startswith('piv_')) + "⟩ := hp")
w("  have h_NB : (1 - B1 2 1 - B2 2 1)⁻¹ * (1 - B1 2 1 - B2 2 1) - 1 = 0 := by rw [inv_mul_cancel₀ hNB]; ring")
for n in [k for k in eqs if not k.startswith('G')]:
    hz = f"(by rw [v_{n} A1 A2 B1 B2 l p q, h_{n}]; ring)" if n.startswith('piv_') else f"(by rw [v_{n} A1 A2 B1 B2 l p q]; exact h_{n})"
    w(f"  have z_{n} : RK.eval (yv A1 A2 B1 B2 l p q) 44 P_{n} = 0 := chk_zero k_{n} {hz}")
for g in orig:
    n = SRC[g]
    if n == 'NB':
        w(f"  have zG{g} : RK.eval (yv A1 A2 B1 B2 l p q) 44 {cone}.G{g} = 0 := z_NB"); continue
    N, pns = eqs[f'G{g}']
    w(f"  have zG{g} : RK.eval (yv A1 A2 B1 B2 l p q) 44 {cone}.G{g} = 0 := by")
    w(f"    refine zero_of_scl (N := {N}) (by decide) (RF.checkCombF_sound kG{g} ?_)")
    w(f"    intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
    w(f"    rcases hcg with {'|'.join(['h'] * len(pns))} <;> subst h")
    w(f"    exacts [{', '.join('z_' + pn[2:] for pn in pns)}]")
w(f"  exact {cone}.cone{J} _ " + ' '.join(f'zG{g}' for g in orig))
w(f"#print axioms {outn}.fact{J}_of_leaf")
w(f"end {outn}"); w("")
open(f'{outn}.lean', 'w').write('\n'.join(L))
print('ok', orig)
