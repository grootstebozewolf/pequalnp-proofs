#!/usr/bin/env python3
"""t551u: whole-leaf (or one-fact test) Lean build from the exact QQ certificate, split into modules:
  P+'D'      literals G_g (original generators used + facts), NV=44 keys
  P+'M'      leaf point yv, RB mirrors (generic Y1C/pRC/yWC + explicit), pivot/linear equations (chk + eval lemmas)
  P+'B<k>'   per original generator: Lean equation -> literal (RB.chk) + combination with pivots/linear eqs (RF.checkCombF)
  P+'F<k>'   facts (RF.checkCombF chains, explicit-hypothesis theorems), modules cut by a product budget
  P+'X'      final combination sum = D (leaf mode): theorem final : False from all facts / generators it uses
  P+'L'      the leaf theorem (exact leaf binders) [leaf mode] or fact J from the leaf hypotheses [test mode]
No new soundness lemma: only RF.checkCombF_sound, RB.chk_zero, RB.zero_of_scl.
Deterministic. Usage: mkleaf.py LEAF PREFIX TARGET(leaf|J) STEP_BUDGET MODULE_BUDGET [BRIDGE_PER_MODULE]"""
import sys, json, os
from fractions import Fraction
from math import lcm
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bridgecore as B, bridgematch as BM
import sympy as sp
leaf, P, target, CH, MB = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
BPM = int(sys.argv[6]) if len(sys.argv) > 6 else 12
NV = B.NV
c = json.load(open(f'cert_{leaf}.json')); d = json.load(open(f'../mac4/{leaf}.json'))
assert d['nd'] == [[1, 2], [2, 1]] and leaf == 'S482_00_11_03_13__12_24'   # yv's z1/z2 and the binders below are this leaf's
bmap = {int(k): v for k, v in json.load(open(f'bridge_map_{leaf}.json')).items()}
key = lambda m: sum(e << (8 * i) for i, e in enumerate(m))
F = lambda s: Fraction(*map(int, s.split('/')))
gens = {i: {key(m): Fraction(a) for m, a in g['terms']} for i, g in enumerate(d['gens'])}
scale = {i: Fraction(1) for i in gens}
for g in c['cone']:
    f = {key(m): F(v) for m, v in c['facts'][str(g)]}
    cofs = [(e[0], F(e[2])) for e in c['cofs'][str(g)]]
    Dj = lcm(*[v.denominator for v in f.values()], *[(cc / scale[gi]).denominator for gi, cc in cofs])
    gens[g] = {m: v * Dj for m, v in f.items()}; scale[g] = Fraction(Dj)
norig = c['norig']
LEAF = target == 'leaf'
roots = [e[0] for e in c['final']] if LEAF else [int(target)]
facts, orig, st = set(), set(), list(roots)
while st:
    g = st.pop()
    if g < norig: orig.add(g); continue
    if g in facts: continue
    facts.add(g); st.extend(e[0] for e in c['cofs'][str(g)])
facts = sorted(facts)
orig = sorted(orig | {int(g) for g in os.environ.get('MKLEAF_EXTRA', '').split(',') if g})   # test only: extra generators to bridge
deps = {j: sorted({e[0] for e in c['cofs'][str(j)]}) for j in facts}
assert all(all(g < j for g in deps[j]) for j in facts), 'facts not topological by index'
raw = lambda k, a: f'(Int.ofNat {a}, {k})' if a >= 0 else f'(Int.negSucc {-a - 1}, {k})'
def litparts(p):
    items = sorted((k, int(a)) for k, a in p.items() if a != 0)
    chunks = [items[i:i + 500] for i in range(0, len(items), 500)] or [[]]
    return [f"[{', '.join(raw(k, a) for k, a in ch)}]" for ch in chunks]
def lit(p): return '[' + ', '.join(raw(k, int(a)) for k, a in sorted(p.items()) if a) + ']'
def emit(out, name, p):
    parts = litparts(p)
    for k, s in enumerate(parts): out.append(f"def {name}_{k} : RK.Poly := {s}")
    out.append(f"def {name} : RK.Poly := " + ' ++ '.join(f'{name}_{k}' for k in range(len(parts))))
HDR = ["set_option profiler true", "set_option Elab.async false", "set_option linter.unusedSimpArgs false"]
files = {}
D = P + 'D'
# ---------------- D ----------------
o = ["import RPF"] + HDR + ["noncomputable section", f"namespace {D}", ""]
for g in orig + facts: emit(o, f"G{g}", gens[g])
o += [f"end {D}", ""]; files[D] = o
# ---------------- facts ----------------
prod = {j: sum(len(gens[e[0]]) for e in c['cofs'][str(j)]) for j in facts}
order = sorted(facts, key=lambda j: (-prod[j], j)) if LEAF else facts   # largest first: fail fast on time
fmods, cur, cp = [], [], 0
for j in order:
    if cur and (cp + prod[j] > MB or (LEAF and len(fmods) == 0)): fmods.append(cur); cur, cp = [], 0
    cur.append(j); cp += prod[j]
if cur: fmods.append(cur)
def binders(gs, x='x'): return ' '.join(f'(h{g} : RK.eval {x} {NV} {D}.G{g} = 0)' for g in gs)
for mi, js in enumerate(fmods):
    name = f"{P}F{mi}"
    o = ["import " + D] + HDR + ["noncomputable section", f"namespace {name}", f"open {D}", "variable {R : Type*} [CommRing R]", ""]
    for j in js:
        hargs = ' '.join(f'h{g}' for g in deps[j])
        items = []
        for e in c['cofs'][str(j)]:
            gi, k, cc = e[0], key(e[1]), F(e[2]) * scale[j] / scale[e[0]]
            assert cc.denominator == 1; items.append((gi, k, int(cc)))
        items.sort()
        S = defaultdict(int); prev = None; nst = 0
        chunks, cur_ch, cur_p = [], [], 0
        for it in items:
            np_ = len(gens[it[0]])
            if cur_ch and cur_p + np_ > CH: chunks.append(cur_ch); cur_ch, cur_p = [], 0
            cur_ch.append(it); cur_p += np_
        if cur_ch: chunks.append(cur_ch)
        o.append(f'#eval show IO Unit from do IO.println s!"T {j} start {{← IO.monoMsNow}}"')
        for ci, ch in enumerate(chunks):
            for gi, k, a in ch:
                for kk, b in gens[gi].items(): S[k + kk] += a * int(b)
            last = ci == len(chunks) - 1
            curp = {k: v for k, v in S.items() if v}
            if last: assert curp == {k: int(v) for k, v in gens[j].items()}, f'fact {j} mismatch'
            nm = f"G{j}" if last else f"S{j}_{nst}"
            if not last: emit(o, nm, curp)
            byg = defaultdict(dict)
            for gi, k, a in ch: byg[gi][k] = byg[gi].get(k, 0) + a
            cofl = lambda dct: '[' + ', '.join(raw(k, a) for k, a in sorted(dct.items()) if a) + ']'
            pairs = [(cofl(byg[gi]), f"G{gi}", f"h{gi}") for gi in sorted(byg)] + ([("[(Int.ofNat 1, 0)]", prev, f"(z{j}_{nst - 1} x {hargs})")] if prev else [])
            npieces = len(ch) + (1 if prev else 0)
            o.append(f"theorem c{j}_{nst} : RF.checkCombF {NV} {npieces} [{', '.join(f'({a}, {b})' for a, b, _ in pairs)}] {nm} = true := by decide +kernel")
            tn = f"fact{j}" if last else f"z{j}_{nst}"
            o.append(f"theorem {tn} (x : Nat → R) {binders(deps[j])} : RK.eval x {NV} {nm} = 0 := by")
            o.append(f"  refine RF.checkCombF_sound c{j}_{nst} ?_")
            o.append(f"  intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
            o.append(f"  rcases hcg with {'|'.join(['h'] * len(pairs))} <;> subst h")
            o.append(f"  exacts [{', '.join(z for _, _, z in pairs)}]")
            prev = nm; nst += 1
        o.append(f'#eval show IO Unit from do IO.println s!"T {j} end {{← IO.monoMsNow}} products {prod[j]} steps {nst}"')
    o += [f"end {name}", ""]; files[name] = o
# ---------------- final ----------------
if LEAF:
    fdeps = sorted({e[0] for e in c['final']})
    Dn = lcm(*[(F(e[2]) / scale[e[0]]).denominator for e in c['final']])
    byg = defaultdict(dict); tot = defaultdict(int)
    for e in c['final']:
        cc = F(e[2]) * Dn / scale[e[0]]; assert cc.denominator == 1
        k = key(e[1]); byg[e[0]][k] = byg[e[0]].get(k, 0) + int(cc)
    for gi, dct in byg.items():
        for k, a in dct.items():
            for kk, b in gens[gi].items(): tot[k + kk] += a * int(b)
    assert {k: v for k, v in tot.items() if v} == {0: Dn}, 'final mismatch'
    npieces = sum(len(v) for v in byg.values())
    X = P + 'X'
    o = ["import RB", "import " + D] + HDR + ["noncomputable section", f"namespace {X}", f"open {D}", "variable {R : Type*} [Field R] [CharZero R]", ""]
    cofl = lambda dct: '[' + ', '.join(raw(k, a) for k, a in sorted(dct.items()) if a) + ']'
    o.append(f"theorem cfinal : RF.checkCombF {NV} {npieces} [{', '.join(f'({cofl(byg[g])}, G{g})' for g in sorted(byg))}] [(Int.ofNat {Dn}, 0)] = true := by decide +kernel")
    o.append(f"/-- the final Nullstellensatz combination: all generators / facts it uses vanishing at x is contradictory. -/")
    o.append(f"theorem final (x : Nat → R) {binders(fdeps)} : False := by")
    o.append(f"  have h := RF.checkCombF_sound (x := x) cfinal (by")
    o.append(f"    intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
    o.append(f"    rcases hcg with {'|'.join(['h'] * len(byg))} <;> subst h")
    o.append(f"    exacts [{', '.join('h%d' % g for g in sorted(byg))}])")
    o.append(f"  simp [RK.monK_zero] at h")
    o += [f"#print axioms {X}.final", f"end {X}", ""]; files[X] = o
# ---------------- mirrors M ----------------
M = P + 'M'
LIN = BM.lin_polys(); names = list(LIN)
LINP = {n: B.toP(e)[1] for n, e in LIN.items()}
srcs = sorted({bmap[g][0] for g in orig})
def fam_of(n): return n[:3] if n[:3] in ('Y1C', 'pRC', 'yWC') else None
needK = sorted({(n[:3], n[3:7]) for n in srcs if fam_of(n)})
o = ["import RB", "import L482ExtractAll"] + HDR + ["open PEqualNP.Outside.L_gct_215 PEqualNP.Outside.L_gct_215.Br", "noncomputable section", f"namespace {M}", "open RB", ""]
o.append("/-- the leaf point: 26 chart variables (cert order), then the 10 eliminated and 8 pivot entries. -/")
o.append("def yv (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ) : ℕ → ℂ")
for i in range(NV): o.append(f"  | {i} => {B.leanAtom(i)}")
o.append("  | _ => 0")
o.append("variable (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)")
for i in range(NV): o.append(f"theorem yv{i} : yv A1 A2 B1 B2 l p q {i} = {B.leanAtom(i)} := rfl")
tab = lambda f, R, C: '![' + ', '.join('![' + ', '.join(str(f(r, cc)) for cc in range(C)) + ']' for r in range(R)) + ']'
for a, C in (('A1', 3), ('A2', 3), ('B1', 2), ('B2', 2)):
    o.append(f"def i{a} : Fin 3 → Fin {C} → ℕ := {tab(lambda r, cc: B.atom(a, r, cc)[1], 3, C)}")
    o.append(f"def {a}E (r : Fin 3) (c : Fin {C}) : E := .v (i{a} r c)")
    o.append(f"theorem {a}E_eval (r : Fin 3) (c : Fin {C}) : (({a}E r c).eval (yv A1 A2 B1 B2 l p q)) = {a} r c := by")
    o.append(f"  fin_cases r <;> fin_cases c <;> rfl")
for a, base in (('l', 12), ('p', 16), ('q', 20)):
    o.append(f"def {a}E (k : Fin 4) : E := .v ({base} + k.val)")
    o.append(f"theorem {a}E_eval (k : Fin 4) : (({a}E k).eval (yv A1 A2 B1 B2 l p q)) = {a} k := by")
    o.append(f"  fin_cases k <;> rfl")
o.append("""def sum5 (f : Fin 5 → E) : E := .add (.add (.add (.add (f 0) (f 1)) (f 2)) (f 3)) (f 4)
theorem eval_sum5 (y : ℕ → ℂ) (f : Fin 5 → E) : (sum5 f).eval y = ∑ j : Fin 5, (f j).eval y := by
  simp [sum5, E.eval, Fin.sum_univ_five]
def dl4E (j k l n : Fin 5) : E := if j = k ∨ j = l ∨ j = n ∨ k = l ∨ k = n ∨ l = n then .c 0 else .c 1
theorem eval_dl4E (y : ℕ → ℂ) (j k l n : Fin 5) : (dl4E j k l n).eval y = dl4 j k l n := by
  unfold dl4E dl4; split_ifs <;> simp [E.eval]
def dl3E (j k l : Fin 5) : E := if j = k ∨ j = l ∨ k = l then .c 0 else .c 1
theorem eval_dl3E (y : ℕ → ℂ) (j k l : Fin 5) : (dl3E j k l).eval y = dl3 j k l := by
  unfold dl3E dl3; split_ifs <;> simp [E.eval]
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
    o.append(f"def U{u + 1} : Fin 4 → E := {UN[u]}")
    o.append(f"theorem M482E_e{u + 1} : (fun x => (M482E U{u + 1} x).eval (yv A1 A2 B1 B2 l p q)) = M482e{u + 1} A1 A2 B1 B2 l p q := by")
    o.append(f"  funext ⟨r, c⟩; fin_cases r <;> fin_cases c <;>")
    o.append(f"    simp [U{u + 1}, M482E, M482e{u + 1}, M482, V482E, V482, cQmE, cQm, lc4E, lc4, E.eval, A1E_eval, A2E_eval, B1E_eval, B2E_eval, lE_eval, pE_eval, qE_eval]")
for fam3, mo in needK:
    fam = fam3[:2]; ns = B.FAM[fam][1]; hasx = B.FAM[fam][2]
    xs = "(x : Fin 5 → E) " if hasx else ""; xa = "x " if hasx else ""
    cols = ' '.join('jkln'[:ns])
    o.append(f"def {fam}KE{mo} {xs}(T1 T2 T3 T4 : Fin 4 × Fin 5 → E) ({cols} : Fin 5) : E := {B.KE_lean(fam, mo)}")
    inner = f".mul (dl{ns}E {cols}) ({fam}KE{mo} {xa}T1 T2 T3 T4 {cols})"
    body = ' => '.join([''] + [f"sum5 fun {v}" for v in 'jkln'[:ns]])[4:] + ' => ' + inner
    o.append(f"def {fam}CE{mo} {xs}(T1 T2 T3 T4 : Fin 4 × Fin 5 → E) : E :=\n  {body}")
    o.append(f"theorem {fam}CE{mo}_eval (y : ℕ → ℂ) {xs}(T1 T2 T3 T4 : Fin 4 × Fin 5 → E) :")
    xe = "(fun j => (x j).eval y) " if hasx else ""
    o.append(f"    ({fam}CE{mo} {xa}T1 T2 T3 T4).eval y = {fam}C{mo} {xe}(fun r => (T1 r).eval y) (fun r => (T2 r).eval y) (fun r => (T3 r).eval y) (fun r => (T4 r).eval y) := by")
    o.append(f"  simp only [{fam}CE{mo}, {fam}C{mo}, eval_sum5, E.eval, eval_dl{ns}E, {fam}KE{mo}, {fam}K{mo}]")
CAST = "Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_ofNat, pow_two"
YV = ', '.join('yv%d' % i for i in range(NV))
MT = "(M482e1 A1 A2 B1 B2 l p q) (M482e2 A1 A2 B1 B2 l p q) (M482e3 A1 A2 B1 B2 l p q) (M482e4 A1 A2 B1 B2 l p q)"
def leanside(n):
    if n.startswith('piv_'):
        a, r, cc = n[4:6], n[6], n[7]; v = [t for t in BM.PIV if t[0] == a and t[1] == int(r) and t[2] == int(cc)][0][3]
        return f"{a} {r} {cc} - {v}"
    if n == 'NA': return "(1 - A1 1 2 - A2 1 2)⁻¹ * (1 - A1 1 2 - A2 1 2) - 1"
    if n == 'NB': return "(1 - B1 2 1 - B2 2 1)⁻¹ * (1 - B1 2 1 - B2 2 1) - 1"
    if n.startswith('Y1C'): return f"Y1C{n[3:7]} (uB {n[-1]}) {MT}"
    if n[:3] in ('pRC', 'yWC'): return f"{n} {MT}"
    return f"{n} A1 A2 B1 B2 l p q"
def ast_of(n):
    if n == 'NA': return ('sub', ('mul', ('v', B.IDX['z1']), ('sub', ('sub', ('c', 1), B.atom('A1', 1, 2)), B.atom('A2', 1, 2))), ('c', 1))
    if n == 'NB': return ('sub', ('mul', ('v', B.IDX['z2']), ('sub', ('sub', ('c', 1), B.atom('B1', 2, 1)), B.atom('B2', 2, 1))), ('c', 1))
    if fam_of(n): return B.fam_ast(n)
    return B.parse_explicit(B.defbody(n))
def mirror(o, n, ast):
    en = 'e_' + n
    _, Pl = B.toP(ast)
    o.append(f"def P_{n} : RK.Poly := {lit(Pl)}")
    if n.startswith('Y1C'): o.append(f"def {en} : E := Y1CE{n[3:7]} (uBE {n[-1]}) (M482E U1) (M482E U2) (M482E U3) (M482E U4)")
    elif n[:3] in ('pRC', 'yWC'): o.append(f"def {en} : E := {n[:2]}CE{n[3:7]} (M482E U1) (M482E U2) (M482E U3) (M482E U4)")
    else: o.append(f"def {en} : E := {B.lean(ast)}")
    o.append(f"theorem k_{n} : chk {NV} {en} P_{n} = true := by decide +kernel")
    o.append(f"theorem v_{n} : ({en}).eval (yv A1 A2 B1 B2 l p q) = {leanside(n)} := by")
    if fam_of(n):
        u = "uBE_eval, " if n.startswith('Y1C') else ""
        o.append(f"  rw [{en}, {n[:2]}CE{n[3:7]}_eval, {u}M482E_e1, M482E_e2, M482E_e3, M482E_e4]")
    else:
        o.append(f"  simp only [{en}, E.eval, {YV}, {CAST}] <;> " + (f"unfold {n} <;> " if not (n.startswith('piv_') or n in ('NA', 'NB')) else "") + "ring")
    return Pl
for n in names: mirror(o, n, LIN[n])
o += [f"end {M}", ""]; files[M] = o
# ---------------- bridge modules ----------------
X_ = BM.X
def topoly(p): return sp.Poly(BM.tosym(p), *X_, domain='QQ')
Lsym = {n: topoly(p) for n, p in LINP.items()}
sol = sp.solve([Lsym[n].as_expr() for n in names], X_[26:], dict=True)[0]
Mx = {}
lam_syms = sp.symbols(f'm0:{len(names)}')
for x in X_[26:]:
    T = sp.expand(x - sol[x])
    comb = sum(ls * Lsym[n].as_expr() for ls, n in zip(lam_syms, names))
    s = sp.solve(sp.Poly(sp.expand(comb - T), *X_).coeffs(), lam_syms, dict=True); assert len(s) == 1
    Mx[x] = {n: s[0].get(ls, 0) for ls, n in zip(lam_syms, names)}
def reduce_lin(Pp):
    rest = sp.expand(Pp.as_expr()); h = {n: 0 for n in names}
    for x in X_[26:]:
        T = sp.expand(x - sol[x]); q, r = sp.div(rest, T, x)
        assert sp.expand(q * T + r - rest) == 0 and not r.has(x)
        rest = sp.expand(r)
        for n, mv in Mx[x].items():
            if mv: h[n] = sp.expand(h[n] + sp.expand(q) * mv)
    return h, rest
combo = {}
bmods = [orig[i:i + BPM] for i in range(0, len(orig), BPM)]
for bi, gs in enumerate(bmods):
    name = f"{P}B{bi}"
    o = ["import " + M, "import " + D] + HDR + ["open PEqualNP.Outside.L_gct_215 PEqualNP.Outside.L_gct_215.Br", "noncomputable section", f"namespace {name}", f"open RB {M} {D}",
         "variable (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)", ""]
    for g in gs:
        n = bmap[g][0]; G = {k: int(v) for k, v in gens[g].items()}
        o.append(f'#eval show IO Unit from do IO.println s!"B {g} {n} start {{← IO.monoMsNow}}"')
        Pl = mirror(o, n, ast_of(n))
        if n in ('NA', 'NB'):
            assert Pl == G, f'{n} literal differs'; combo[g] = (n, None, None)
        else:
            h, R = reduce_lin(topoly(Pl))
            lam = sp.cancel(R / topoly(G).as_expr()); assert lam.is_number and lam != 0, (g, lam)
            dens = [sp.denom(1 / lam)] + [sp.denom(cf) for hl in h.values() if hl != 0 for cf in sp.Poly(sp.expand(hl / lam), *X_).coeffs()]
            N = int(sp.ilcm(*dens)) if len(dens) > 1 else int(dens[0])
            a = sp.Rational(N) / lam; assert a.q == 1
            pairs = [(lit({0: int(a)}), f"P_{n}", f"z_{n}")]; npieces = 1
            tot = {k: int(a) * v for k, v in Pl.items()}
            for ln in names:
                if h[ln] == 0: continue
                cf = {key(m): Fraction(int(sp.numer(v)), int(sp.denom(v))) for m, v in sp.Poly(sp.expand(-h[ln] * N / lam), *X_, domain='QQ').terms()}
                assert all(v.denominator == 1 for v in cf.values())
                cfi = {k: int(v) for k, v in cf.items()}
                pairs.append((lit(cfi), f"P_{ln}", f"z_{ln}")); npieces += len(cfi)
                for k1, v1 in cfi.items():
                    for k2, v2 in LINP[ln].items(): tot[k1 + k2] = tot.get(k1 + k2, 0) + v1 * v2
            assert {k: v for k, v in tot.items() if v} == {k: N * v for k, v in G.items()}, f'combo G{g}'
            o.append(f"theorem kG{g} : RF.checkCombF {NV} {npieces} [{', '.join(f'({cf}, {pn})' for cf, pn, _ in pairs)}] (scl {N} {D}.G{g}) = true := by decide +kernel")
            combo[g] = (n, N, [z for _, _, z in pairs])
        o.append(f'#eval show IO Unit from do IO.println s!"B {g} end {{← IO.monoMsNow}}"')
    o += [f"end {name}", ""]; files[name] = o
# ---------------- top ----------------
Lm = P + 'L'
o = [f"import {m}" for m in files if m not in (D, M)] + HDR[:1] + ["open PEqualNP.Outside.L_gct_215 PEqualNP.Outside.L_gct_215.Br", "noncomputable section", f"namespace {Lm}", f"open RB {M} {D}", ""]
hyp = ("(A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)\n"
       "    (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)\n"
       "    (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))\n"
       "    (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))\n"
       "    (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)\n    (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0)")
y = "(yv A1 A2 B1 B2 l p q)"
if LEAF: o.append(f"theorem leaf {hyp} : False := by")
else: o.append(f"theorem fact{target}_of_leaf {hyp} :\n    RK.eval {y} {NV} {D}.G{target} = 0 := by")
o.append("  have hall := hB_all A1 A2 B1 B2 l p q hB")
o.append("  have hL : LNcoef A1 A2 B1 B2 l p q := hall.1")
lnorder = ['cWc1','cWc2','cWc3','cWc4'] + [f'pQc{i}' for i in range(1, 11)] + sum(([f'Q1u{u}c1', f'Q1u{u}c2'] + [f'R1u{u}c{k}' for k in range(1, 8)] for u in range(3)), [])
o.append("  unfold LNcoef at hL")
o.append("  obtain ⟨" + ', '.join('h_' + x for x in lnorder) + "⟩ := hL")
o.append("  obtain ⟨" + ', '.join('h_pRC' + m for m in B.MONOS_PR) + "⟩ := hall.2.1")
o.append("  obtain ⟨" + ', '.join('h_yWC' + m for m in B.MONOS_YW) + "⟩ := hall.2.2.1")
for i in sorted({int(n[-1]) for n in srcs if n.startswith('Y1C')}):
    o.append("  obtain ⟨" + ', '.join(f'h_Y1C{m}_u{i}' for m in B.MONOS) + f"⟩ := hall.2.2.2 {i}")
o.append("  obtain ⟨" + ', '.join('h_' + n for n in names if n.startswith('piv_')) + "⟩ := hp")
o.append("  have h_NA : (1 - A1 1 2 - A2 1 2)⁻¹ * (1 - A1 1 2 - A2 1 2) - 1 = 0 := by rw [inv_mul_cancel₀ hNA]; ring")
o.append("  have h_NB : (1 - B1 2 1 - B2 2 1)⁻¹ * (1 - B1 2 1 - B2 2 1) - 1 = 0 := by rw [inv_mul_cancel₀ hNB]; ring")
bmod_of = {g: f"{P}B{bi}" for bi, gs in enumerate(bmods) for g in gs}
for n in names:
    hz = f"(by rw [{M}.v_{n} A1 A2 B1 B2 l p q, h_{n}]; ring)" if n.startswith('piv_') else f"(by rw [{M}.v_{n} A1 A2 B1 B2 l p q]; exact h_{n})"
    o.append(f"  have z_{n} : RK.eval {y} {NV} {M}.P_{n} = 0 := chk_zero {M}.k_{n} {hz}")
for g in orig:
    n, N, zs = combo[g]; bm = bmod_of[g]
    o.append(f"  have z_{n} : RK.eval {y} {NV} {bm}.P_{n} = 0 := chk_zero {bm}.k_{n} (by rw [{bm}.v_{n} A1 A2 B1 B2 l p q]; exact h_{n})")
    if N is None:
        o.append(f"  have h{g} : RK.eval {y} {NV} {D}.G{g} = 0 := z_{n}"); continue
    o.append(f"  have h{g} : RK.eval {y} {NV} {D}.G{g} = 0 := by")
    o.append(f"    refine zero_of_scl (N := {N}) (by decide) (RF.checkCombF_sound {bm}.kG{g} ?_)")
    o.append(f"    intro cg hcg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg")
    o.append(f"    rcases hcg with {'|'.join(['h'] * len(zs))} <;> subst h")
    o.append(f"    exacts [{', '.join(zs)}]")
fmod_of = {j: f"{P}F{mi}" for mi, js in enumerate(fmods) for j in js}
for j in facts:
    o.append(f"  have h{j} := {fmod_of[j]}.fact{j} {y} {' '.join('h%d' % g for g in deps[j])}")
if LEAF: o.append(f"  exact {P}X.final {y} {' '.join('h%d' % g for g in fdeps)}")
else: o.append(f"  exact h{target}")
o.append(f"#print axioms {Lm}.{'leaf' if LEAF else 'fact' + target + '_of_leaf'}")
o += [f"end {Lm}", ""]; files[Lm] = o
for nm, lines in files.items(): open(f'{nm}.lean', 'w').write('\n'.join(lines))
print('modules', list(files)); print('orig', len(orig), 'facts', len(facts), 'fmods', [(len(js), sum(prod[j] for j in js)) for js in fmods])
json.dump({'D': D, 'M': M, 'B': [f"{P}B{i}" for i in range(len(bmods))], 'F': [f"{P}F{i}" for i in range(len(fmods))],
           'X': (P + 'X') if LEAF else None, 'L': Lm, 'fmods': fmods, 'prod': prod}, open(f'{P}_plan.json', 'w'))
