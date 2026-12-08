#!/usr/bin/env python3
"""Line 482, t501u: coefficient extraction for hA (layer A) and hB (level LN), generic in the chart.

Generic model (same as mkextract.py): QQ[m1,m2,n1,n2, A1,A2,B1,B2,l,p,q]. Every component below is HOMOGENEOUS in
(m1,m2,n1,n2) of degree d; its coefficients are polynomials in the data only. Extraction uses the homogeneous grid
S_d = {s in N^4 : |s| = d} (#S_d = #monomials of degree d, unisolvent): c_alpha = sum_s W[alpha][s] * P(s), with W the
exact inverse of M[s][alpha] = s^alpha (computed with sympy over QQ and checked M*W = I, W*M = I).

Modes:
  python3 mkcoef.py stats                 term counts of every component (no Lean)
  python3 mkcoef.py hb  [OUT]             emit L482ExtractB.lean (hB part 1: cW (from L482Extract) + pQ + Q1/R1 of uB, 41 eqs)
  python3 mkcoef.py hb3 [OUT]             emit L482ExtractB_Y1.lean (hB part 2: Y1 of uB, 48 eqs; T at 4 GiB)
  python3 mkcoef.py ha  [OUT]             emit L482ExtractA.lean (hA part 1: cs5/e5/S1x/Q2x, 30 eqs)
  python3 mkcoef.py ha3 [OUT]             emit L482ExtractA_G3x.lean (hA part 2: G3x, 42 eqs; T at 4 GiB)
  python3 mkcoef.py prchunk [OUT]         emit the pR per-tuple-chunk experiment (one attempt, t501u G2)
  python3 mkcoef.py weights               print and verify the grid weights for d = 1..4
All Lean outputs are whole files, GENERATED, deterministic (two runs byte-identical).
"""
import os, sys, itertools, time
from fractions import Fraction
import sympy as sp
from sympy import QQ
from sympy.polys.rings import ring

HERE = os.path.dirname(os.path.abspath(__file__))
OLEAN = os.path.join(HERE, '..', 'olean')
R5, R4 = range(5), range(4)
dn = [f'A1_{r}_{c}' for r in range(3) for c in range(3)] + [f'A2_{r}_{c}' for r in range(3) for c in range(3)] \
   + [f'B1_{r}_{c}' for r in range(3) for c in range(2)] + [f'B2_{r}_{c}' for r in range(3) for c in range(2)] \
   + [f'l_{i}' for i in R4] + [f'p_{i}' for i in R4] + [f'q_{i}' for i in R4]
mn = ['m1', 'm2', 'n1', 'n2']
Rg, *G = ring(mn + dn, QQ)
g = dict(zip(mn + dn, G))
m1, m2, n1, n2 = G[:4]
Z0 = Rg.zero
lc = lambda nm: m1 * g[f'{nm}_0'] + m2 * g[f'{nm}_1'] + n1 * g[f'{nm}_2'] + n2 * g[f'{nm}_3']
V = [[m1 * g[f'A1_{r}_{c}'] + m2 * g[f'A2_{r}_{c}'] for c in range(3)] +
     [n1 * g[f'B1_{r}_{c}'] + n2 * g[f'B2_{r}_{c}'] for c in range(2)] for r in range(3)]
cQ = lambda a: [[a[r][j] - sum((a[r][k] for k in R5), Z0) * QQ(1, 3) for j in R5] for r in range(3)]
Zv = cQ(V)
t = [[lc('p'), Z0, Z0, lc('q'), Z0]] + [[Zv[r][j] + lc('l') for j in R5] for r in range(3)]
uB = [[1, -1, 0, 0, 0], [1, 0, -1, 0, 0], [0, 0, 0, 1, -1]]
dist = lambda *xs: len(set(xs)) == len(xs)

def pQ(): return sum((t[a][j] * t[b][l] for j in R5 for l in R5 if j != l for a in R4 for b in R4 if a < b), Z0)
def pR(): return sum((t[a][j] * t[b][l] * t[c][m] for j in R5 for l in R5 for m in R5 if dist(j, l, m) for a in R4 for b in R4 for c in R4 if a < b < c), Z0)
def yW(): return sum((t[0][j] * t[1][l] * t[2][m] * t[3][n] for j in R5 for l in R5 for m in R5 for n in R5 if dist(j, l, m, n)), Z0)
def Q1(x): return sum((x[j] * (t[1][l] + t[2][l] + t[3][l]) for j in R5 for l in R5 if j != l), Z0)
def R1(x): return sum((x[j] * (t[1][l] * t[2][m] + t[1][l] * t[3][m] + t[2][l] * t[3][m]) for j in R5 for l in R5 for m in R5 if dist(j, l, m)), Z0)
def Y1(x): return sum((x[j] * t[1][l] * t[2][m] * t[3][n] for j in R5 for l in R5 for m in R5 for n in R5 if dist(j, l, m, n)), Z0)
cs5 = lambda j: V[0][j] + V[1][j] + V[2][j]
e5 = lambda j: V[0][j] * V[1][j] + V[0][j] * V[2][j] + V[1][j] * V[2][j]
S1x = lambda j: sum((Zv[0][l] + Zv[1][l] + Zv[2][l] for l in R5 if l != j), Z0)
rx = lambda r, j: sum((Zv[r][l] for l in R5 if l != j), Z0)
Q2x = lambda j: rx(0, j) * rx(1, j) + rx(0, j) * rx(2, j) + rx(1, j) * rx(2, j) - sum((Zv[0][l] * Zv[1][l] + Zv[0][l] * Zv[2][l] + Zv[1][l] * Zv[2][l] for l in R5 if l != j), Z0)
G3x = lambda j: sum((Zv[0][l] * Zv[1][m] * Zv[2][n] for l in R5 for m in R5 for n in R5 if dist(j, l, m, n)), Z0)

MARGS = 'A1 A2 B1 B2 l p q m1 m2 n1 n2'
VARGS = 'A1 A2 B1 B2 m1 m2 n1 n2'
SIGB = '(A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)'
SIGA = '(A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)'
ARGB, ARGA = 'A1 A2 B1 B2 l p q', 'A1 A2 B1 B2'
PAIRS = ((1, 0), (2, 0), (4, 3))

# (lean name, degree, sympy builder, Lean LHS, kind, LN/LA access path for the assembled lemma)
def comps_hb(only=None):
    """only=None: pQ + Q1/R1/Y1 of uB; 'noY1': pQ + Q1/R1 (37 eqs); 'Y1': Y1 of uB 0..2 (48 eqs)."""
    out = [] if only == 'Y1' else [('pQ', 2, pQ, f'pQ (M482 {MARGS})', 'B', '.2.1')]
    for i in range(3):
        for nm, d, f, k in (('Q1', 1, Q1, '.1'), ('R1', 2, R1, '.2.1'), ('Y1', 3, Y1, '.2.2')):
            if (only == 'noY1' and nm == 'Y1') or (only == 'Y1' and nm != 'Y1'): continue
            out.append((f'{nm}u{i}', d, (lambda f=f, i=i: f(uB[i])), f'{nm} (uB {i}) (M482 {MARGS})', 'B', ('U', i, k)))
    return out
def comps_ha(only=None):
    """only=None: all 15; only='noG3x': cs5/e5/S1x/Q2x (30 eqs); only='G3x': the 3 G3x differences (42 eqs)."""
    out = []
    LApath = {(1, 0): '.1', (2, 0): '.2.1', (4, 3): '.2.2'}
    cpath = ['.1', '.2.1', '.2.2.1', '.2.2.2.1', '.2.2.2.2']
    for (j, k) in PAIRS:
        for ci, (nm, d, f, lean) in enumerate((('cs5', 1, cs5, 'cs5 (V482 {V}) {j}'), ('e5', 2, e5, 'e5 (V482 {V}) {j}'),
                                               ('S1x', 1, S1x, 'S1x (cQm (V482 {V})) {j}'), ('Q2x', 2, Q2x, 'Q2x (cQm (V482 {V})) {j}'),
                                               ('G3x', 3, G3x, 'G3x (cQm (V482 {V})) {j}'))):
            if (only == 'noG3x' and nm == 'G3x') or (only == 'G3x' and nm != 'G3x'): continue
            lhs = lean.format(V=VARGS, j=j) + ' - ' + lean.format(V=VARGS, j=k)
            out.append((f'LA{nm}_{j}{k}', d, (lambda f=f, j=j, k=k: f(j) - f(k)), lhs, 'A', (LApath[(j, k)], cpath[ci])))
    return out

def split(P):
    d = {}
    for mon, c in P.terms():
        assert sum(mon[:4]) >= 0
        d.setdefault(mon[:4], []).append((mon[4:], c))
    return d
def lean_poly(terms):
    out = []
    for mon, c in sorted(terms, key=lambda x: x[0], reverse=True):
        fs = []
        for nm, e in zip(dn, mon):
            if e:
                a, *ix = nm.split('_'); v = f'{a} ' + ' '.join(ix)
                fs.append(f'({v})' if e == 1 else f'({v}) ^ {e}')
        c = Fraction(int(c.numerator), int(c.denominator))
        out.append(' * '.join([f'({c.numerator}' + (f'/{c.denominator}' if c.denominator != 1 else '') + ' : ℂ)'] + fs))
    return ' + '.join(out) if out else '0'
def monos(d): return [a for a in itertools.product(range(d + 1), repeat=4) if sum(a) == d]
def mono_lean(mo):
    return ' * '.join(f'{v} ^ {e}' if e > 1 else v for v, e in zip(['m1', 'm2', 'n1', 'n2'], mo) if e)
_W = {}
def weights(d):
    """exact inverse of M[s][alpha] = s^alpha on the homogeneous grid; sympy-checked."""
    if d in _W: return _W[d]
    S = monos(d); A = sorted(monos(d), reverse=True)
    M = sp.Matrix([[sp.prod([sp.Integer(si) ** ai for si, ai in zip(s, a)]) for a in A] for s in S])
    Wm = M.inv()
    assert (M * Wm - sp.eye(len(S))).is_zero_matrix and (Wm * M - sp.eye(len(S))).is_zero_matrix
    W = {a: {s: Fraction(int(sp.fraction(Wm[i, k])[0]), int(sp.fraction(Wm[i, k])[1])) for k, s in enumerate(S)} for i, a in enumerate(A)}
    _W[d] = (S, A, W); return _W[d]
def frac_lean(f):
    return f'({f.numerator}' + (f'/{f.denominator}' if f.denominator != 1 else '') + ' : ℂ)'

HEAD = '''import {imports}
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa Finset Ac Ac.Av Ac.Af
/-
  GENERATED by mkcoef.py — do not edit.
  {banner}
  Elab.async false (file-wide): concurrent elaboration of the expand lemmas exceeded the 4 GiB rsswd cap
  (t501u first build, rc=137 at 51 s, RssAnon 4.23 GB); same fix as the LAc_* lemmas in L482Part3.
-/
set_option Elab.async false
set_option linter.unusedSimpArgs false
'''
FOOT = 'end Br\nend PEqualNP.Outside.L_gct_215\n'

def emit_component(nm, d, f, lhs, kind):
    P = f(); dd = split(P)
    assert all(sum(mo) == d for mo in dd), (nm, 'not homogeneous')
    sig, args = (SIGB, ARGB) if kind == 'B' else (SIGA, ARGA)
    mons = sorted(dd, reverse=True)
    names = [f'{nm}c{i+1}' for i in range(len(mons))]
    o = []
    for cn, mo in zip(names, mons):
        o.append(f'set_option linter.unusedVariables false in\n/-- coefficient of {mono_lean(mo)} in `{nm}`. -/\ndef {cn} {sig} : ℂ :=\n  {lean_poly(dd[mo])}')
    rhs = ' + '.join(f'{mono_lean(mo)} * {cn} {args}' for cn, mo in zip(names, mons)) if mons else '0'
    unf = ('M482, V482, cQm, lc4, Q1, R1, Y1, uB' if kind == 'B' else 'V482, cQm, cs5, e5, S1x, rx, Q2x, G3x')
    head = 'pQ, ' if nm == 'pQ' else ''
    o.append(f'''/-- `{nm}` is homogeneous of degree {d} in (m1, m2, n1, n2) with the coefficients above. -/
lemma {nm}_expand {sig} (m1 m2 n1 n2 : ℂ) :
    {lhs} = {rhs} := by
  simp only [{head}{unf}, {', '.join(names) + ', ' if names else ''}Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceLT, Fin.reduceEq]
  simp
  ring''')
    S, A, W = weights(d)
    pts = [s for s in S]
    hs = '\n'.join(f'  have e{k} := h {" ".join(str(x) for x in s)}' for k, s in enumerate(pts))
    rw = f'  simp only [{nm}_expand] at {" ".join(f"e{k}" for k in range(len(pts)))}'
    concl = ' ∧ '.join(f'{cn} {args} = 0' for cn in names) if names else 'True'
    lcs = []
    for cn, mo in zip(names, mons):
        terms = [f'{frac_lean(W[mo][s])} * e{k}' for k, s in enumerate(pts) if W[mo][s] != 0]
        lcs.append('by linear_combination ' + ' + '.join(terms))
    body = f'  exact ⟨{", ".join(lcs)}⟩' if len(lcs) > 1 else (f'  exact {lcs[0]}' if lcs else '  trivial')
    o.append(f'''/-- Extraction on the homogeneous grid |s| = {d} ({len(pts)} points; weights = exact inverse Vandermonde, sympy-checked in mkcoef.py). -/
lemma {nm}_extract {sig}
    (h : ∀ m1 m2 n1 n2 : ℂ, {lhs.replace("m1 m2 n1 n2", "m1 m2 n1 n2")} = 0) :
    {concl} := by
{hs}
{rw}
{body}''')
    return '\n'.join(o) + '\n', names, mons

def emit_file(which, path):
    if which == 'hb':
        comps, imports, banner, sig, args = comps_hb('noY1'), 'L482Extract', 'hB extraction (t501u R2/G2), part 1: pQ and Q1/R1 of uB 0..2 (cW is in L482Extract); 41 equations with cW.\n  Y1 of uB (48 eqs): L482ExtractB_Y1.lean (mode hb3), T at 4 GiB; pR, yW: see notes.', SIGB, ARGB
    elif which == 'hb3':
        comps, imports, banner, sig, args = comps_hb('Y1'), 'L482Defs\nimport P7mS1', 'hB extraction (t501u R2/G2), part 2: Y1 of uB 0..2; 48 equations. T at 4 GiB (expand lemma OOM), kept as the record.', SIGB, ARGB
    elif which == 'ha':
        comps, imports, banner, sig, args = comps_ha('noG3x'), 'L482Defs\nimport P7mS1', 'hA extraction (t501u R3/G2), part 1: the 12 cs5/e5/S1x/Q2x differences of LA482 (pairs (1,0),(2,0),(4,3)); 30 equations.\n  The 3 G3x differences (42 equations) are in L482ExtractA_G3x.lean (mode ha3): T at 4 GiB, see notes.', SIGA, ARGA
    else:
        comps, imports, banner, sig, args = comps_ha('G3x'), 'L482Defs\nimport P7mS1', 'hA extraction (t501u R3/G2), part 2: the 3 G3x differences of LA482; 42 equations. T at 4 GiB (expand lemma OOM), kept as the record.', SIGA, ARGA
    body, allnames = '', []
    for (nm, d, f, lhs, kind, path_) in comps:
        txt, names, _ = emit_component(nm, d, f, lhs, kind)
        body += txt; allnames.append((nm, names, path_))
    flat = [n for _, ns, _ in allnames for n in ns]
    if which in ('hb', 'hb3'):
        flat = ([] if which == 'hb3' else ['cWc1', 'cWc2', 'cWc3', 'cWc4']) + flat
        prop = 'LNcoef' if which == 'hb' else 'LNcoefY1'
        hyp = f'(h : ∀ m1 m2 n1 n2 : ℂ, LN (M482 {MARGS}))'
        haves = [] if which == 'hb3' else [f'  have xcW := cW_extract {args} (fun m1 m2 n1 n2 => (h m1 m2 n1 n2).1)']
        for nm, ns, pth in allnames:
            if pth == '.2.1':
                acc = '(h m1 m2 n1 n2).2.1'
            else:
                _, i, k = pth; acc = f'((h m1 m2 n1 n2).2.2.2.2 {i}){k}'
            haves.append(f'  have x{nm} := {nm}_extract {args} (fun m1 m2 n1 n2 => {acc})')
        groups = ([] if which == 'hb3' else [('cW', ['cWc1', 'cWc2', 'cWc3', 'cWc4'])]) + [(nm, ns) for nm, ns, _ in allnames]
        doc = ('cW, pQ and Q1/R1 of uB 0..2 of LN on every M482 point; Y1 of uB (LNcoefY1, separate module), pR and yW are NOT included (see notes).' if which == 'hb' else 'Y1 of uB 0..2 of LN on every M482 point.')
    else:
        prop = 'LAcoef' if which == 'ha' else 'LAcoefG3'
        hyp = f'(h : ∀ m1 m2 n1 n2 : ℂ, LA482 (V482 {VARGS}))'
        haves = []
        for nm, ns, (lp, cp) in allnames:
            haves.append(f'  have x{nm} := {nm}_extract {args} (fun m1 m2 n1 n2 => sub_eq_zero.mpr (h m1 m2 n1 n2){lp}{cp})')
        groups = [(nm, ns) for nm, ns, _ in allnames]
        doc = ('all nonzero coefficients of the 12 cs5/e5/S1x/Q2x LA482 differences on V482 (G3x part: LAcoefG3, separate module).' if which == 'ha' else 'all nonzero coefficients of the 3 G3x LA482 differences on V482.')
    def proj(n, i):
        return '' if n == 1 else ('.2' * i + ('.1' if i < n - 1 else ''))
    items = []
    for nm, ns in groups:
        for i, _ in enumerate(ns):
            items.append(f'x{nm}{proj(len(ns), i)}')
    conj = ' ∧\n    '.join(f'{n} {args} = 0' for n in flat)
    tail = f'''/-- {len(flat)} coefficient equations: {doc} -/
def {prop} {sig} : Prop :=
    {conj}
/-- Assembled extraction (t501u). -/
lemma {prop}_of {sig}
    {hyp} : {prop} {args} := by
{chr(10).join(haves)}
  unfold {prop}
  exact ⟨{", ".join(items)}⟩
'''
    prints = [f'{n}_expand' for n, _, _ in allnames] + [f'{n}_extract' for n, _, _ in allnames] + [f'{prop}_of']
    text = HEAD.format(imports=imports, banner=banner) + body + tail + FOOT + ''.join(f'#print axioms PEqualNP.Outside.L_gct_215.Br.{p}\n' for p in prints)
    with open(path, 'w', encoding='utf-8') as fh: fh.write(text)
    return len(flat)

def emit_prchunk(path):
    """pR(M482) = sum over the 60 injective (j,l,m) of chunk_jlm; each chunk is a sum over a<b<c of t(a,j) t(b,l) t(c,m).
    Step 1 (atoms): pR t = sum of the 60 chunks with t-entries opaque. Step 2: each chunk at M482 = explicit polynomial (60 small rings).
    Step 3: pR (M482) = sum_alpha m^alpha * pRc_alpha with pRc_alpha := sum of per-chunk coefficient defs (atoms)."""
    tuples = [(j, l, m) for j in R5 for l in R5 for m in R5 if dist(j, l, m)]
    o = []
    o.append('/-- pR chunk at index tuple (j,l,m) (t-entries kept abstract). -/\ndef pRk (t : aC) (j l m : Fin 5) : ℂ :=\n  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, if a < b ∧ b < c then t (a, j) * t (b, l) * t (c, m) else 0')
    sumk = ' + '.join(f'pRk t {j} {l} {m}' for (j, l, m) in tuples)
    o.append(f'''lemma pR_chunks (t : aC) : pR t = {sumk} := by
  simp only [pR, pRk, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceLT, Fin.reduceEq]
  simp
  ring''')
    allmons = sorted(monos(3), reverse=True)
    coefnames = {}
    for (j, l, m) in tuples:
        P = sum((t[a][j] * t[b][l] * t[c][m] for a in R4 for b in R4 for c in R4 if a < b < c), Z0)
        dd = split(P); ms = sorted(dd, reverse=True)
        names = []
        for mo in ms:
            cn = f'pRk{j}{l}{m}c' + ''.join(str(x) for x in mo)
            names.append(cn); coefnames.setdefault(mo, []).append(cn)
            o.append(f'set_option linter.unusedVariables false in\ndef {cn} {SIGB} : ℂ :=\n  {lean_poly(dd[mo])}')
        rhs = ' + '.join(f'{mono_lean(mo)} * {cn} {ARGB}' for cn, mo in zip(names, ms)) if ms else '0'
        o.append(f'''lemma pRk{j}{l}{m}_expand {SIGB} (m1 m2 n1 n2 : ℂ) :
    pRk (M482 {MARGS}) {j} {l} {m} = {rhs} := by
  simp only [pRk, M482, V482, cQm, lc4, {", ".join(names)}, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceLT, Fin.reduceEq]
  simp
  ring''')
    full = []
    for mo in allmons:
        ns = coefnames.get(mo, [])
        cn = 'pRc' + ''.join(str(x) for x in mo)
        full.append((cn, mo))
        o.append(f'def {cn} {SIGB} : ℂ :=\n  {" + ".join(f"{n} {ARGB}" for n in ns) if ns else "0"}')
    rhs = ' + '.join(f'{mono_lean(mo)} * {cn} {ARGB}' for cn, mo in full)
    exps = ', '.join(f'pRk{j}{l}{m}_expand' for (j, l, m) in tuples)
    o.append(f'''lemma pR_expand {SIGB} (m1 m2 n1 n2 : ℂ) :
    pR (M482 {MARGS}) = {rhs} := by
  rw [pR_chunks]
  simp only [{exps}, {", ".join(cn for cn, _ in full)}]
  ring''')
    text = HEAD.format(imports='L482Defs\nimport P7mS1', banner='pR per-tuple chunk experiment (t501u G2, one attempt at 4 GiB).') + '\n'.join(o) + '\n' + FOOT + \
        '#print axioms PEqualNP.Outside.L_gct_215.Br.pR_chunks\n#print axioms PEqualNP.Outside.L_gct_215.Br.pR_expand\n'
    with open(path, 'w', encoding='utf-8') as fh: fh.write(text)

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'stats':
        for nm, d, f, *_ in comps_hb() + comps_ha():
            P = f(); dd = split(P)
            print(nm, 'deg', d, 'nonzero coeffs', len(dd), 'terms', len(P), 'max', max((len(v) for v in dd.values()), default=0), flush=True)
    elif mode == 'weights':
        for d in (1, 2, 3, 4):
            S, A, W = weights(d); print('d', d, 'points', len(S), 'monomials', len(A), 'checked M*W = W*M = I')
    elif mode in ('hb', 'hb3', 'ha', 'ha3'):
        path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(OLEAN, {'hb': 'L482ExtractB.lean', 'hb3': 'L482ExtractB_Y1.lean', 'ha': 'L482ExtractA.lean', 'ha3': 'L482ExtractA_G3x.lean'}[mode])
        n = emit_file(mode, path); print('wrote', os.path.abspath(path), n, 'equations')
    elif mode == 'prchunk':
        path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'L482Expand_pRchunk.lean')
        emit_prchunk(path); print('wrote', os.path.abspath(path))
    else:
        sys.stderr.write(__doc__); sys.exit(2)
