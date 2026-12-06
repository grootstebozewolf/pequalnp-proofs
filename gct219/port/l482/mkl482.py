"""Deterministic generator, line-482 RED: L482Defs.lean (pure-algebra model), L482Stubs.lean (18 orbit charts;
hard orbits 1, 13, 14 split into 7x4 Rabinowitsch sub-charts), and m7/Port7m_r.lean (P7gap pinned + P7l482 wired into P7sV)."""
import itertools, sys
import os as _os
PORT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # .../gct219/port (repo-relative)
sys.path.insert(0, PORT + '/r0/xsl5/cs')
from csL import reps, Ppos, Qpos
HARD = (1, 13, 14)
OUT = PORT + '/l482/olean/'
HDR = 'open PEqualNP.Outside.L_gct_215\nnoncomputable section\nnamespace PEqualNP.Outside.L_gct_215\nnamespace Br\nopen Aa\n'
FTR = 'end Br\nend PEqualNP.Outside.L_gct_215\n'
defs = r'''import SubDefs
''' + HDR + r'''/-- v0 = m1•A1 + m2•A2 + n1•B1 + n2•B2 in aA coordinates (A_i on cols 0..2, B_i on cols 3,4). -/
def V482 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (m1 m2 n1 n2 : ℂ) (r : Fin 3) : Fin 5 → ℂ :=
  ![m1 * A1 r 0 + m2 * A2 r 0, m1 * A1 r 1 + m2 * A2 r 1, m1 * A1 r 2 + m2 * A2 r 2,
    n1 * B1 r 0 + n2 * B2 r 0, n1 * B1 r 1 + n2 * B2 r 1]
def lc4 (m1 m2 n1 n2 : ℂ) (x : Fin 4 → ℂ) : ℂ := m1 * x 0 + m2 * x 1 + n1 * x 2 + n2 * x 3
/-- level L = rowZ U_η + 4 lifts: row 0 = Σ (p_k e0 + q_k e3), rows 1..3 = cQ(v0) + Σ λ_k. -/
noncomputable def M482 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ) (m1 m2 n1 n2 : ℂ) : aC :=
  fun x => (![![lc4 m1 m2 n1 n2 p, 0, 0, lc4 m1 m2 n1 n2 q, 0],
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 0 j + lc4 m1 m2 n1 n2 l,
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 1 j + lc4 m1 m2 n1 n2 l,
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 2 j + lc4 m1 m2 n1 n2 l] : Fin 4 → Fin 5 → ℂ) x.1 x.2
def cs5 (V : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := V 0 j + V 1 j + V 2 j
def e5 (V : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := V 0 j * V 1 j + V 0 j * V 2 j + V 1 j * V 2 j
def S1x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := ∑ l, if l = j then 0 else Z 0 l + Z 1 l + Z 2 l
def rx (Z : Fin 3 → Fin 5 → ℂ) (r : Fin 3) (j : Fin 5) : ℂ := ∑ l, if l = j then 0 else Z r l
def Q2x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  rx Z 0 j * rx Z 1 j + rx Z 0 j * rx Z 2 j + rx Z 1 j * rx Z 2 j -
    ∑ l, if l = j then 0 else Z 0 l * Z 1 l + Z 0 l * Z 2 l + Z 1 l * Z 2 l
def G3x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  ∑ l, ∑ m, ∑ n, if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else Z 0 l * Z 1 m * Z 2 n
/-- layer A at one pair of columns: aV, e2 and S1, Q2, G3 of cQ(v0) agree. -/
def LAc (V : Fin 3 → Fin 5 → ℂ) (j k : Fin 5) : Prop :=
  cs5 V j = cs5 V k ∧ e5 V j = e5 V k ∧ S1x (cQm V) j = S1x (cQm V) k ∧ Q2x (cQm V) j = Q2x (cQm V) k ∧
    G3x (cQm V) j = G3x (cQm V) k
def LA482 (V : Fin 3 → Fin 5 → ℂ) : Prop := LAc V 1 0 ∧ LAc V 2 0 ∧ LAc V 4 3
''' + FTR
def piv(ch):
    (ra, ca), (rb, cb), (sa, ta), (sb, tb) = ch
    return (f'A1 {ra} {ca} = 1 ∧ A1 {rb} {cb} = 0 ∧ A2 {ra} {ca} = 0 ∧ A2 {rb} {cb} = 1 ∧ '
            f'B1 {sa} {ta-3} = 1 ∧ B1 {sb} {tb-3} = 0 ∧ B2 {sa} {ta-3} = 0 ∧ B2 {sb} {tb-3} = 1')
nm = lambda p: f'{p[0]}{p[1]}'
cn = lambda ch: '_'.join(nm(p) for p in ch)
BIN = '(A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)'
def hyps(ch):
    return (f'  (hp : {piv(ch)})\n  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))\n'
            f'  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))\n')
def ndA(ch): return f'(hNA : ∃ r c, ¬((r, c) = ({ch[0][0]}, {ch[0][1]}) ∨ (r, c) = ({ch[1][0]}, {ch[1][1]})) ∧ 1 - A1 r c - A2 r c ≠ 0)'
def ndB(ch): return f'(hNB : ∃ r c, ¬((r, c) = ({ch[2][0]}, {ch[2][1]-3}) ∨ (r, c) = ({ch[3][0]}, {ch[3][1]-3})) ∧ 1 - B1 r c - B2 r c ≠ 0)'
st = ['import L482Defs\n' + HDR]
for ci, ch in enumerate(reps):
    st.append(f'/-! chart orbit {ci}: pivots {ch} (CAS csLB.py/csLBc.py rep {ci}). -/')
    if ci not in HARD:
        st.append(f'/-- leaf (plain chart {ci}). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every\n  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/')
        st.append(f'lemma C482_{cn(ch)} {BIN}\n{hyps(ch)}  {ndA(ch)}\n  {ndB(ch)} : False := by\n  sorry\n'); continue
    subs = []
    for pa in [x for x in Ppos if x not in ch[:2]]:
        for pb in [x for x in Qpos if x not in ch[2:]]:
            s = f'S482_{cn(ch)}__{nm(pa)}_{nm(pb)}'; subs.append(s)
            st.append(f'/-- leaf (orbit {ci}, Rabinowitsch sub-chart N_A at {nm(pa)}, N_B at {nm(pb)}): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns\n  (pivots, {nm(pa)}) and of (B1, B2, J_Q) at (pivots, {nm(pb)}) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/')
            st.append(f'lemma {s} {BIN}\n{hyps(ch)}  (hNA : 1 - A1 {pa[0]} {pa[1]} - A2 {pa[0]} {pa[1]} ≠ 0)\n'
                      f'  (hNB : 1 - B1 {pb[0]} {pb[1]-3} - B2 {pb[0]} {pb[1]-3} ≠ 0) : False := by\n  sorry\n')
    pairs = [(pa, pb) for pa in [x for x in Ppos if x not in ch[:2]] for pb in [x for x in Qpos if x not in ch[2:]]]
    hh = '\n'.join(f'  (s{k} : 1 - A1 {pa[0]} {pa[1]} - A2 {pa[0]} {pa[1]} ≠ 0 → 1 - B1 {pb[0]} {pb[1]-3} - B2 {pb[0]} {pb[1]-3} ≠ 0 → False)' for k, (pa, pb) in enumerate(pairs))
    alts = '\n    '.join(f'| exact s{k} h h\'' for k in range(len(pairs)))
    st.append(f'/-- glue (covering) for orbit {ci}: the 28 Rabinowitsch sub-charts cover the chart; sorry-free, takes the sub-chart facts as hypotheses. -/\n'
              f'lemma G482_{cn(ch)} (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)\n  {ndA(ch)}\n  {ndB(ch)}\n{hh} : False := by\n'
              f'  obtain ⟨r, c, hrc, h⟩ := hNA\n  obtain ⟨r\', c\', hrc\', h\'⟩ := hNB\n'
              f'  fin_cases r <;> fin_cases c <;> fin_cases r\' <;> fin_cases c\' <;> simp at hrc hrc\' <;>\n  first\n    {alts}\n')
    args = ' '.join(f'({s} A1 A2 B1 B2 l p q hp hA hB)' for s in subs)
    st.append(f'lemma C482_{cn(ch)} {BIN}\n{hyps(ch)}  {ndA(ch)}\n  {ndB(ch)} : False :=\n  G482_{cn(ch)} A1 A2 B1 B2 hNA hNB {args}\n')
st.append(FTR)
names = [l.split()[1] for x in st for l in x.split('\n') if l.startswith('lemma ')]
st.append('\n'.join(f'#print axioms PEqualNP.Outside.L_gct_215.Br.{n}' for n in names) + '\n')
import json; json.dump({'map': [(ci, cn(ch), ('S482_' + cn(ch) + '__*' if ci in HARD else 'C482_' + cn(ch))) for ci, ch in enumerate(reps)]}, open(PORT + '/l482/stubmap.json', 'w'), indent=0)
BRIDGE = 'import L482Stubs\n' + HDR + r"""/-- rank-3 bridge, chart form (P side). If (A1, A2) is normalised at the pivots (hp) and span{A1, A2, J_P} has rank 3
  (J_P = all-ones on cols 0..2), then some non-pivot entry has 1 - A1 - A2 ≠ 0 (= hNA of the leaves). -/
lemma bridgeA (A1 A2 : Fin 3 → Fin 3 → ℂ) {ra ca rb cb : Fin 3}
    (hp : A1 ra ca = 1 ∧ A1 rb cb = 0 ∧ A2 ra ca = 0 ∧ A2 rb cb = 1)
    (h : Module.finrank ℂ (Submodule.span ℂ ({A1, A2, fun _ _ => 1} : Set (Fin 3 → Fin 3 → ℂ))) = 3) :
    ∃ r c, ¬((r, c) = (ra, ca) ∨ (r, c) = (rb, cb)) ∧ 1 - A1 r c - A2 r c ≠ 0 := by
  by_contra H
  push Not at H
  have hJ : (fun _ _ => (1:ℂ) : Fin 3 → Fin 3 → ℂ) = A1 + A2 := by
    funext r c
    by_cases h1 : (r, c) = (ra, ca)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp [hp.1, hp.2.2.1]
    · by_cases h2 : (r, c) = (rb, cb)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        simp [hp.2.1, hp.2.2.2]
      · have := H r c (by tauto)
        simp only [Pi.add_apply]
        linear_combination this
  have hs : Submodule.span ℂ ({A1, A2, fun _ _ => 1} : Set (Fin 3 → Fin 3 → ℂ)) =
      Submodule.span ℂ ((({A1, A2} : Finset (Fin 3 → Fin 3 → ℂ)) : Set (Fin 3 → Fin 3 → ℂ))) := by
    rw [hJ]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · exact Submodule.span_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
  have hle : Module.finrank ℂ (Submodule.span ℂ ((({A1, A2} : Finset (Fin 3 → Fin 3 → ℂ)) : Set (Fin 3 → Fin 3 → ℂ)))) ≤ 2 :=
    le_trans (finrank_span_finset_le_card (R := ℂ) ({A1, A2} : Finset (Fin 3 → Fin 3 → ℂ))) Finset.card_le_two
  rw [hs] at h
  omega
/-- rank-3 bridge, chart form (Q side), analogous to bridgeA. -/
lemma bridgeB (B1 B2 : Fin 3 → Fin 2 → ℂ) {sa ta sb tb : _}
    (hp : B1 sa ta = 1 ∧ B1 sb tb = 0 ∧ B2 sa ta = 0 ∧ B2 sb tb = 1)
    (h : Module.finrank ℂ (Submodule.span ℂ ({B1, B2, fun _ _ => 1} : Set (Fin 3 → Fin 2 → ℂ))) = 3) :
    ∃ r c, ¬((r, c) = (sa, ta) ∨ (r, c) = (sb, tb)) ∧ 1 - B1 r c - B2 r c ≠ 0 := by
  by_contra H
  push Not at H
  have hJ : (fun _ _ => (1:ℂ) : Fin 3 → Fin 2 → ℂ) = B1 + B2 := by
    funext r c
    by_cases h1 : (r, c) = (sa, ta)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp [hp.1, hp.2.2.1]
    · by_cases h2 : (r, c) = (sb, tb)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        simp [hp.2.1, hp.2.2.2]
      · have := H r c (by tauto)
        simp only [Pi.add_apply]
        linear_combination this
  have hs : Submodule.span ℂ ({B1, B2, fun _ _ => 1} : Set (Fin 3 → Fin 2 → ℂ)) =
      Submodule.span ℂ ((({B1, B2} : Finset (Fin 3 → Fin 2 → ℂ)) : Set (Fin 3 → Fin 2 → ℂ))) := by
    rw [hJ]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · exact Submodule.span_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
  have hle : Module.finrank ℂ (Submodule.span ℂ ((({B1, B2} : Finset (Fin 3 → Fin 2 → ℂ)) : Set (Fin 3 → Fin 2 → ℂ)))) ≤ 2 :=
    le_trans (finrank_span_finset_le_card (R := ℂ) ({B1, B2} : Finset (Fin 3 → Fin 2 → ℂ))) Finset.card_le_two
  rw [hs] at h
  omega
/-- the leaf nonvanishing form IS the 3×3 minor of (A1; A2; J) at columns (pa, pb, x) in the chart. -/
lemma min3_eq (a1 a2 b1 b2 x1 x2 : ℂ) (h1 : a1 = 1) (h2 : a2 = 0) (h3 : b1 = 0) (h4 : b2 = 1) :
    Matrix.det !![a1, a2, x1; b1, b2, x2; 1, 1, 1] = 1 - x1 - x2 := by
  rw [Matrix.det_fin_three]; simp [h1, h2, h3, h4]; ring
""" + FTR + '\n#print axioms PEqualNP.Outside.L_gct_215.Br.bridgeA\n#print axioms PEqualNP.Outside.L_gct_215.Br.bridgeB\n#print axioms PEqualNP.Outside.L_gct_215.Br.min3_eq\n'
open(OUT + 'L482Defs.lean', 'w').write(defs)
open(OUT + 'L482Bridge.lean', 'w').write(BRIDGE)
open(OUT + 'L482Stubs.lean', 'w').write('\n'.join(st))
# RED main from the Step-0 thin main
M = open(PORT + '/m7/Port7m_s.lean').read()
gap = r'''/-- line-482 gap core (RED): branch B = {0,1,2} of P7pN, both ranks 3. All hypotheses in scope at the call site. -/
lemma P7gap {L:Submodule ℂ aC} (hL:aD L) (h7:aX L=7) {i:Fin 4} (Z:u L i=3)
  (J:Pi.single 3 (1:ℂ)-Pi.single 4 1∈U L i)
  (t:∀z∈eQ (U L i),∀j∈({0,1,2}:Finset (Fin 5)),∀k∈({0,1,2}:Finset (Fin 5)),z j=z k)
  (e:Module.finrank ℂ (W L i)=5)
  (rA:Module.finrank ℂ ((W L i).map (aK {0,1,2}))=3)
  (rB:Module.finrank ℂ ((W L i).map (aK {3,4}))=3):False:=by
 sorry
/-- vZ counting hypothesis at old line 482: r{0,1,2} + r{3,4} ≤ dim W; the only non-bookkeeping case is P7gap. -/
lemma P7l482 {L:Submodule ℂ aC} (hL:aD L) (h7:aX L=7) {i:Fin 4} (Z:u L i=3)
  (J:Pi.single 3 (1:ℂ)-Pi.single 4 1∈U L i)
  (t:∀z∈eQ (U L i),∀j∈({0,1,2}:Finset (Fin 5)),∀k∈({0,1,2}:Finset (Fin 5)),z j=z k)
  (e:Module.finrank ℂ (W L i)=5)
  (w:Module.finrank ℂ ((W L i).map (aK {3,4}))≤3)
  (G:Module.finrank ℂ ((W L i).map (aK {0,1,2}))<4):
  Module.finrank ℂ ((W L i).map (aK {0,1,2}))+Module.finrank ℂ ((W L i).map (aK {3,4}))≤Module.finrank ℂ (W L i):=by
 rw[e];by_contra c;exact P7gap hL h7 Z J t e (by omega) (by omega)
'''
a, b = 'abbrev MidCase7u3', '    vZ (W L\' i) A (by rw[q];sorry)'
assert M.count(a) == 1 and M.count(b) == 1
M = M.replace('import P7mS3\n', 'import P7mS3\nimport L482Bridge\n', 1)
M = M.replace(a, gap + a).replace(b, '    vZ (W L\' i) A (by rw[q];exact P7l482 a N M J t e w G)')
M = M.replace('#print axioms Ac.Af.P7sV\n', '#print axioms Ac.Af.P7sV\n#print axioms Ac.Af.P7l482\n#print axioms Ac.Af.P7gap\n', 1)
open(PORT + '/m7/Port7m_r.lean', 'w').write(M)
print('stubs', sum(x.count('sorry') for x in st), 'main sorries', M.count('sorry'))
