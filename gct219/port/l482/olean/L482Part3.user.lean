/-
  Part 3 of P7gap: from the hypotheses of P7gap to hB (LA482 on V482).
  Status:
    * §1 (aA / cQm inverse) and §2 (LN uB-part → LA482): full proofs, NOT yet compiled.
      Cofactors are found and checked exactly in sympy against the definitions as pasted
      (Q1 / R1 / Y1 read as sums over ordered tuples of pairwise distinct indices).
    * §3 – §5: statements only (`sorry`), to be filled.
  Expected imports: L482Defs, SubDefs and the L_gct_215 scratch definitions (aC, aO, aD, U, W, ...).
-/

/-! ## §1  cQm is the exact inverse of aA (row by row) — no rescaling lemma needed -/

lemma aA_cQm (a : Fin 3 → Fin 5 → ℂ) : aA (fun p => cQm a p.1 p.2) = a := by
  funext r j
  simp only [aA, cQm, Fin.sum_univ_five]
  ring

lemma cQm_aA (v : bI) : cQm (aA v) = fun r j => v (r, j) := by
  funext r j
  simp only [aA, cQm, Fin.sum_univ_five]
  ring

/-! ## §2  uB-part of LN on the bottom rows  ⟹  LAc  (same cofactors for all three pairs)

  With bottom rows  t (r+1, j) = cQm V r j + lam :
    cs5 diff = Q1
    e5  diff = 3·lam·Q1 − ½·R1
    S1x diff = −Q1
    Q2x diff = 6·lam·Q1 − R1
    G3x diff = −6·lam²·Q1 + 2·lam·R1 − Y1
  The definitions are unfolded only after `linear_combination (norm := skip)`, so `simp`
  cannot reorient the hypotheses. -/

lemma uB_0 : uB 0 0 = 1 ∧ uB 0 1 = -1 ∧ uB 0 2 = 0 ∧ uB 0 3 = 0 ∧ uB 0 4 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
lemma uB_1 : uB 1 0 = 1 ∧ uB 1 1 = 0 ∧ uB 1 2 = -1 ∧ uB 1 3 = 0 ∧ uB 1 4 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
lemma uB_2 : uB 2 0 = 0 ∧ uB 2 1 = 0 ∧ uB 2 2 = 0 ∧ uB 2 3 = 1 ∧ uB 2 4 = -1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Unfold everything to polynomials in the entries of `V` and `lam`, then close with `ring`. -/
macro "l482_close" h1:ident h2:ident h3:ident : tactic => `(tactic| (
  simp (config := { decide := true }) only [Q1, R1, Y1, cs5, e5, S1x, rx, Q2x, G3x, cQm,
    uB_0.1, uB_0.2.1, uB_0.2.2.1, uB_0.2.2.2.1, uB_0.2.2.2.2,
    uB_1.1, uB_1.2.1, uB_1.2.2.1, uB_1.2.2.2.1, uB_1.2.2.2.2,
    uB_2.1, uB_2.2.1, uB_2.2.2.1, uB_2.2.2.2.1, uB_2.2.2.2.2,
    $h1:ident, $h2:ident, $h3:ident, Fin.sum_univ_five, Fin.isValue, ↓reduceIte]
  ring))

section
variable (V : Fin 3 → Fin 5 → ℂ) (lam : ℂ) (t : aC)
  (h1 : ∀ j, t (1, j) = cQm V 0 j + lam)
  (h2 : ∀ j, t (2, j) = cQm V 1 j + lam)
  (h3 : ∀ j, t (3, j) = cQm V 2 j + lam)
include h1 h2 h3

lemma LAc_10 (hQ : Q1 (uB 0) t = 0) (hR : R1 (uB 0) t = 0) (hY : Y1 (uB 0) t = 0) :
    LAc V 1 0 := by
  unfold LAc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 3 * lam * hQ - (1 / 2 : ℂ) * hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 6 * lam * hQ - hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -6 * lam ^ 2 * hQ + 2 * lam * hR - hY
    l482_close h1 h2 h3

lemma LAc_20 (hQ : Q1 (uB 1) t = 0) (hR : R1 (uB 1) t = 0) (hY : Y1 (uB 1) t = 0) :
    LAc V 2 0 := by
  unfold LAc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 3 * lam * hQ - (1 / 2 : ℂ) * hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 6 * lam * hQ - hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -6 * lam ^ 2 * hQ + 2 * lam * hR - hY
    l482_close h1 h2 h3

lemma LAc_43 (hQ : Q1 (uB 2) t = 0) (hR : R1 (uB 2) t = 0) (hY : Y1 (uB 2) t = 0) :
    LAc V 4 3 := by
  unfold LAc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 3 * lam * hQ - (1 / 2 : ℂ) * hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -hQ
    l482_close h1 h2 h3
  · linear_combination (norm := skip) 6 * lam * hQ - hR
    l482_close h1 h2 h3
  · linear_combination (norm := skip) -6 * lam ^ 2 * hQ + 2 * lam * hR - hY
    l482_close h1 h2 h3

lemma LA482_of_uB
    (h : ∀ m, Q1 (uB m) t = 0 ∧ R1 (uB m) t = 0 ∧ Y1 (uB m) t = 0) : LA482 V :=
  ⟨LAc_10 V lam t h1 h2 h3 (h 0).1 (h 0).2.1 (h 0).2.2,
   LAc_20 V lam t h1 h2 h3 (h 1).1 (h 1).2.1 (h 1).2.2,
   LAc_43 V lam t h1 h2 h3 (h 2).1 (h 2).2.1 (h 2).2.2⟩
end

/-- hB at one parameter point: only the uB-part of LN and only rows 1..3 of M482 are used.
    The lift data `p`, `q` and the value of `lc4 … l` play no role. -/
lemma LA482_of_LN_M482 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)
    (l p q : Fin 4 → ℂ) (m1 m2 n1 n2 : ℂ)
    (h : LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2)) :
    LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2) :=
  LA482_of_uB _ (lc4 m1 m2 n1 n2 l) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h.2.2.2.2

/-! ## §3  Reduce to i = 0 (3a) -/

/-- Swap rows 0 and i. Then `bH 0 (rowSwap i t) = bH i t`, since `iX i r = swap 0 i r.succ`. -/
def rowSwap (i : Fin 4) : aC ≃ₗ[ℂ] aC :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodCongr (Equiv.swap 0 i) (Equiv.refl (Fin 5)))

lemma aO_rowSwap (i : Fin 4) (M : aC) : aO (rowSwap i M) = aO M := by
  sorry -- reindex the sum over embeddings by `e ↦ e ∘ swap 0 i`; product reindex by the same swap

lemma bH_rowSwap (i : Fin 4) (t : aC) : bH 0 (rowSwap i t) = bH i t := by
  sorry -- funext p; unfold iX; cases on p.1; `Equiv.swap_apply_of_ne_of_ne` etc.

/-- P7gap at every i follows from P7gap at 0 (apply it to `L.map (rowSwap i)`).
    Transport: aD (aO_rowSwap, `1` is row-symmetric), aX, aZ, u, U, W (bH_rowSwap). -/
lemma P7gap_of_zero
    (h0 : ∀ {L : Submodule ℂ aC}, aD L → aX L = 7 → u L 0 = 3 →
      Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0 →
      (∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k) →
      Module.finrank ℂ (W L 0) = 5 →
      Module.finrank ℂ ((W L 0).map (aK {0,1,2})) = 3 →
      Module.finrank ℂ ((W L 0).map (aK {3,4})) = 3 → False)
    {L : Submodule ℂ aC} (hL : aD L) (h7 : aX L = 7) {i : Fin 4} (Z : u L i = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L i)
    (t : ∀ z ∈ eQ (U L i), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (e : Module.finrank ℂ (W L i) = 5)
    (rA : Module.finrank ℂ ((W L i).map (aK {0,1,2})) = 3)
    (rB : Module.finrank ℂ ((W L i).map (aK {3,4})) = 3) : False := by
  sorry

/-! ## §4  U is pinned; its row matrices lie in L (3b) -/

def rowZ (x : aH) : aC := fun p => if p.1 = 0 then x p.2 else 0

/-- From Z (dim U = 3), J (forces z 3 = z 4 on eQ U) and t (z 0 = z 1 = z 2):
    eQ U = span {(1,1,1,0,0), (0,0,0,1,1)}, hence U is cut out by two linear equations. -/
lemma U_eq {L : Submodule ℂ aC} (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (x : aH) : x ∈ U L 0 ↔ x 0 + x 1 + x 2 = 0 ∧ x 3 + x 4 = 0 := by
  sorry -- dim count: row 0 injective on aZ L 0; finrank eQ U = 5 - 3 = 2; containment + equal dims

lemma rowZ_mem {L : Submodule ℂ aC} (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (x : aH) (hx : x 0 + x 1 + x 2 = 0 ∧ x 3 + x 4 = 0) : rowZ x ∈ L := by
  sorry -- U_eq gives x ∈ (aZ L 0).map (row 0); the preimage in aZ L 0 is rowZ x

/-! ## §5  Parametrise L (3c), aD → LN (3d), assemble hB -/

/-- Index glue: `aK {0,1,2}` lands in `Fin 3 × Fin 3 → ℂ` as (column, row). -/
def toCI3 (A : Fin 3 → Fin 3 → ℂ) : cI 3 := fun p => A p.2 p.1

/-- 3c. Lift A1, A2 (kernel of the Q projection) and B1, B2 (kernel of the P projection) from W to L.
    Bottom rows: cQm (V_k) − c_k • 1 (§1 inverts aA); λ_k := −c_k.
    Row 0: subtract an element of aZ L 0 (§4) so it becomes p_k e₀ + q_k e₃.
    Part 1 (span identity) is carried along: 1 ∉ A ⊕ B is DegenCase. -/
lemma L_param {L : Submodule ℂ aC} (hL : aD L) (h7 : aX L = 7) (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (e : Module.finrank ℂ (W L 0) = 5)
    (rA : Module.finrank ℂ ((W L 0).map (aK {0,1,2})) = 3)
    (rB : Module.finrank ℂ ((W L 0).map (aK {3,4})) = 3) :
    ∃ (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ),
      (W L 0).map (aK {0,1,2}) = Submodule.span ℂ {toCI3 A1, toCI3 A2, fun _ => 1} ∧
      ∀ m1 m2 n1 n2, M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 ∈ L := by
  sorry

/-- Part 2 compatibility: renormalising (A1, A2) by a 2×2 change of basis keeps the
    parametrisation, with l, p, q transformed in their first two slots. Same for (B1, B2). -/
lemma M482_reparamA {L : Submodule ℂ aC} (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)
    (l p q : Fin 4 → ℂ) (a b c d : ℂ)
    (h : ∀ m1 m2 n1 n2, M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 ∈ L) :
    let tr : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun x => ![a * x 0 + b * x 1, c * x 0 + d * x 1, x 2, x 3]
    ∀ m1 m2 n1 n2, M482 (a • A1 + b • A2) (c • A1 + d • A2) B1 B2 (tr l) (tr p) (tr q) m1 m2 n1 n2 ∈ L := by
  sorry -- equals M482 A1 A2 … at (m1*a + m2*c, m1*b + m2*d, n1, n2): funext x; fin_cases; simp; ring

/-- 3d. Polarise aD against rowZ x (x ∈ U): affine in the rowZ coefficient, cubic in s.
    Coefficients of s'·s, s'·s², s'·s³ are Q1, R1, Y1 — fixed numeric weights at a finite grid.
    Cite the main-file lemma here if it already exists. -/
lemma LN_of_aD {L : Submodule ℂ aC} (hL : aD L)
    (hU : ∀ m, rowZ (uB m) ∈ L) {t : aC} (ht : t ∈ L) : LN t := by
  sorry

/-- hB for every parameter point, given the parametrisation (3c) and aD (3d, §2). -/
lemma hB_of_param {L : Submodule ℂ aC} (hL : aD L) (hU : ∀ m, rowZ (uB m) ∈ L)
    (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
    (hM : ∀ m1 m2 n1 n2, M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 ∈ L) :
    ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2) := fun m1 m2 n1 n2 =>
  LA482_of_LN_M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 (LN_of_aD hL hU (hM m1 m2 n1 n2))