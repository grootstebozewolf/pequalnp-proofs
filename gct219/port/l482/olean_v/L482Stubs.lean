import L482Defs
import GLL
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa

/-! chart orbit 0: pivots ((0, 0), (0, 1), (0, 3), (0, 4)) (CAS csLB.py/csLBc.py rep 0). -/
/-- leaf (plain chart 0). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_01_03_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 0 1 = 0 ∧ B2 0 0 = 0 ∧ B2 0 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 1: pivots ((0, 0), (0, 1), (0, 3), (1, 3)) (CAS csLB.py/csLBc.py rep 1). -/
/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 02, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__02_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 02, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__02_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 02, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__02_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 02, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__02_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 10, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__10_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 10, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__10_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 10, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__10_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 10, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__10_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 11, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 11) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__11_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 1 - A2 1 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 11, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 11) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__11_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 1 - A2 1 1 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 11, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 11) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__11_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 1 - A2 1 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 11, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 11) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__11_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 1 - A2 1 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 12, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__12_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 12, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__12_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 12, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__12_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 12, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__12_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 20, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__20_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 20, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__20_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 20, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__20_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 20, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__20_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 21, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__21_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 21, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__21_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 21, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__21_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 21, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__21_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 22, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__22_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 22, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__22_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 22, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__22_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 1, Rabinowitsch sub-chart N_A at 22, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_01_03_13__22_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- glue (covering) for orbit 1: the 28 Rabinowitsch sub-charts cover the chart; sorry-free, takes the sub-chart facts as hypotheses. -/
lemma G482_00_01_03_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0)
  (s0 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s1 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s2 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s3 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s4 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s5 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s6 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s7 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s8 : 1 - A1 1 1 - A2 1 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s9 : 1 - A1 1 1 - A2 1 1 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s10 : 1 - A1 1 1 - A2 1 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s11 : 1 - A1 1 1 - A2 1 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s12 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s13 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s14 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s15 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s16 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s17 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s18 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s19 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s20 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s21 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s22 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s23 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s24 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s25 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s26 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s27 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False) : False := by
  obtain ⟨r, c, hrc, h⟩ := hNA
  obtain ⟨r', c', hrc', h'⟩ := hNB
  fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp at hrc hrc' <;>
  first
    | exact s0 h h'
    | exact s1 h h'
    | exact s2 h h'
    | exact s3 h h'
    | exact s4 h h'
    | exact s5 h h'
    | exact s6 h h'
    | exact s7 h h'
    | exact s8 h h'
    | exact s9 h h'
    | exact s10 h h'
    | exact s11 h h'
    | exact s12 h h'
    | exact s13 h h'
    | exact s14 h h'
    | exact s15 h h'
    | exact s16 h h'
    | exact s17 h h'
    | exact s18 h h'
    | exact s19 h h'
    | exact s20 h h'
    | exact s21 h h'
    | exact s22 h h'
    | exact s23 h h'
    | exact s24 h h'
    | exact s25 h h'
    | exact s26 h h'
    | exact s27 h h'

lemma C482_00_01_03_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False :=
  G482_00_01_03_13 A1 A2 B1 B2 hNA hNB (S482_00_01_03_13__02_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__02_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__02_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__02_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__10_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__10_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__10_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__10_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__11_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__11_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__11_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__11_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__12_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__12_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__12_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__12_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__20_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__20_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__20_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__20_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__21_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__21_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__21_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__21_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__22_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__22_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__22_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_01_03_13__22_24 A1 A2 B1 B2 l p q hp hA hB)

/-! chart orbit 2: pivots ((0, 0), (0, 1), (0, 3), (1, 4)) (CAS csLB.py/csLBc.py rep 2). -/
/-- leaf (plain chart 2). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_01_03_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 3: pivots ((0, 0), (0, 1), (1, 3), (1, 4)) (CAS csLB.py/csLBc.py rep 3). -/
/-- leaf (plain chart 3). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_01_13_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 1 0 = 1 ∧ B1 1 1 = 0 ∧ B2 1 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (1, 0) ∨ (r, c) = (1, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 4: pivots ((0, 0), (0, 1), (1, 3), (2, 3)) (CAS csLB.py/csLBc.py rep 4). -/
/-- leaf (plain chart 4). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_01_13_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 1 0 = 1 ∧ B1 2 0 = 0 ∧ B2 1 0 = 0 ∧ B2 2 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (1, 0) ∨ (r, c) = (2, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 5: pivots ((0, 0), (0, 1), (1, 3), (2, 4)) (CAS csLB.py/csLBc.py rep 5). -/
/-- leaf (plain chart 5). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_01_13_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 0 1 = 0 ∧ A2 0 0 = 0 ∧ A2 0 1 = 1 ∧ B1 1 0 = 1 ∧ B1 2 1 = 0 ∧ B2 1 0 = 0 ∧ B2 2 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (1, 0) ∨ (r, c) = (2, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 6: pivots ((0, 0), (1, 0), (0, 3), (0, 4)) (CAS csLB.py/csLBc.py rep 6). -/
/-- leaf (plain chart 6). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_03_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 0 0 = 1 ∧ B1 0 1 = 0 ∧ B2 0 0 = 0 ∧ B2 0 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 7: pivots ((0, 0), (1, 0), (0, 3), (1, 3)) (CAS csLB.py/csLBc.py rep 7). -/
/-- leaf (plain chart 7). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_03_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 8: pivots ((0, 0), (1, 0), (0, 3), (1, 4)) (CAS csLB.py/csLBc.py rep 8). -/
/-- leaf (plain chart 8). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_03_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 9: pivots ((0, 0), (1, 0), (0, 3), (2, 3)) (CAS csLB.py/csLBc.py rep 9). -/
/-- leaf (plain chart 9). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_03_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 0 0 = 1 ∧ B1 2 0 = 0 ∧ B2 0 0 = 0 ∧ B2 2 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (2, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 10: pivots ((0, 0), (1, 0), (0, 3), (2, 4)) (CAS csLB.py/csLBc.py rep 10). -/
/-- leaf (plain chart 10). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_03_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 0 0 = 1 ∧ B1 2 1 = 0 ∧ B2 0 0 = 0 ∧ B2 2 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (2, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 11: pivots ((0, 0), (1, 0), (2, 3), (2, 4)) (CAS csLB.py/csLBc.py rep 11). -/
/-- leaf (plain chart 11). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_10_23_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 0 = 0 ∧ A2 0 0 = 0 ∧ A2 1 0 = 1 ∧ B1 2 0 = 1 ∧ B1 2 1 = 0 ∧ B2 2 0 = 0 ∧ B2 2 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (2, 0) ∨ (r, c) = (2, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 12: pivots ((0, 0), (1, 1), (0, 3), (0, 4)) (CAS csLB.py/csLBc.py rep 12). -/
/-- leaf (plain chart 12). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_11_03_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 0 1 = 0 ∧ B2 0 0 = 0 ∧ B2 0 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (0, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 13: pivots ((0, 0), (1, 1), (0, 3), (1, 3)) (CAS csLB.py/csLBc.py rep 13). -/
/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 01, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__01_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 01, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__01_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 01, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__01_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 01, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__01_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 02, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__02_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 02, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__02_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 02, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__02_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 02, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__02_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 10, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__10_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 10, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__10_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 10, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__10_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 10, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__10_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 12, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__12_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 12, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__12_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 12, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__12_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 12, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__12_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  exact GLL.leaf A1 A2 B1 B2 l p q hp hA hB hNA hNB

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 20, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__20_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 20, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__20_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 20, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__20_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 20, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__20_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 21, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__21_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 21, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__21_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 21, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__21_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 21, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__21_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 22, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__22_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 22, N_B at 14): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 14) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__22_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 1 1 - B2 1 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 22, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__22_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 13, Rabinowitsch sub-chart N_A at 22, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_13__22_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- glue (covering) for orbit 13: the 28 Rabinowitsch sub-charts cover the chart; sorry-free, takes the sub-chart facts as hypotheses. -/
lemma G482_00_11_03_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0)
  (s0 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s1 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s2 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s3 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s4 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s5 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s6 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s7 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s8 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s9 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s10 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s11 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s12 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s13 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s14 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s15 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s16 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s17 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s18 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s19 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s20 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s21 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s22 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s23 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s24 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s25 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 1 1 - B2 1 1 ≠ 0 → False)
  (s26 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s27 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False) : False := by
  obtain ⟨r, c, hrc, h⟩ := hNA
  obtain ⟨r', c', hrc', h'⟩ := hNB
  fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp at hrc hrc' <;>
  first
    | exact s0 h h'
    | exact s1 h h'
    | exact s2 h h'
    | exact s3 h h'
    | exact s4 h h'
    | exact s5 h h'
    | exact s6 h h'
    | exact s7 h h'
    | exact s8 h h'
    | exact s9 h h'
    | exact s10 h h'
    | exact s11 h h'
    | exact s12 h h'
    | exact s13 h h'
    | exact s14 h h'
    | exact s15 h h'
    | exact s16 h h'
    | exact s17 h h'
    | exact s18 h h'
    | exact s19 h h'
    | exact s20 h h'
    | exact s21 h h'
    | exact s22 h h'
    | exact s23 h h'
    | exact s24 h h'
    | exact s25 h h'
    | exact s26 h h'
    | exact s27 h h'

lemma C482_00_11_03_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 0 = 0 ∧ B2 0 0 = 0 ∧ B2 1 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False :=
  G482_00_11_03_13 A1 A2 B1 B2 hNA hNB (S482_00_11_03_13__01_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__01_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__01_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__01_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__02_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__02_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__02_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__02_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__10_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__10_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__10_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__10_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__12_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__12_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__12_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__12_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__20_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__20_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__20_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__20_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__21_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__21_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__21_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__21_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__22_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__22_14 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__22_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_13__22_24 A1 A2 B1 B2 l p q hp hA hB)

/-! chart orbit 14: pivots ((0, 0), (1, 1), (0, 3), (1, 4)) (CAS csLB.py/csLBc.py rep 14). -/
/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 01, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__01_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 01, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__01_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 01, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__01_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 01, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 01) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__01_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 1 - A2 0 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 02, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__02_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 02, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__02_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 02, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__02_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 02, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 02) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__02_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 0 2 - A2 0 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 10, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__10_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 10, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__10_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 10, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__10_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 10, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 10) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__10_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 0 - A2 1 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 12, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__12_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 12, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__12_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 12, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__12_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 12, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 12) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__12_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 1 2 - A2 1 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 20, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__20_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 20, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__20_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 20, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__20_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 20, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 20) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__20_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 0 - A2 2 0 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 21, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__21_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 21, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__21_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 21, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__21_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 21, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 21) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__21_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 1 - A2 2 1 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 22, N_B at 04): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 04) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__22_04 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 0 1 - B2 0 1 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 22, N_B at 13): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 13) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__22_13 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 1 0 - B2 1 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 22, N_B at 23): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 23) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__22_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 0 - B2 2 0 ≠ 0) : False := by
  sorry

/-- leaf (orbit 14, Rabinowitsch sub-chart N_A at 22, N_B at 24): the rank pair is the 3×3 minor of (A1, A2, J_P) at columns
  (pivots, 22) and of (B1, B2, J_Q) at (pivots, 24) (L482Bridge.min3_eq); hp, hA, hB as for plain charts. -/
lemma S482_00_11_03_14__22_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : 1 - A1 2 2 - A2 2 2 ≠ 0)
  (hNB : 1 - B1 2 1 - B2 2 1 ≠ 0) : False := by
  sorry

/-- glue (covering) for orbit 14: the 28 Rabinowitsch sub-charts cover the chart; sorry-free, takes the sub-chart facts as hypotheses. -/
lemma G482_00_11_03_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ)
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0)
  (s0 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s1 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s2 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s3 : 1 - A1 0 1 - A2 0 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s4 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s5 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s6 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s7 : 1 - A1 0 2 - A2 0 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s8 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s9 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s10 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s11 : 1 - A1 1 0 - A2 1 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s12 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s13 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s14 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s15 : 1 - A1 1 2 - A2 1 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s16 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s17 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s18 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s19 : 1 - A1 2 0 - A2 2 0 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s20 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s21 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s22 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s23 : 1 - A1 2 1 - A2 2 1 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False)
  (s24 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 0 1 - B2 0 1 ≠ 0 → False)
  (s25 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 1 0 - B2 1 0 ≠ 0 → False)
  (s26 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 0 - B2 2 0 ≠ 0 → False)
  (s27 : 1 - A1 2 2 - A2 2 2 ≠ 0 → 1 - B1 2 1 - B2 2 1 ≠ 0 → False) : False := by
  obtain ⟨r, c, hrc, h⟩ := hNA
  obtain ⟨r', c', hrc', h'⟩ := hNB
  fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp at hrc hrc' <;>
  first
    | exact s0 h h'
    | exact s1 h h'
    | exact s2 h h'
    | exact s3 h h'
    | exact s4 h h'
    | exact s5 h h'
    | exact s6 h h'
    | exact s7 h h'
    | exact s8 h h'
    | exact s9 h h'
    | exact s10 h h'
    | exact s11 h h'
    | exact s12 h h'
    | exact s13 h h'
    | exact s14 h h'
    | exact s15 h h'
    | exact s16 h h'
    | exact s17 h h'
    | exact s18 h h'
    | exact s19 h h'
    | exact s20 h h'
    | exact s21 h h'
    | exact s22 h h'
    | exact s23 h h'
    | exact s24 h h'
    | exact s25 h h'
    | exact s26 h h'
    | exact s27 h h'

lemma C482_00_11_03_14 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 1 1 = 0 ∧ B2 0 0 = 0 ∧ B2 1 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False :=
  G482_00_11_03_14 A1 A2 B1 B2 hNA hNB (S482_00_11_03_14__01_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__01_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__01_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__01_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__02_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__02_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__02_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__02_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__10_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__10_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__10_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__10_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__12_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__12_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__12_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__12_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__20_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__20_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__20_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__20_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__21_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__21_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__21_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__21_24 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__22_04 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__22_13 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__22_23 A1 A2 B1 B2 l p q hp hA hB) (S482_00_11_03_14__22_24 A1 A2 B1 B2 l p q hp hA hB)

/-! chart orbit 15: pivots ((0, 0), (1, 1), (0, 3), (2, 3)) (CAS csLB.py/csLBc.py rep 15). -/
/-- leaf (plain chart 15). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_11_03_23 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 2 0 = 0 ∧ B2 0 0 = 0 ∧ B2 2 0 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (2, 0)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 16: pivots ((0, 0), (1, 1), (0, 3), (2, 4)) (CAS csLB.py/csLBc.py rep 16). -/
/-- leaf (plain chart 16). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_11_03_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 0 0 = 1 ∧ B1 2 1 = 0 ∧ B2 0 0 = 0 ∧ B2 2 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (2, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

/-! chart orbit 17: pivots ((0, 0), (1, 1), (2, 3), (2, 4)) (CAS csLB.py/csLBc.py rep 17). -/
/-- leaf (plain chart 17). Signature = full call-site supply via P7gap: hp (chart normalisation), hA (layer A), hB (level LN of every
  element of L), hNA/hNB (rank 3 on P and on Q, chart form of the 3×3 minor, see L482Bridge.min3_eq). A certificate may use a subset. -/
lemma C482_00_11_23_24 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ)
  (hp : A1 0 0 = 1 ∧ A1 1 1 = 0 ∧ A2 0 0 = 0 ∧ A2 1 1 = 1 ∧ B1 2 0 = 1 ∧ B1 2 1 = 0 ∧ B2 2 0 = 0 ∧ B2 2 1 = 1)
  (hA : ∀ m1 m2 n1 n2, LA482 (V482 A1 A2 B1 B2 m1 m2 n1 n2))
  (hB : ∀ m1 m2 n1 n2, LN (M482 A1 A2 B1 B2 l p q m1 m2 n1 n2))
  (hNA : ∃ r c, ¬((r, c) = (0, 0) ∨ (r, c) = (1, 1)) ∧ 1 - A1 r c - A2 r c ≠ 0)
  (hNB : ∃ r c, ¬((r, c) = (2, 0) ∨ (r, c) = (2, 1)) ∧ 1 - B1 r c - B2 r c ≠ 0) : False := by
  sorry

end Br
end PEqualNP.Outside.L_gct_215

#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_03_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__02_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__02_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__02_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__02_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__10_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__10_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__10_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__10_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__11_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__11_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__11_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__11_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__12_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__12_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__12_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__12_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__20_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__20_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__20_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__20_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__21_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__21_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__21_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__21_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__22_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__22_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__22_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_01_03_13__22_24
#print axioms PEqualNP.Outside.L_gct_215.Br.G482_00_01_03_13
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_03_13
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_03_14
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_13_14
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_13_23
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_01_13_24
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_03_04
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_03_13
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_03_14
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_03_23
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_03_24
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_10_23_24
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_03_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__01_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__01_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__01_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__01_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__02_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__02_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__02_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__02_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__10_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__10_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__10_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__10_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__12_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__12_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__12_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__12_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__20_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__20_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__20_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__20_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__21_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__21_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__21_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__21_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__22_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__22_14
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__22_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_13__22_24
#print axioms PEqualNP.Outside.L_gct_215.Br.G482_00_11_03_13
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_03_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__01_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__01_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__01_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__01_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__02_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__02_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__02_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__02_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__10_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__10_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__10_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__10_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__12_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__12_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__12_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__12_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__20_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__20_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__20_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__20_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__21_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__21_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__21_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__21_24
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__22_04
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__22_13
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__22_23
#print axioms PEqualNP.Outside.L_gct_215.Br.S482_00_11_03_14__22_24
#print axioms PEqualNP.Outside.L_gct_215.Br.G482_00_11_03_14
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_03_14
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_03_23
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_03_24
#print axioms PEqualNP.Outside.L_gct_215.Br.C482_00_11_23_24
