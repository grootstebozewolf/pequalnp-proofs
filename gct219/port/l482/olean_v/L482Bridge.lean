import L482Stubs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa
/-- rank-3 bridge, chart form (P side). If (A1, A2) is normalised at the pivots (hp) and span{A1, A2, J_P} has rank 3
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
end Br
end PEqualNP.Outside.L_gct_215

#print axioms PEqualNP.Outside.L_gct_215.Br.bridgeA
#print axioms PEqualNP.Outside.L_gct_215.Br.bridgeB
#print axioms PEqualNP.Outside.L_gct_215.Br.min3_eq
