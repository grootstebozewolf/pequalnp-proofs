import Mathlib

/- Scratch (t458u step 3, residual (0)): cubic-support lemma.  NOT committed.
   aH and G3 are verbatim copies of lean/PEqualNP/Outside/L_gct_215.lean line 8 and line 178
   (building L_gct_215 itself is killed by the 4 GiB anon-RSS watchdog on this box). -/
noncomputable section
open Finset
abbrev aH := Fin 5 → ℂ
def G3 (j : Fin 5) (x y z : aH) : ℂ := ∑ l, ∑ m, ∑ n, if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n

/-- `D_S`: sum of `x l * y m * z n` over `l, m, n ∈ S` pairwise distinct. -/
def Dsupp (S : Finset (Fin 5)) (x y z : aH) : ℂ :=
  ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, if l ≠ m ∧ l ≠ n ∧ m ≠ n then x l * y m * z n else 0

/-- The three rows are supported on the columns `S`. -/
def SupportedOn (S : Finset (Fin 5)) (x y z : aH) : Prop :=
  ∀ l, l ∉ S → x l = 0 ∧ y l = 0 ∧ z l = 0

lemma sum_eq_sum_of_support {S : Finset (Fin 5)} {f : Fin 5 → ℂ} (hf : ∀ l, l ∉ S → f l = 0) :
    ∑ l, f l = ∑ l ∈ S, f l :=
  (Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => hf l hl)).symm

/-- If the rows are supported on `S`, `G3 j` is the sum over `S` of the terms avoiding `j`. -/
lemma G3_eq_sum_S (S : Finset (Fin 5)) (x y z : aH) (h : SupportedOn S x y z) (j : Fin 5) :
    G3 j x y z =
      ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
        if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n := by
  simp only [G3]
  rw [sum_eq_sum_of_support (S := S) (f := fun l => ∑ m, ∑ n,
    if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [sum_eq_sum_of_support (S := S) (f := fun m => ∑ n,
      if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [sum_eq_sum_of_support (S := S) (f := fun n =>
        if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n)]
      intro n hn
      have := (h n hn).2.2
      simp [this]
    · intro m hm
      have := (h m hm).2.1
      simp [this]
  · intro l hl
    have := (h l hl).1
    simp [this]

/-- Cubic identity: if the rows are supported on `S` with `#S = 3`, then `G3 j = D_S` for `j ∉ S`
and `G3 j = 0` for `j ∈ S`. -/
lemma cubic_support_identity (S : Finset (Fin 5)) (hS : S.card = 3) (x y z : aH)
    (h : SupportedOn S x y z) (j : Fin 5) :
    G3 j x y z = if j ∈ S then 0 else Dsupp S x y z := by
  rw [G3_eq_sum_S S x y z h j]
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    -- three distinct elements of S \ {j}, but #(S.erase j) = 2
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    split_ifs with hc
    · rfl
    · push_neg at hc
      exfalso
      have hcard : (S.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj, hS]
      have hsub : ({l, m, n} : Finset (Fin 5)) ⊆ S.erase j := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨fun e => hc.1 e.symm, hl⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hc.2.1 e.symm, hm⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hc.2.2.1 e.symm, hn⟩
      have h3 : ({l, m, n} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc.2.2.2.1, hc.2.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hc.2.2.2.2.2]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      omega
  · rw [if_neg hj]
    simp only [Dsupp]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun m hm =>
      Finset.sum_congr rfl fun n hn => ?_
    have h1 : j ≠ l := fun e => hj (e ▸ hl)
    have h2 : j ≠ m := fun e => hj (e ▸ hm)
    have h3 : j ≠ n := fun e => hj (e ▸ hn)
    by_cases hd : l ≠ m ∧ l ≠ n ∧ m ≠ n
    · rw [if_neg (by tauto), if_pos hd]
    · rw [if_pos (by tauto), if_neg hd]


/-- The indicator vector of a set of columns. -/
def indic (T : Finset (Fin 5)) : aH := fun j => if j ∈ T then 1 else 0

/-- If `c • 1_{Sᶜ} ∈ span(1, η)` with `c ≠ 0`, and `#S = 3`, then `η` is constant on `S` and on `Sᶜ`. -/
lemma indicator_mem_span (S : Finset (Fin 5)) (hS : S.card = 3) (η : aH) (c : ℂ) (hc : c ≠ 0)
    (hmem : (fun j => c * indic Sᶜ j) ∈ Submodule.span ℂ {(1 : aH), η}) :
    (∀ a ∈ S, ∀ b ∈ S, η a = η b) ∧ (∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, η a = η b) := by
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hmem
  have hv : ∀ j, c * indic Sᶜ j = α + β * η j := by
    intro j
    have := congrFun hαβ j
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  have hcardc : Sᶜ.card = 2 := by rw [Finset.card_compl, hS]; simp
  -- evaluate the relation at a column outside S and at a column in S
  have hout : ∀ k ∈ Sᶜ, c = α + β * η k := by
    intro k hk
    have := hv k
    simpa [indic, hk] using this
  have hin : ∀ k ∈ S, (0 : ℂ) = α + β * η k := by
    intro k hk
    have := hv k
    simpa [indic, Finset.notMem_compl.mpr hk] using this
  have hβ : β ≠ 0 := by
    intro hβ0
    obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
    obtain ⟨k2, hk2⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have e1 := hout k1 hk1
    have e2 := hin k2 hk2
    rw [hβ0] at e1 e2
    exact hc (by linear_combination e1 - e2)
  refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · have e1 := hin a ha
    have e2 := hin b hb
    have : β * η a = β * η b := by linear_combination e2 - e1
    exact mul_left_cancel₀ hβ this
  · have e1 := hout a ha
    have e2 := hout b hb
    have : β * η a = β * η b := by linear_combination e2 - e1
    exact mul_left_cancel₀ hβ this

/-- **Cubic-support lemma.** `X` a set of triples of columns vectors supported on a 3-column set `S`;
if the cubic `G`-vector lies in `span(1, η)` for every element of `X`, and `D_S ≢ 0` on `X`,
then `η` is constant on `S` and on `Sᶜ`. -/
theorem cubic_support_lemma (S : Finset (Fin 5)) (hS : S.card = 3) (η : aH)
    (X : Set (aH × aH × aH))
    (hsupp : ∀ t ∈ X, SupportedOn S t.1 t.2.1 t.2.2)
    (hG : ∀ t ∈ X, (fun j => G3 j t.1 t.2.1 t.2.2) ∈ Submodule.span ℂ {(1 : aH), η})
    (hD : ∃ t ∈ X, Dsupp S t.1 t.2.1 t.2.2 ≠ 0) :
    (∀ a ∈ S, ∀ b ∈ S, η a = η b) ∧ (∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, η a = η b) := by
  obtain ⟨t, ht, hDt⟩ := hD
  have hvec : (fun j => G3 j t.1 t.2.1 t.2.2) = fun j => Dsupp S t.1 t.2.1 t.2.2 * indic Sᶜ j := by
    funext j
    rw [cubic_support_identity S hS t.1 t.2.1 t.2.2 (hsupp t ht) j]
    by_cases hj : j ∈ S
    · simp [hj, indic, Finset.mem_compl]
    · simp [hj, indic, Finset.mem_compl]
  have hmem := hG t ht
  rw [hvec] at hmem
  exact indicator_mem_span S hS η _ hDt hmem

#print axioms cubic_support_identity
#print axioms indicator_mem_span
#print axioms cubic_support_lemma
