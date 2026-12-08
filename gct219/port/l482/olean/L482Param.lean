import L482Part3
import DegenCase
open PEqualNP.Outside.L_gct_215
noncomputable section
/-
  L482Param (t509u, hand-written; NOT generated). Natural-coordinate parametrisation of L at line 482 and the DegenCase wiring.
  * aO_degen_shape / onesQ_not_mem_W: DegenCase wired at L level. If the Q-indicator (0,0,0,1,1 in every row) lay in W L 0,
    some t ∈ L would have bottom rows (a, a, a, a+1, a+1) (a = -c), and aD at s•t (oD closed form) is exactly the hypothesis of
    `degen_closed_false` (DegenCase.lean). As 1 ∈ W, this also excludes the P-indicator ("1 ∉ A ⊕ B", both sides).
  * resP / resQ: aA restricted to columns {0,1,2} / {3,4} in NATURAL column order. `aK S` uses `S.equivFin`, which is
    `Fintype.equivFin` = `Trunc.out` (Classical.choice): its column order is unspecified. finrank_map_aKP/Q: ranks agree.
  * L_param_nat: L_param with resP/resQ in place of aK in the two span identities; sorry-free.
  * t526u: `L_param` (statement restated: span identities on resP/resQ, hypotheses unchanged incl. the aK rank hypotheses)
    is derived from L_param_nat here; resP/resQ/finrank_map_aKP/Q moved to L482Part3 (hNA/hNB_of_L_param need them).
-/
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa Finset Ac Ac.Av Ac.Af

/-- closed form of aO (1 + s•t) for t with constant bottom rows (a on P columns, a+1 on Q columns). -/
lemma aO_degen_shape {t : aC} (a s : ℂ)
    (hb : ∀ r : Fin 3, ∀ j : Fin 5, t (r.succ, j) = ![a, a, a, a + 1, a + 1] j) :
    aO (1 + s • t) = (3 + s*(t (0,0) + t (0,1) + t (0,2))) * (12*(1+s*a)*(1+s*(a+1))*((1+s*a)+(1+s*(a+1))))
        + (2 + s*(t (0,3) + t (0,4))) * (6*(1+s*a)^2*((1+s*a)+3*(1+s*(a+1)))) := by
  have e : ∀ r : Fin 3, ∀ j : Fin 5, (s • t) (r.succ, j) = s * ![a, a, a, a + 1, a + 1] j := by
    intro r j; simp only [Pi.smul_apply, smul_eq_mul, hb]
  rw [oD]
  have E10 : (s • t) (1, 0) = s * a := e 0 0
  have E11 : (s • t) (1, 1) = s * a := e 0 1
  have E12 : (s • t) (1, 2) = s * a := e 0 2
  have E13 : (s • t) (1, 3) = s * (a + 1) := e 0 3
  have E14 : (s • t) (1, 4) = s * (a + 1) := e 0 4
  have E20 : (s • t) (2, 0) = s * a := e 1 0
  have E21 : (s • t) (2, 1) = s * a := e 1 1
  have E22 : (s • t) (2, 2) = s * a := e 1 2
  have E23 : (s • t) (2, 3) = s * (a + 1) := e 1 3
  have E24 : (s • t) (2, 4) = s * (a + 1) := e 1 4
  have E30 : (s • t) (3, 0) = s * a := e 2 0
  have E31 : (s • t) (3, 1) = s * a := e 2 1
  have E32 : (s • t) (3, 2) = s * a := e 2 2
  have E33 : (s • t) (3, 3) = s * (a + 1) := e 2 3
  have E34 : (s • t) (3, 4) = s * (a + 1) := e 2 4
  have F0 : (s • t) (0, 0) = s * t (0, 0) := rfl
  have F1 : (s • t) (0, 1) = s * t (0, 1) := rfl
  have F2 : (s • t) (0, 2) = s * t (0, 2) := rfl
  have F3 : (s • t) (0, 3) = s * t (0, 3) := rfl
  have F4 : (s • t) (0, 4) = s * t (0, 4) := rfl
  simp (config := {decide := true}) only [cW, pQ, pR, yW, vH, Fin.sum_univ_four, ite_true, ite_false, add_zero, zero_add,
    E10, E11, E12, E13, E14, E20, E21, E22, E23, E24, E30, E31, E32, E33, E34, F0, F1, F2, F3, F4]
  ring

/-- t509u (c) DegenCase wiring, L-level: the Q-indicator (equivalently the P-indicator, as 1 ∈ W) is never in W L 0 under aD. -/
lemma onesQ_not_mem_W {L : Submodule ℂ aC} (hL : aD L) :
    (fun p : Fin 3 × Fin 5 => ![(0:ℂ), 0, 0, 1, 1] p.2) ∉ W L 0 := by
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨t, ht, rfl⟩ := hz
  have hb : ∀ r : Fin 3, ∀ j : Fin 5, t (r.succ, j) = ![-c, -c, -c, -c + 1, -c + 1] j := by
    intro r j
    have := congrFun hyz (r, j)
    have hx : (bH 0 t) (r, j) = t (r.succ, j) := by
      simp [bH, iX, LinearMap.funLeft_apply]
    rw [Pi.add_apply, hx] at this
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    fin_cases j <;> simp at this ⊢ <;> linear_combination this
  apply degen_closed_false (-c) (t (0,0) + t (0,1) + t (0,2)) (t (0,3) + t (0,4))
  intro s
  rw [← aO_degen_shape (-c) s hb]
  exact hL _ (L.smul_mem s ht)

lemma resP_apply (v : bI) (c r : Fin 3) : resP v (c, r) = aA v r (Fin.castLE (by omega) c) := rfl
lemma resQ_apply (v : bI) (c : Fin 2) (r : Fin 3) : resQ v (c, r) = aA v r (Fin.natAdd 3 c) := rfl

lemma aA_eq_zero_of_res {v : bI} (hP : resP v = 0) (hQ : resQ v = 0) : v = 0 := by
  have h : ∀ r j, aA v r j = 0 := by
    intro r j
    fin_cases j
    · exact congrFun hP (0, r)
    · exact congrFun hP (1, r)
    · exact congrFun hP (2, r)
    · exact congrFun hQ (0, r)
    · exact congrFun hQ (1, r)
  funext p
  have c := congrFun (congrFun (cQm_aA v) p.1) p.2
  simp only [cQm, h, add_zero, zero_div, sub_zero] at c
  exact c.symm

/-- one level-L element per W-vector: bottom rows cQm (aA u) + lam, row 0 = p e0 + q e3 (row-0 fix via rowZ_mem). -/
def Nlift (V : Fin 3 → Fin 5 → ℂ) (lam p q : ℂ) : aC := fun x =>
  (![![p, 0, 0, q, 0], fun j => cQm V 0 j + lam, fun j => cQm V 1 j + lam, fun j => cQm V 2 j + lam] :
    Fin 4 → Fin 5 → ℂ) x.1 x.2

lemma lift_mem {L : Submodule ℂ aC} (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    {w : bI} (hw : w ∈ W L 0) : ∃ lam p q : ℂ, Nlift (aA w) lam p q ∈ L := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨τ, hτ, rfl⟩ := hz
  set P := τ (0, 0) + τ (0, 1) + τ (0, 2)
  set Q := τ (0, 3) + τ (0, 4)
  set x : aH := ![τ (0, 0) - P, τ (0, 1), τ (0, 2), τ (0, 3) - Q, τ (0, 4)] with hx
  have hxb : x 0 + x 1 + x 2 = 0 ∧ x 3 + x 4 = 0 := by
    constructor <;> simp [hx, P, Q]; ring
  refine ⟨-c, P, Q, ?_⟩
  have e : Nlift (aA (c • (1:bI) + bH 0 τ)) (-c) P Q = τ - rowZ x := by
    unfold Nlift
    simp only [cQm_aA]
    funext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;>
      simp [rowZ, hx, bH, iX, LinearMap.funLeft_apply, P, Q]
  rw [e]
  exact L.sub_mem hτ (rowZ_mem Z J t x hxb)

lemma M482_decomp (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ) (m1 m2 n1 n2 : ℂ) :
    M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 =
      m1 • Nlift (V482 A1 A2 B1 B2 1 0 0 0) (l 0) (p 0) (q 0) + m2 • Nlift (V482 A1 A2 B1 B2 0 1 0 0) (l 1) (p 1) (q 1) +
      n1 • Nlift (V482 A1 A2 B1 B2 0 0 1 0) (l 2) (p 2) (q 2) + n2 • Nlift (V482 A1 A2 B1 B2 0 0 0 1) (l 3) (p 3) (q 3) := by
  funext x
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;> simp [M482, Nlift, V482, cQm, lc4] <;> ring

lemma resP_one : resP (1 : bI) = fun _ => -3/2 := by
  funext p; simp [resP, aA, Fin.sum_univ_five]; norm_num
lemma resQ_one : resQ (1 : bI) = fun _ => -3/2 := by
  funext p; simp [resQ, aA, Fin.sum_univ_five]; norm_num

lemma range_three {M : Type*} (a b c : M) : Set.range ![a, b, c] = {a, b, c} := by
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Set.singleton_union]

/-- a 2-dim kernel gives an independent pair (generic). -/
lemma pair_of_ker {N : Type*} [AddCommGroup N] [Module ℂ N] (W' : Submodule ℂ bI) (f : bI →ₗ[ℂ] N)
    (h : Module.finrank ℂ (LinearMap.ker (f.domRestrict W')) = 2) :
    ∃ w0 w1 : bI, w0 ∈ W' ∧ w1 ∈ W' ∧ f w0 = 0 ∧ f w1 = 0 ∧
      ∀ a b : ℂ, a • w0 + b • w1 = 0 → a = 0 ∧ b = 0 := by
  have hm : (LinearMap.ker (f.domRestrict W')).map W'.subtype = W' ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_inf,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have h2 : Module.finrank ℂ (W' ⊓ LinearMap.ker f : Submodule ℂ bI) = 2 := by
    rw [← hm, Submodule.finrank_map_subtype_eq]; exact h
  let bX := Module.finBasisOfFinrankEq ℂ _ h2
  have m0 := (bX 0).2
  have m1 := (bX 1).2
  rw [Submodule.mem_inf, LinearMap.mem_ker] at m0 m1
  refine ⟨(bX 0 : bI), (bX 1 : bI), m0.1, m1.1, m0.2, m1.2, ?_⟩
  intro a b hab
  have li := Fintype.linearIndependent_iff.mp bX.linearIndependent ![a, b] (by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    simpa using hab)
  exact ⟨li 0, li 1⟩

/-- P side span identity, natural coordinates. -/
lemma span_resP {W' : Submodule ℂ bI} (hone : (1 : bI) ∈ W')
    (h1Q : (fun p : Fin 3 × Fin 5 => ![(0:ℂ), 0, 0, 1, 1] p.2) ∉ W')
    (hr : Module.finrank ℂ (W'.map resP) = 3)
    {w0 w1 : bI} (hw0 : w0 ∈ W') (hw1 : w1 ∈ W') (hq0 : resQ w0 = 0) (hq1 : resQ w1 = 0)
    (hli : ∀ a b : ℂ, a • w0 + b • w1 = 0 → a = 0 ∧ b = 0) :
    W'.map resP = Submodule.span ℂ {resP w0, resP w1, fun _ => 1} := by
  have hind : LinearIndependent ℂ ![resP w0, resP w1, (fun _ => 1 : cI 3)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    set v : bI := g 0 • w0 + g 1 • w1 + (-(2/3) * g 2) • (1 : bI) with hv
    have vW : v ∈ W' := W'.add_mem (W'.add_mem (W'.smul_mem _ hw0) (W'.smul_mem _ hw1)) (W'.smul_mem _ hone)
    have vP : ∀ r (c : Fin 3), aA v r (Fin.castLE (by omega) c) = 0 := by
      intro r c
      have e1 := congrFun hg (c, r)
      have e2 : resP v (c, r) = g 0 * resP w0 (c, r) + g 1 * resP w1 (c, r) + (-(2/3) * g 2) * (-3/2) := by
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul, resP_one]; rfl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1
      rw [← resP_apply, e2]; linear_combination e1
    have vQ : ∀ r (c : Fin 2), aA v r (Fin.natAdd 3 c) = g 2 := by
      intro r c
      have e2 : resQ v (c, r) = g 0 * resQ w0 (c, r) + g 1 * resQ w1 (c, r) + (-(2/3) * g 2) * (-3/2) := by
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul, resQ_one]; rfl
      rw [← resQ_apply, e2, hq0, hq1]; simp only [Pi.zero_apply]; ring
    have hvv : ∀ r j, v (r, j) = g 2 * ![(0:ℂ), 0, 0, 1, 1] j - 2/3 * g 2 := by
      intro r j
      have c := congrFun (congrFun (cQm_aA v) r) j
      rw [← c]
      have a0 : aA v r 0 = 0 := vP r 0
      have a1 : aA v r 1 = 0 := vP r 1
      have a2 : aA v r 2 = 0 := vP r 2
      have a3 : aA v r 3 = g 2 := vQ r 0
      have a4 : aA v r 4 = g 2 := vQ r 1
      fin_cases j <;> simp [cQm, a0, a1, a2, a3, a4] <;> ring
    have g2 : g 2 = 0 := by
      by_contra hne
      apply h1Q
      have : (fun p : Fin 3 × Fin 5 => ![(0:ℂ), 0, 0, 1, 1] p.2) = (g 2)⁻¹ • (v + (2/3 * g 2) • (1:bI)) := by
        funext p
        obtain ⟨r, j⟩ := p
        simp only [Pi.smul_apply, Pi.add_apply, hvv, smul_eq_mul, Pi.one_apply]
        field_simp
        ring
      rw [this]
      exact W'.smul_mem _ (W'.add_mem vW (W'.smul_mem _ hone))
    have v0 : g 0 • w0 + g 1 • w1 = 0 := by
      apply aA_eq_zero_of_res
      · rw [map_add, map_smul, map_smul]
        funext p
        have e1 := congrFun hg p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g2, zero_mul, add_zero] at e1 ⊢
        exact e1
      · rw [map_add, map_smul, map_smul, hq0, hq1, smul_zero, smul_zero, add_zero]
    obtain ⟨h0, h1⟩ := hli _ _ v0
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact g2
  have hspan : Module.finrank ℂ (Submodule.span ℂ ({resP w0, resP w1, fun _ => 1} : Set (cI 3))) = 3 := by
    rw [← range_three, finrank_span_eq_card hind]; simp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, hw0, rfl⟩
    · exact ⟨_, hw1, rfl⟩
    · refine ⟨(-(2/3) : ℂ) • (1 : bI), W'.smul_mem _ hone, ?_⟩
      rw [map_smul, resP_one]; funext p; simp only [Pi.smul_apply, smul_eq_mul]; norm_num
  · rw [hr, hspan]

/-- Q side span identity, natural coordinates. -/
lemma span_resQ {W' : Submodule ℂ bI} (hone : (1 : bI) ∈ W')
    (h1Q : (fun p : Fin 3 × Fin 5 => ![(0:ℂ), 0, 0, 1, 1] p.2) ∉ W')
    (hr : Module.finrank ℂ (W'.map resQ) = 3)
    {y0 y1 : bI} (hy0 : y0 ∈ W') (hy1 : y1 ∈ W') (hp0 : resP y0 = 0) (hp1 : resP y1 = 0)
    (hli : ∀ a b : ℂ, a • y0 + b • y1 = 0 → a = 0 ∧ b = 0) :
    W'.map resQ = Submodule.span ℂ {resQ y0, resQ y1, fun _ => 1} := by
  have hind : LinearIndependent ℂ ![resQ y0, resQ y1, (fun _ => 1 : cI 2)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    set v : bI := g 0 • y0 + g 1 • y1 + (-(2/3) * g 2) • (1 : bI) with hv
    have vW : v ∈ W' := W'.add_mem (W'.add_mem (W'.smul_mem _ hy0) (W'.smul_mem _ hy1)) (W'.smul_mem _ hone)
    have vQ : ∀ r (c : Fin 2), aA v r (Fin.natAdd 3 c) = 0 := by
      intro r c
      have e1 := congrFun hg (c, r)
      have e2 : resQ v (c, r) = g 0 * resQ y0 (c, r) + g 1 * resQ y1 (c, r) + (-(2/3) * g 2) * (-3/2) := by
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul, resQ_one]; rfl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1
      rw [← resQ_apply, e2]; linear_combination e1
    have vP : ∀ r (c : Fin 3), aA v r (Fin.castLE (by omega) c) = g 2 := by
      intro r c
      have e2 : resP v (c, r) = g 0 * resP y0 (c, r) + g 1 * resP y1 (c, r) + (-(2/3) * g 2) * (-3/2) := by
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul, resP_one]; rfl
      rw [← resP_apply, e2, hp0, hp1]; simp only [Pi.zero_apply]; ring
    have hvv : ∀ r j, v (r, j) = -(g 2 * ![(0:ℂ), 0, 0, 1, 1] j) := by
      intro r j
      have c := congrFun (congrFun (cQm_aA v) r) j
      rw [← c]
      have a0 : aA v r 0 = g 2 := vP r 0
      have a1 : aA v r 1 = g 2 := vP r 1
      have a2 : aA v r 2 = g 2 := vP r 2
      have a3 : aA v r 3 = 0 := vQ r 0
      have a4 : aA v r 4 = 0 := vQ r 1
      fin_cases j <;> simp [cQm, a0, a1, a2, a3, a4] <;> ring
    have g2 : g 2 = 0 := by
      by_contra hne
      apply h1Q
      have : (fun p : Fin 3 × Fin 5 => ![(0:ℂ), 0, 0, 1, 1] p.2) = (-(g 2))⁻¹ • v := by
        funext p
        obtain ⟨r, j⟩ := p
        simp only [Pi.smul_apply, hvv, smul_eq_mul]
        field_simp
      rw [this]
      exact W'.smul_mem _ vW
    have v0 : g 0 • y0 + g 1 • y1 = 0 := by
      apply aA_eq_zero_of_res
      · rw [map_add, map_smul, map_smul, hp0, hp1, smul_zero, smul_zero, add_zero]
      · rw [map_add, map_smul, map_smul]
        funext p
        have e1 := congrFun hg p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g2, zero_mul, add_zero] at e1 ⊢
        exact e1
    obtain ⟨h0, h1⟩ := hli _ _ v0
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact g2
  have hspan : Module.finrank ℂ (Submodule.span ℂ ({resQ y0, resQ y1, fun _ => 1} : Set (cI 2))) = 3 := by
    rw [← range_three, finrank_span_eq_card hind]; simp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, hy0, rfl⟩
    · exact ⟨_, hy1, rfl⟩
    · refine ⟨(-(2/3) : ℂ) • (1 : bI), W'.smul_mem _ hone, ?_⟩
      rw [map_smul, resQ_one]; funext p; simp only [Pi.smul_apply, smul_eq_mul]; norm_num
  · rw [hr, hspan]

lemma V482_of_P {w0 w1 y0 y1 : bI} (q0 : resQ w0 = 0) (r : Fin 3) (j : Fin 5) :
    V482 (fun r c => aA w0 r (Fin.castLE (by omega) c)) (fun r c => aA w1 r (Fin.castLE (by omega) c))
      (fun r c => aA y0 r (Fin.natAdd 3 c)) (fun r c => aA y1 r (Fin.natAdd 3 c)) 1 0 0 0 r j = aA w0 r j := by
  have a3 : aA w0 r 3 = 0 := congrFun q0 (0, r)
  have a4 : aA w0 r 4 = 0 := congrFun q0 (1, r)
  fin_cases j <;> simp [V482, a3, a4]

lemma V482_of_P2 {w0 w1 y0 y1 : bI} (q1 : resQ w1 = 0) (r : Fin 3) (j : Fin 5) :
    V482 (fun r c => aA w0 r (Fin.castLE (by omega) c)) (fun r c => aA w1 r (Fin.castLE (by omega) c))
      (fun r c => aA y0 r (Fin.natAdd 3 c)) (fun r c => aA y1 r (Fin.natAdd 3 c)) 0 1 0 0 r j = aA w1 r j := by
  have a3 : aA w1 r 3 = 0 := congrFun q1 (0, r)
  have a4 : aA w1 r 4 = 0 := congrFun q1 (1, r)
  fin_cases j <;> simp [V482, a3, a4]

lemma V482_of_Q {w0 w1 y0 y1 : bI} (p0 : resP y0 = 0) (r : Fin 3) (j : Fin 5) :
    V482 (fun r c => aA w0 r (Fin.castLE (by omega) c)) (fun r c => aA w1 r (Fin.castLE (by omega) c))
      (fun r c => aA y0 r (Fin.natAdd 3 c)) (fun r c => aA y1 r (Fin.natAdd 3 c)) 0 0 1 0 r j = aA y0 r j := by
  have a0 : aA y0 r 0 = 0 := congrFun p0 (0, r)
  have a1 : aA y0 r 1 = 0 := congrFun p0 (1, r)
  have a2 : aA y0 r 2 = 0 := congrFun p0 (2, r)
  fin_cases j <;> simp [V482, a0, a1, a2]

lemma V482_of_Q2 {w0 w1 y0 y1 : bI} (p1 : resP y1 = 0) (r : Fin 3) (j : Fin 5) :
    V482 (fun r c => aA w0 r (Fin.castLE (by omega) c)) (fun r c => aA w1 r (Fin.castLE (by omega) c))
      (fun r c => aA y0 r (Fin.natAdd 3 c)) (fun r c => aA y1 r (Fin.natAdd 3 c)) 0 0 0 1 r j = aA y1 r j := by
  have a0 : aA y1 r 0 = 0 := congrFun p1 (0, r)
  have a1 : aA y1 r 1 = 0 := congrFun p1 (1, r)
  have a2 : aA y1 r 2 = 0 := congrFun p1 (2, r)
  fin_cases j <;> simp [V482, a0, a1, a2]

/-- t509u: L_param in natural coordinates (resP/resQ instead of the choice-ordered aK). -/
lemma L_param_nat {L : Submodule ℂ aC} (hL : aD L) (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (e : Module.finrank ℂ (W L 0) = 5)
    (rA : Module.finrank ℂ ((W L 0).map (aK {0,1,2})) = 3)
    (rB : Module.finrank ℂ ((W L 0).map (aK {3,4})) = 3) :
    ∃ (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ),
      (W L 0).map resP = Submodule.span ℂ {toCI3 A1, toCI3 A2, fun _ => 1} ∧
      (W L 0).map resQ = Submodule.span ℂ {toCI2 B1, toCI2 B2, fun _ => 1} ∧
      ∀ m1 m2 n1 n2, M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 ∈ L := by
  have hrA : Module.finrank ℂ ((W L 0).map resP) = 3 := (finrank_map_aKP _).symm.trans rA
  have hrB : Module.finrank ℂ ((W L 0).map resQ) = 3 := (finrank_map_aKQ _).symm.trans rB
  have hX : Module.finrank ℂ (LinearMap.ker (resQ.domRestrict (W L 0))) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker (resQ.domRestrict (W L 0))
    rw [LinearMap.range_domRestrict] at this; omega
  have hY : Module.finrank ℂ (LinearMap.ker (resP.domRestrict (W L 0))) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker (resP.domRestrict (W L 0))
    rw [LinearMap.range_domRestrict] at this; omega
  obtain ⟨w0, w1, hw0, hw1, q0, q1, liw⟩ := pair_of_ker _ resQ hX
  obtain ⟨y0, y1, hy0, hy1, p0, p1, liy⟩ := pair_of_ker _ resP hY
  have hone : (1 : bI) ∈ W L 0 := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  obtain ⟨l1, a1, b1, h1⟩ := lift_mem Z J t hw0
  obtain ⟨l2, a2, b2, h2⟩ := lift_mem Z J t hw1
  obtain ⟨l3, a3, b3, h3⟩ := lift_mem Z J t hy0
  obtain ⟨l4, a4, b4, h4⟩ := lift_mem Z J t hy1
  refine ⟨fun r c => aA w0 r (Fin.castLE (by omega) c), fun r c => aA w1 r (Fin.castLE (by omega) c),
    fun r c => aA y0 r (Fin.natAdd 3 c), fun r c => aA y1 r (Fin.natAdd 3 c),
    ![l1, l2, l3, l4], ![a1, a2, a3, a4], ![b1, b2, b3, b4],
    span_resP hone (onesQ_not_mem_W hL) hrA hw0 hw1 q0 q1 liw,
    span_resQ hone (onesQ_not_mem_W hL) hrB hy0 hy1 p0 p1 liy, ?_⟩
  intro m1 m2 n1 n2
  rw [M482_decomp]
  have E1 := funext fun r => funext fun j => V482_of_P (w1 := w1) (y0 := y0) (y1 := y1) q0 r j
  have E2 := funext fun r => funext fun j => V482_of_P2 (w0 := w0) (y0 := y0) (y1 := y1) q1 r j
  have E3 := funext fun r => funext fun j => V482_of_Q (w0 := w0) (w1 := w1) (y1 := y1) p0 r j
  have E4 := funext fun r => funext fun j => V482_of_Q2 (w0 := w0) (w1 := w1) (y0 := y0) p1 r j
  rw [E1, E2, E3, E4]
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ h1) (L.smul_mem _ h2)) (L.smul_mem _ h3)) (L.smul_mem _ h4)

set_option linter.unusedVariables false in -- h7 is part of the (unchanged) interface, not needed by the proof
/-- 3c (t526u, restated): lift A1, A2 (kernel of the Q projection) and B1, B2 (kernel of the P projection) from W to L.
    Both span identities are on the natural-order restrictions `resP` / `resQ` (previously `aK {0,1,2}` / `aK {3,4}`, whose column
    order is choice-dependent); hypotheses are unchanged (rank hypotheses still stated with `aK`, as at the P7gap call site).
    `h7` is not used. "1 ∉ A ⊕ B" is `onesQ_not_mem_W` (DegenCase). -/
lemma L_param {L : Submodule ℂ aC} (hL : aD L) (h7 : aX L = 7) (Z : u L 0 = 3)
    (J : Pi.single 3 (1:ℂ) - Pi.single 4 1 ∈ U L 0)
    (t : ∀ z ∈ eQ (U L 0), ∀ j ∈ ({0,1,2} : Finset (Fin 5)), ∀ k ∈ ({0,1,2} : Finset (Fin 5)), z j = z k)
    (e : Module.finrank ℂ (W L 0) = 5)
    (rA : Module.finrank ℂ ((W L 0).map (aK {0,1,2})) = 3)
    (rB : Module.finrank ℂ ((W L 0).map (aK {3,4})) = 3) :
    ∃ (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ),
      (W L 0).map resP = Submodule.span ℂ {toCI3 A1, toCI3 A2, fun _ => 1} ∧
      (W L 0).map resQ = Submodule.span ℂ {toCI2 B1, toCI2 B2, fun _ => 1} ∧
      ∀ m1 m2 n1 n2, M482 A1 A2 B1 B2 l p q m1 m2 n1 n2 ∈ L :=
  L_param_nat hL Z J t e rA rB
end Br
end PEqualNP.Outside.L_gct_215
#print axioms PEqualNP.Outside.L_gct_215.Br.aO_degen_shape
#print axioms PEqualNP.Outside.L_gct_215.Br.onesQ_not_mem_W
#print axioms PEqualNP.Outside.L_gct_215.Br.resP_apply
#print axioms PEqualNP.Outside.L_gct_215.Br.resQ_apply
#print axioms PEqualNP.Outside.L_gct_215.Br.aA_eq_zero_of_res
#print axioms PEqualNP.Outside.L_gct_215.Br.Nlift
#print axioms PEqualNP.Outside.L_gct_215.Br.lift_mem
#print axioms PEqualNP.Outside.L_gct_215.Br.M482_decomp
#print axioms PEqualNP.Outside.L_gct_215.Br.resP_one
#print axioms PEqualNP.Outside.L_gct_215.Br.resQ_one
#print axioms PEqualNP.Outside.L_gct_215.Br.range_three
#print axioms PEqualNP.Outside.L_gct_215.Br.pair_of_ker
#print axioms PEqualNP.Outside.L_gct_215.Br.span_resP
#print axioms PEqualNP.Outside.L_gct_215.Br.span_resQ
#print axioms PEqualNP.Outside.L_gct_215.Br.V482_of_P
#print axioms PEqualNP.Outside.L_gct_215.Br.V482_of_P2
#print axioms PEqualNP.Outside.L_gct_215.Br.V482_of_Q
#print axioms PEqualNP.Outside.L_gct_215.Br.V482_of_Q2
#print axioms PEqualNP.Outside.L_gct_215.Br.L_param_nat
#print axioms PEqualNP.Outside.L_gct_215.Br.L_param
