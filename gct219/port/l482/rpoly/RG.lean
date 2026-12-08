import RPF
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination
/-!
  RG (t553u): graded decomposition of one reflective fact check.
  A polynomial is given as graded pieces `GP = List (label × Poly)`. For a list `data` of
  (cofactor pieces, generator pieces), the products `a.2 * b.2` are split by the label sum
  `a.1 + b.1` into consecutive label intervals; each interval is checked separately by
  `RF.checkCombF … [] ` (an exact polynomial identity Σ = 0). Soundness is label-agnostic: the labels
  only regroup the double sum (each pair lands in exactly one interval), so wrong labels can only make
  a check fail. New lemmas: `checkCombF_id` (identity form of the existing step, same internals),
  `graded` (intervals partition the pair sum), `fact_close`. No new semantics.
-/
namespace RG
open RK
set_option linter.unusedSectionVars false

abbrev GP := List (Nat × Poly)

def flat : GP → Poly
  | [] => []
  | t :: r => t.2 ++ flat r

/-- the sorted polynomial of a graded list (merge of its pieces). -/
noncomputable def mergeP (gp : GP) : Poly := RF.sumFR 64 (gp.map Prod.snd)

def inI (lo : Nat) (hi : Option Nat) (s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Option.casesOn (motive := fun _ => Bool) hi true (fun h => Nat.blt s h)) (Nat.ble lo s)

/-- reference form of the pair selection (used in the proofs). -/
def pairsInS (lo : Nat) (hi : Option Nat) (data : List (GP × GP)) : List (Poly × Poly) :=
  data.flatMap (fun cg => cg.1.flatMap (fun a => (cg.2.filter (fun b => inI lo hi (a.1 + b.1))).map (fun b => (a.2, b.2))))

/-- kernel form (explicit recursors, no brecOn: long runs of skipped pairs stay shallow in the kernel). -/
noncomputable def appR {α : Type} (l r : List α) : List α :=
  List.rec (motive := fun _ => List α) r (fun x _ ih => x :: ih) l

noncomputable def selB (lo : Nat) (hi : Option Nat) (a : Nat × Poly) (bs : GP) : List (Poly × Poly) :=
  List.rec (motive := fun _ => List (Poly × Poly)) []
    (fun b _ ih => Bool.rec (motive := fun _ => List (Poly × Poly)) ih ((a.2, b.2) :: ih) (inI lo hi (a.1 + b.1))) bs

noncomputable def selA (lo : Nat) (hi : Option Nat) (bs : GP) (as : GP) : List (Poly × Poly) :=
  List.rec (motive := fun _ => List (Poly × Poly)) [] (fun a _ ih => appR (selB lo hi a bs) ih) as

noncomputable def pairsIn (lo : Nat) (hi : Option Nat) (data : List (GP × GP)) : List (Poly × Poly) :=
  List.rec (motive := fun _ => List (Poly × Poly)) [] (fun cg _ ih => appR (selA lo hi cg.2 cg.1) ih) data

theorem appR_eq {α : Type} (l r : List α) : appR l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons x l ih => show x :: appR l r = _; rw [ih]; rfl

theorem selB_eq (lo : Nat) (hi : Option Nat) (a : Nat × Poly) (bs : GP) :
    selB lo hi a bs = (bs.filter (fun b => inI lo hi (a.1 + b.1))).map (fun b => (a.2, b.2)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show Bool.rec (motive := fun _ => List (Poly × Poly)) (selB lo hi a bs) ((a.2, b.2) :: selB lo hi a bs) (inI lo hi (a.1 + b.1)) = _
    rw [ih]; cases h : inI lo hi (a.1 + b.1) <;> simp [List.filter_cons, h]

theorem selA_eq (lo : Nat) (hi : Option Nat) (bs as : GP) :
    selA lo hi bs as = as.flatMap (fun a => (bs.filter (fun b => inI lo hi (a.1 + b.1))).map (fun b => (a.2, b.2))) := by
  induction as with
  | nil => rfl
  | cons a as ih => show appR (selB lo hi a bs) (selA lo hi bs as) = _; rw [appR_eq, ih, selB_eq, List.flatMap_cons]

theorem pairsIn_eq (lo : Nat) (hi : Option Nat) (data : List (GP × GP)) : pairsIn lo hi data = pairsInS lo hi data := by
  induction data with
  | nil => rfl
  | cons cg data ih => show appR (selA lo hi cg.2 cg.1) (pairsIn lo hi data) = _; rw [appR_eq, ih, selA_eq, pairsInS, pairsInS, List.flatMap_cons]

/-- overflow guard on every piece of `data` (once per batch, not once per pair: keeps the kernel chain short). -/
noncomputable def allOkP (G : Nat) (gp : GP) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.rec (motive := fun _ => Bool) false ih (RF.allOkR G t.2)) gp

noncomputable def allOkD (G : Nat) (data : List (GP × GP)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun cg _ ih => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false ih (allOkP G cg.2)) (allOkP G cg.1)) data

/-- one interval check: Σ over pairs with label sum in [lo, hi) of c·g = 0 exactly. -/
noncomputable def chkB (nv nf lo : Nat) (hi : Option Nat) (data : List (GP × GP)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (RF.peq (RF.sumFR nf (RF.flatR (pairsIn lo hi data))) []) (allOkD (gd nv) data)

theorem allOkP_eq (G : Nat) : ∀ gp : GP, allOkP G gp = gp.all (fun t => RK.allOk G t.2)
  | [] => rfl
  | t :: gp => by
    show @Bool.rec (fun _ => Bool) false (allOkP G gp) (RF.allOkR G t.2) = _
    rw [allOkP_eq G gp, RF.allOkR_eq, List.all_cons]; cases RK.allOk G t.2 <;> rfl

theorem allOkD_eq (G : Nat) : ∀ data : List (GP × GP), allOkD G data = data.all (fun cg => allOkP G cg.1 && allOkP G cg.2)
  | [] => rfl
  | cg :: data => by
    show @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (allOkD G data) (allOkP G cg.2)) (allOkP G cg.1) = _
    rw [allOkD_eq G data, List.all_cons]; cases allOkP G cg.1 <;> cases allOkP G cg.2 <;> rfl

theorem chkB_comb {nv nf lo : Nat} {hi : Option Nat} {data : List (GP × GP)} (h : chkB nv nf lo hi data = true) :
    RF.checkCombF nv nf (pairsIn lo hi data) [] = true := by
  unfold chkB at h
  cases hd : allOkD (gd nv) data <;> rw [hd] at h
  · exact absurd h (by simp)
  · have hcs : RF.allOkCs (gd nv) (pairsIn lo hi data) = true := by
      rw [RF.allOkCs_eq, List.all_eq_true]
      intro cg hcg
      rw [pairsIn_eq, pairsInS, List.mem_flatMap] at hcg
      obtain ⟨cg0, hcg0, hcg⟩ := hcg
      rw [List.mem_flatMap] at hcg
      obtain ⟨a, ha, hcg⟩ := hcg
      rw [List.mem_map] at hcg
      obtain ⟨b, hb, rfl⟩ := hcg
      have hb' := (List.mem_filter.mp hb).1
      rw [allOkD_eq, List.all_eq_true] at hd
      have h0 := hd cg0 hcg0
      simp only [Bool.and_eq_true, allOkP_eq, List.all_eq_true] at h0
      simp only [Bool.and_eq_true]
      exact ⟨h0.1 a ha, h0.2 b hb'⟩
    unfold RF.checkCombF; rw [hcs]; exact h

/-- consecutive intervals [s, h₁), [h₁, h₂), …, [hₖ, ∞). -/
def chainOk : Nat → List (Nat × Option Nat) → Bool
  | _, [] => false
  | s, [(l, none)] => Nat.beq l s
  | s, (l, some h) :: r => Nat.beq l s && Nat.ble l h && chainOk h r
  | _, _ => false

def negOne : GP := [(0, [(Int.negSucc 0, 0)])]

section Eval
variable {R : Type*} [CommRing R] {x : Nat → R}

theorem eval_flat (nv : Nat) : ∀ gp : GP, RK.eval x nv (flat gp) = (gp.map fun t => RK.eval x nv t.2).sum
  | [] => by simp [flat]
  | t :: r => by simp [flat, RK.eval_append, eval_flat nv r]

theorem evalL_eq_sum (nv : Nat) : ∀ l : List Poly, RK.evalL (x := x) nv l = (l.map fun p => RK.eval x nv p).sum
  | [] => rfl
  | a :: l => by simp [RK.evalL, evalL_eq_sum nv l]

theorem eval_mergeP (nv : Nat) (gp : GP) : RK.eval x nv (mergeP gp) = RK.eval x nv (flat gp) := by
  rw [mergeP, RF.eval_sumFR, evalL_eq_sum, eval_flat, List.map_map]; rfl

/-- identity form of the fast step: an accepted `checkCombF … []` means Σ eval c · eval g = 0. -/
theorem checkCombF_id {nv nf : Nat} {cs : List (Poly × Poly)} (h : RF.checkCombF nv nf cs [] = true) :
    (cs.map fun cg => RK.eval x nv cg.1 * RK.eval x nv cg.2).sum = 0 := by
  unfold RF.checkCombF at h
  cases hall : RF.allOkCs (gd nv) cs <;> rw [hall] at h
  · exact absurd h (by simp)
  · have hF := RF.peq_eq _ _ h
    have e0 : RK.eval x nv (RF.sumFR nf (RF.flatR cs)) = 0 := by rw [hF]; rfl
    rw [RF.eval_sumFR, RF.flatR_eq] at e0
    rw [RF.allOkCs_eq] at hall
    have hall' := List.all_eq_true.mp hall
    rw [← e0]; clear e0 hF h hall
    induction cs with
    | nil => rfl
    | cons cg cs ih =>
      rw [List.flatMap_cons, RK.evalL_append, List.map_cons, List.sum_cons]
      have h1 := hall' cg (by simp)
      simp only [Bool.and_eq_true] at h1
      rw [RK.evalL_pieces nv cg.1 cg.2 h1.1 h1.2, ih (fun c hc => hall' c (by simp [hc]))]

theorem sum_comm' {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → R) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum = (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem sum_flatMap' {α β : Type*} (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_filter' {β : Type*} (l : List β) (p : β → Bool) (f : β → R) :
    ((l.filter p).map f).sum = (l.map fun b => if p b then f b else 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases hb : p b <;> simp [hb, ih]

theorem sum_mul_left' {α : Type*} (l : List α) (f : α → R) (c : R) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_mul_right' {α : Type*} (l : List α) (f : α → R) (c : R) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem inI_none (lo s : Nat) : inI lo none s = decide (lo ≤ s) := by
  unfold inI; cases hb : Nat.ble lo s
  · have : ¬ lo ≤ s := fun h' => by simp [Nat.ble_eq_true_of_le h'] at hb
    show false = _; simp [this]
  · show true = _; simp [Nat.le_of_ble_eq_true hb]

theorem inI_some (lo h s : Nat) : inI lo (some h) s = (decide (lo ≤ s) && decide (s < h)) := by
  unfold inI; cases hb : Nat.ble lo s
  · have : ¬ lo ≤ s := fun h' => by simp [Nat.ble_eq_true_of_le h'] at hb
    show false = _; simp [this]
  · show Nat.blt s h = _
    simp only [Nat.le_of_ble_eq_true hb, decide_true, Bool.true_and]
    cases hc : Nat.blt s h
    · have : ¬ s < h := fun h' => by simp [Nat.blt_eq.mpr h'] at hc
      simp [this]
    · simp [Nat.blt_eq.mp hc]

theorem sum_ite_chain : ∀ (s : Nat) (Is : List (Nat × Option Nat)), chainOk s Is = true → ∀ (n : Nat) (v : R),
    (Is.map fun p => if inI p.1 p.2 n then v else 0).sum = if s ≤ n then v else 0
  | _, [], h, _, _ => by simp [chainOk] at h
  | s, [(l, none)], h, n, v => by
    have hl : l = s := Nat.eq_of_beq_eq_true (by simpa [chainOk] using h)
    subst hl; simp [inI_none]
  | s, (l, some hh) :: r, h, n, v => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hl : l = s := Nat.eq_of_beq_eq_true h1
    have hlh : l ≤ hh := Nat.le_of_ble_eq_true h2
    subst hl
    rw [List.map_cons, List.sum_cons, sum_ite_chain hh r h3 n v]
    by_cases a : l ≤ n <;> by_cases b : n < hh <;> by_cases c : hh ≤ n <;> simp [inI_some, a, b, c] <;> omega
  | _, (_, none) :: _ :: _, h, _, _ => by simp [chainOk] at h

/-- the interval checks partition the full pair sum. -/
theorem graded {nv nf : Nat} (data : List (GP × GP)) (Is : List (Nat × Option Nat)) (hI : chainOk 0 Is = true)
    (hb : ∀ p ∈ Is, chkB nv nf p.1 p.2 data = true) :
    (data.map fun cg => RK.eval x nv (flat cg.1) * RK.eval x nv (flat cg.2)).sum = 0 := by
  have h0 : (Is.map fun p => ((pairsIn p.1 p.2 data).map fun cg => RK.eval x nv cg.1 * RK.eval x nv cg.2).sum).sum = 0 := by
    apply List.sum_eq_zero; intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact checkCombF_id (chkB_comb (hb p hp))
  rw [← h0]
  simp only [pairsIn_eq, pairsInS, sum_flatMap', List.map_map, Function.comp_def, sum_filter']
  rw [sum_comm']; congr 1; apply List.map_congr_left; intro cg _
  symm
  rw [sum_comm', eval_flat, eval_flat, ← sum_mul_right']
  congr 1; apply List.map_congr_left; intro a _
  rw [sum_comm', ← sum_mul_left']
  congr 1; apply List.map_congr_left; intro b _
  rw [sum_ite_chain 0 Is hI]; simp

theorem fact_close {nv : Nat} (data : List (GP × GP)) (FP : GP)
    (hz : ∀ cg ∈ data, RK.eval x nv (mergeP cg.2) = 0)
    (h : ((data ++ [(negOne, FP)]).map fun cg => RK.eval x nv (flat cg.1) * RK.eval x nv (flat cg.2)).sum = 0) :
    RK.eval x nv (mergeP FP) = 0 := by
  rw [List.map_append, List.sum_append] at h
  have hd : (data.map fun cg => RK.eval x nv (flat cg.1) * RK.eval x nv (flat cg.2)).sum = 0 := by
    apply List.sum_eq_zero; intro y hy
    obtain ⟨cg, hcg, rfl⟩ := List.mem_map.mp hy
    rw [← eval_mergeP nv cg.2, hz cg hcg, mul_zero]
  rw [hd, zero_add] at h
  have e1 : RK.eval x nv (flat negOne) = -1 := by simp [negOne, flat, RK.monK_zero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e1] at h
  rw [eval_mergeP]; linear_combination -h

/-- one fact from its interval checks. -/
theorem fact {nv nf : Nat} (data : List (GP × GP)) (FP : GP) (Is : List (Nat × Option Nat)) (hI : chainOk 0 Is = true)
    (hb : ∀ p ∈ Is, chkB nv nf p.1 p.2 (data ++ [(negOne, FP)]) = true)
    (hz : ∀ cg ∈ data, RK.eval x nv (mergeP cg.2) = 0) : RK.eval x nv (mergeP FP) = 0 :=
  fact_close data FP hz (graded _ Is hI hb)
end Eval
end RG
