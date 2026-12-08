import RPF
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-!
  RB (t550u step 4): reflective bridge from ring expressions over ℚ-literals to RPK polynomials.
  `E` is an expression AST (integer constants, variables, +, -, *, negation, division by a numeral).
  `toP nv e = some (d, P)` gives an integer polynomial `P` (RPK packed keys) with `eval P = d * eval e`, `d > 0`.
  Only the kernel computes `toP` (`decide +kernel`); soundness is proved once here.
-/
namespace RB
open RK RF

inductive E where
  | c (n : ℤ) | v (i : Nat)
  | add (a b : E) | sub (a b : E) | mul (a b : E) | neg (a : E) | dv (a : E) (d : Nat)

section Ev
variable {R : Type*} [Field R] (x : Nat → R)
def E.eval : E → R
  | .c n => (n : R)
  | .v i => x i
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => - a.eval
  | .dv a d => a.eval / (d : R)
end Ev

/-- scale every coefficient by `k` (keys unchanged). -/
noncomputable def scl (k : ℤ) (p : Poly) : Poly := mulTermR k 0 p

noncomputable def toP (nv : Nat) : E → Option (Nat × Poly)
  | .c n => some (1, Bool.rec (motive := fun _ => Poly) [(n, 0)] [] (ibeq n 0))
  | .v i => Bool.rec (motive := fun _ => Option (Nat × Poly)) none (some (1, [(1, Nat.pow 256 i)])) (Nat.blt i nv)
  | .add a b => match toP nv a, toP nv b with
    | some (d1, p1), some (d2, p2) =>
      some (Nat.lcm d1 d2, addR FUEL (scl (Int.ofNat (Nat.lcm d1 d2 / d1)) p1) (scl (Int.ofNat (Nat.lcm d1 d2 / d2)) p2))
    | _, _ => none
  | .sub a b => match toP nv a, toP nv b with
    | some (d1, p1), some (d2, p2) =>
      some (Nat.lcm d1 d2, addR FUEL (scl (Int.ofNat (Nat.lcm d1 d2 / d1)) p1) (scl (- Int.ofNat (Nat.lcm d1 d2 / d2)) p2))
    | _, _ => none
  | .neg a => match toP nv a with
    | some (d, p) => some (d, scl (-1) p)
    | none => none
  | .mul a b => match toP nv a with
    | some (_, []) => some (1, [])
    | some (d1, t :: p1) => match toP nv b with
      | some (d2, p2) => Bool.rec (motive := fun _ => Option (Nat × Poly)) none
          (some (d1 * d2, sumFR FUEL (piecesR (t :: p1) p2))) (allOkR (gd nv) (t :: p1) && allOkR (gd nv) p2)
      | none => none
    | none => none
  | .dv a d => match toP nv a with
    | some (d1, p) => Bool.rec (motive := fun _ => Option (Nat × Poly)) (some (d1 * d, p)) none (Nat.beq d 0)
    | none => none

/-- kernel check: `e` normalises to exactly `P` (with some positive scale). -/
noncomputable def chk (nv : Nat) (e : E) (P : Poly) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (toP nv e) false (fun dp => peq dp.2 P)

section Sound
variable {R : Type*} [Field R] [CharZero R] {x : Nat → R}

theorem eval_scl (nv : Nat) (k : ℤ) : ∀ p : Poly, RK.eval x nv (scl k p) = (k : R) * RK.eval x nv p
  | [] => by simp [scl, mulTermR]
  | (c, m) :: p => by
    have ih := eval_scl nv k p
    simp only [scl, mulTermR, Nat.zero_add] at ih ⊢
    simp only [RK.eval_cons, ih, Int.cast_mul]; ring

omit [CharZero R] in
theorem monK_pow : ∀ (n j i : Nat), i < n → RK.monK x j n (256 ^ i) = x (j + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, 0, _ => by simp [RK.monK, RK.monK_zero]
  | n + 1, j, i + 1, h => by
    have e1 : 256 ^ (i + 1) % 256 = 0 := by rw [pow_succ]; simp
    have e2 : 256 ^ (i + 1) / 256 = 256 ^ i := by rw [pow_succ]; simp
    simp only [RK.monK, e1, e2, pow_zero, one_mul]
    rw [monK_pow n (j + 1) i (by omega)]; congr 1; omega

theorem toP_sound (nv : Nat) : ∀ (e : E) (d : Nat) (P : Poly), toP nv e = some (d, P) →
    0 < d ∧ RK.eval x nv P = (d : R) * e.eval x
  | .c n, d, P, h => by
    simp only [toP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Nat.one_pos, ?_⟩
    cases hz : ibeq n 0
    · simp [E.eval, RK.monK_zero]
    · have := ibeq_eq n 0 hz; subst this; simp [E.eval]
  | .v i, d, P, h => by
    simp only [toP] at h
    cases hb : Nat.blt i nv <;> rw [hb] at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi : i < nv := Nat.blt_eq.mp hb
      refine ⟨Nat.one_pos, ?_⟩
      simp [E.eval, Nat.pow_eq, monK_pow nv 0 i hi]
  | .add a b, d, P, h => by
    simp only [toP] at h
    rcases ha : toP nv a with _ | ⟨d1, p1⟩ <;> rcases hb : toP nv b with _ | ⟨d2, p2⟩ <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, e1⟩ := toP_sound nv a d1 p1 ha
    obtain ⟨h2, e2⟩ := toP_sound nv b d2 p2 hb
    refine ⟨Nat.lcm_pos h1 h2, ?_⟩
    have k1 : ((Nat.lcm d1 d2 / d1 : Nat) : R) * (d1 : R) = (Nat.lcm d1 d2 : R) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_lcm_left d1 d2)]
    have k2 : ((Nat.lcm d1 d2 / d2 : Nat) : R) * (d2 : R) = (Nat.lcm d1 d2 : R) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_lcm_right d1 d2)]
    rw [eval_addR, eval_scl, eval_scl, e1, e2]
    simp only [Int.ofNat_eq_coe, Int.cast_natCast, E.eval]
    linear_combination (E.eval x a) * k1 + (E.eval x b) * k2
  | .sub a b, d, P, h => by
    simp only [toP] at h
    rcases ha : toP nv a with _ | ⟨d1, p1⟩ <;> rcases hb : toP nv b with _ | ⟨d2, p2⟩ <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, e1⟩ := toP_sound nv a d1 p1 ha
    obtain ⟨h2, e2⟩ := toP_sound nv b d2 p2 hb
    refine ⟨Nat.lcm_pos h1 h2, ?_⟩
    have k1 : ((Nat.lcm d1 d2 / d1 : Nat) : R) * (d1 : R) = (Nat.lcm d1 d2 : R) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_lcm_left d1 d2)]
    have k2 : ((Nat.lcm d1 d2 / d2 : Nat) : R) * (d2 : R) = (Nat.lcm d1 d2 : R) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_lcm_right d1 d2)]
    rw [eval_addR, eval_scl, eval_scl, e1, e2]
    simp only [Int.ofNat_eq_coe, Int.cast_neg, Int.cast_natCast, E.eval]
    linear_combination (E.eval x a) * k1 - (E.eval x b) * k2
  | .neg a, d, P, h => by
    simp only [toP] at h
    rcases ha : toP nv a with _ | ⟨d1, p1⟩ <;> rw [ha] at h <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, e1⟩ := toP_sound nv a d1 p1 ha
    refine ⟨h1, ?_⟩
    rw [eval_scl, e1]; simp [E.eval]
  | .mul a b, d, P, h => by
    simp only [toP] at h
    rcases ha : toP nv a with _ | ⟨d1, _ | ⟨t, p1⟩⟩ <;> rw [ha] at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, e1⟩ := toP_sound nv a d1 [] ha
      have : E.eval x a = 0 := by
        simp at e1; rcases e1 with h | h <;> first | exact h | omega
      exact ⟨Nat.one_pos, by simp [E.eval, this]⟩
    · rcases hb : toP nv b with _ | ⟨d2, p2⟩ <;> simp only [hb] at h
      · exact absurd h (by simp)
      · cases hg : (allOkR (gd nv) (t :: p1) && allOkR (gd nv) p2) <;> rw [hg] at h
        · exact absurd h (by simp)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, e1⟩ := toP_sound nv a d1 _ ha
          obtain ⟨h2, e2⟩ := toP_sound nv b d2 p2 hb
          simp only [Bool.and_eq_true, allOkR_eq] at hg
          refine ⟨Nat.mul_pos h1 h2, ?_⟩
          rw [eval_sumFR, piecesR_eq, RK.evalL_pieces nv _ _ hg.1 hg.2, e1, e2]
          simp [E.eval]; ring
  | .dv a k, d, P, h => by
    simp only [toP] at h
    rcases ha : toP nv a with _ | ⟨d1, p1⟩ <;> rw [ha] at h
    · exact absurd h (by simp)
    · cases hk : Nat.beq k 0 <;> rw [hk] at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, e1⟩ := toP_sound nv a d1 p1 ha
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk
        refine ⟨Nat.mul_pos h1 (Nat.pos_of_ne_zero hk0), ?_⟩
        have : (k : R) ≠ 0 := by exact_mod_cast hk0
        rw [e1]; simp only [E.eval, Nat.cast_mul]; field_simp
      · exact absurd h (by simp)

/-- bridge: if `e` normalises to `P` and `e` evaluates to `0`, so does `P`. -/
theorem chk_zero {nv : Nat} {e : E} {P : Poly} (h : chk nv e P = true) (he : e.eval x = 0) :
    RK.eval x nv P = 0 := by
  unfold chk at h
  rcases ht : toP nv e with _ | ⟨d, Q⟩ <;> rw [ht] at h
  · exact absurd h (by simp)
  · have hq := peq_eq _ _ h
    obtain ⟨_, e1⟩ := toP_sound (x := x) nv e d Q ht
    simp only at hq; subst hq; rw [e1, he, mul_zero]

/-- a scaled generator: `N * G` vanishing with `N ≠ 0` gives `G` vanishing. -/
theorem zero_of_scl {nv : Nat} {N : ℤ} (hN : N ≠ 0) {G : Poly} (h : RK.eval x nv (scl N G) = 0) :
    RK.eval x nv G = 0 := by
  rw [eval_scl] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hN)
end Sound

/-- smoke test: (a/3 + b) * (a/3 - b) = (a^2 - 9 b^2)/9 normalises to a^2 - 9 b^2 (keys 2, 512). -/
example : chk 2 (.mul (.add (.dv (.v 0) 3) (.v 1)) (.sub (.dv (.v 0) 3) (.v 1)))
    [(Int.ofNat 1, 2), (Int.negSucc 8, 512)] = true := by decide +kernel
end RB
