import RB
/-!
  RBF (t557u): `RB.toP` through the explicit recursor `E.rec` (no brecOn / match compilation), same RPF operations.
  `toPR_eq : toPR nv e = RB.toP nv e`, so soundness is `RB.chk_zero` (no new semantics).
-/
namespace RBF
open RK RF RB

noncomputable def toPR (nv : Nat) (e : E) : Option (Nat × Poly) :=
  E.rec (motive := fun _ => Option (Nat × Poly))
    (fun n => some (1, Bool.rec (motive := fun _ => Poly) [(n, 0)] [] (ibeq n 0)))
    (fun i => Bool.rec (motive := fun _ => Option (Nat × Poly)) none (some (1, [(1, Nat.pow 256 i)])) (Nat.blt i nv))
    (fun _ _ ra rb => Option.casesOn (motive := fun _ => Option (Nat × Poly)) ra none (fun q1 =>
      Option.casesOn (motive := fun _ => Option (Nat × Poly)) rb none (fun q2 =>
        some (Nat.lcm q1.1 q2.1, addR FUEL (scl (Int.ofNat (Nat.lcm q1.1 q2.1 / q1.1)) q1.2) (scl (Int.ofNat (Nat.lcm q1.1 q2.1 / q2.1)) q2.2)))))
    (fun _ _ ra rb => Option.casesOn (motive := fun _ => Option (Nat × Poly)) ra none (fun q1 =>
      Option.casesOn (motive := fun _ => Option (Nat × Poly)) rb none (fun q2 =>
        some (Nat.lcm q1.1 q2.1, addR FUEL (scl (Int.ofNat (Nat.lcm q1.1 q2.1 / q1.1)) q1.2) (scl (- Int.ofNat (Nat.lcm q1.1 q2.1 / q2.1)) q2.2)))))
    (fun _ _ ra rb => Option.casesOn (motive := fun _ => Option (Nat × Poly)) ra none (fun q1 =>
      List.casesOn (motive := fun _ => Option (Nat × Poly)) q1.2 (some (1, [])) (fun t p1 =>
        Option.casesOn (motive := fun _ => Option (Nat × Poly)) rb none (fun q2 =>
          Bool.rec (motive := fun _ => Option (Nat × Poly)) none
            (some (q1.1 * q2.1, sumFR FUEL (piecesR (t :: p1) q2.2))) (allOkR (gd nv) (t :: p1) && allOkR (gd nv) q2.2)))))
    (fun _ ra => Option.casesOn (motive := fun _ => Option (Nat × Poly)) ra none (fun q => some (q.1, scl (-1) q.2)))
    (fun _ d ra => Option.casesOn (motive := fun _ => Option (Nat × Poly)) ra none (fun q =>
      Bool.rec (motive := fun _ => Option (Nat × Poly)) (some (q.1 * d, q.2)) none (Nat.beq d 0)))
    e

theorem toPR_eq (nv : Nat) : ∀ e : E, toPR nv e = RB.toP nv e
  | .c n => rfl
  | .v i => rfl
  | .add a b => by
    have ha := toPR_eq nv a; have hb := toPR_eq nv b
    unfold toPR at ha hb ⊢; simp only [RB.toP]; rw [ha, hb]
    rcases RB.toP nv a with _ | ⟨d1, p1⟩ <;> rcases RB.toP nv b with _ | ⟨d2, p2⟩ <;> rfl
  | .sub a b => by
    have ha := toPR_eq nv a; have hb := toPR_eq nv b
    unfold toPR at ha hb ⊢; simp only [RB.toP]; rw [ha, hb]
    rcases RB.toP nv a with _ | ⟨d1, p1⟩ <;> rcases RB.toP nv b with _ | ⟨d2, p2⟩ <;> rfl
  | .mul a b => by
    have ha := toPR_eq nv a; have hb := toPR_eq nv b
    unfold toPR at ha hb ⊢; simp only [RB.toP]; rw [ha, hb]
    rcases RB.toP nv a with _ | ⟨d1, _ | ⟨t, p1⟩⟩ <;> rcases RB.toP nv b with _ | ⟨d2, p2⟩ <;> rfl
  | .neg a => by
    have ha := toPR_eq nv a
    unfold toPR at ha ⊢; simp only [RB.toP]; rw [ha]
    rcases RB.toP nv a with _ | ⟨d1, p1⟩ <;> rfl
  | .dv a k => by
    have ha := toPR_eq nv a
    unfold toPR at ha ⊢; simp only [RB.toP]; rw [ha]
    rcases RB.toP nv a with _ | ⟨d1, p1⟩ <;> rfl

noncomputable def chkF (nv : Nat) (e : E) (P : Poly) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (toPR nv e) false (fun dp => peq dp.2 P)

theorem chkF_eq (nv : Nat) (e : E) (P : Poly) : chkF nv e P = RB.chk nv e P := by
  unfold chkF RB.chk; rw [toPR_eq]

theorem chkF_zero {R : Type*} [Field R] [CharZero R] {x : Nat → R} {nv : Nat} {e : E} {P : Poly}
    (h : chkF nv e P = true) (he : e.eval x = 0) : RK.eval x nv P = 0 :=
  RB.chk_zero (by rw [← chkF_eq]; exact h) he

example : chkF 2 (.mul (.add (.dv (.v 0) 3) (.v 1)) (.sub (.dv (.v 0) 3) (.v 1)))
    [(Int.ofNat 1, 2), (Int.negSucc 8, 512)] = true := by decide +kernel
end RBF
