import RPK
/-!
  RPF (t550u): fast kernel versions of the RPK operations.
  * literals are raw `(Int.ofNat a, k)` / `(Int.negSucc a, k)` pairs (no in-kernel decoding);
  * recursion through explicit recursors (`Nat.rec`, `List.rec`, `List.casesOn`, `Bool.rec`), no brecOn;
  * merge fuel is a constant literal (no `List.length`).
  Each function is proved equal to its RPK counterpart, so soundness is `RK.checkComb_sound` (no new semantics).
-/
namespace RF
open RK

noncomputable def addR (n : Nat) : Poly → Poly → Poly :=
  Nat.rec (motive := fun _ => Poly → Poly → Poly) (fun p q => p ++ q)
    (fun _ ih p q => List.casesOn (motive := fun _ => Poly) p q (fun t p' =>
      List.casesOn (motive := fun _ => Poly) q (t :: p') (fun u q' =>
        Prod.casesOn (motive := fun _ => Poly) t (fun c m => Prod.casesOn (motive := fun _ => Poly) u (fun d k =>
          Bool.rec (motive := fun _ => Poly)
            (Bool.rec (motive := fun _ => Poly) ((d, k) :: ih ((c, m) :: p') q') ((c, m) :: ih p' ((d, k) :: q')) (Nat.blt m k))
            (Int.casesOn (motive := fun _ => Poly) (c + d)
               (fun s => Nat.casesOn (motive := fun _ => Poly) s (ih p' q') (fun _ => (c + d, m) :: ih p' q'))
               (fun _ => (c + d, m) :: ih p' q'))
            (Nat.beq m k)))))) n

noncomputable def mulTermR (c : ℤ) (m : Nat) (q : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun u _ ih => (c * u.1, m + u.2) :: ih) q

noncomputable def piecesR (p q : Poly) : List Poly :=
  List.rec (motive := fun _ => List Poly) [] (fun t _ ih => mulTermR t.1 t.2 q :: ih) p

/-- constant merge fuel (any value is sound; this one is never exhausted in practice). -/
def FUEL : Nat := 1099511627776

/-- pairwise merge of a list of polynomials (one tree level). -/
noncomputable def pairAux (l : List Poly) : Option Poly → List Poly :=
  List.rec (motive := fun _ => Option Poly → List Poly)
    (fun o => Option.casesOn (motive := fun _ => List Poly) o [] (fun a => [a]))
    (fun b _ ih o => Option.casesOn (motive := fun _ => List Poly) o (ih (some b)) (fun a => addR FUEL a b :: ih none)) l

noncomputable def pairUpR (l : List Poly) : List Poly := pairAux l none

noncomputable def sumFR (n : Nat) : List Poly → Poly :=
  Nat.rec (motive := fun _ => List Poly → Poly) (fun l => l.foldr RK.add [])
    (fun _ ih l => List.casesOn (motive := fun _ => Poly) l [] (fun a r =>
      List.casesOn (motive := fun _ => Poly) r a (fun _ _ => ih (pairUpR l)))) n

noncomputable def flatR (cs : List (Poly × Poly)) : List Poly :=
  List.rec (motive := fun _ => List Poly) [] (fun cg _ ih => piecesR cg.1 cg.2 ++ ih) cs

noncomputable def allOkR (G : Nat) (p : Poly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.rec (motive := fun _ => Bool) false ih (Nat.beq (t.2 &&& G) 0)) p

noncomputable def allOkCs (G : Nat) (cs : List (Poly × Poly)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun cg _ ih => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false ih (allOkR G cg.2)) (allOkR G cg.1)) cs

noncomputable def ibeq (a b : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun x => Int.casesOn (motive := fun _ => Bool) b (fun y => Nat.beq x y) (fun _ => false))
    (fun x => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun y => Nat.beq x y))

noncomputable def peq (p : Poly) : Poly → Bool :=
  List.rec (motive := fun _ => Poly → Bool)
    (fun q => List.casesOn (motive := fun _ => Bool) q true (fun _ _ => false))
    (fun t _ ih q => List.casesOn (motive := fun _ => Bool) q false (fun u q' =>
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (ih q') (ibeq t.1 u.1)) (Nat.beq t.2 u.2))) p

/-- fast checker: `Σ cᵢ·gᵢ` (balanced merge tree, fuel = number of pieces) equals `F` exactly. -/
noncomputable def checkCombF (nv nfuel : Nat) (cs : List (Poly × Poly)) (F : Poly) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (peq (sumFR nfuel (flatR cs)) F) (allOkCs (gd nv) cs)

/-! ### equalities with the RPK functions -/

theorem addR_eq : ∀ (n : Nat) (p q : Poly), addR n p q = RK.addF n p q
  | 0, p, q => rfl
  | _ + 1, [], q => rfl
  | _ + 1, (c, m) :: p, [] => rfl
  | n + 1, (c, m) :: p, (d, k) :: q => by
    have ih := addR_eq n
    show @Bool.rec (fun _ => Poly) (@Bool.rec (fun _ => Poly) ((d, k) :: addR n ((c, m) :: p) q)
        ((c, m) :: addR n p ((d, k) :: q)) (Nat.blt m k))
      (@Int.casesOn (fun _ => Poly) (c + d) (fun s => @Nat.casesOn (fun _ => Poly) s (addR n p q)
        (fun _ => (c + d, m) :: addR n p q)) (fun _ => (c + d, m) :: addR n p q)) (Nat.beq m k) = _
    simp only [RK.addF]
    cases hmk : Nat.beq m k
    · cases hlt : Nat.blt m k <;> simp [ih]
    · simp only [Bool.cond_true]
      rcases hs : c + d with s | s
      · cases s
        · simp [ih]
        · simp only [ih]; simp; omega
      · simp only [ih]; simp

theorem mulTermR_eq (c : ℤ) (m : Nat) : ∀ q, mulTermR c m q = RK.mulTerm c m q
  | [] => rfl
  | (d, k) :: q => by
    show (c * d, m + k) :: mulTermR c m q = _
    rw [mulTermR_eq c m q]; rfl

theorem piecesR_eq (q : Poly) : ∀ p, piecesR p q = RK.pieces p q
  | [] => rfl
  | (c, m) :: p => by
    show mulTermR c m q :: piecesR p q = _
    rw [piecesR_eq q p, mulTermR_eq]; rfl

theorem flatR_eq : ∀ cs : List (Poly × Poly), flatR cs = cs.flatMap (fun cg => RK.pieces cg.1 cg.2)
  | [] => rfl
  | cg :: cs => by
    show piecesR cg.1 cg.2 ++ flatR cs = _
    rw [flatR_eq cs, piecesR_eq, List.flatMap_cons]

theorem allOkR_eq (G : Nat) : ∀ p, allOkR G p = RK.allOk G p
  | [] => rfl
  | (c, k) :: p => by
    show @Bool.rec (fun _ => Bool) false (allOkR G p) (Nat.beq (k &&& G) 0) = _
    rw [allOkR_eq G p]; simp only [RK.allOk, RK.okK]; cases Nat.beq (k &&& G) 0 <;> rfl

theorem allOkCs_eq (G : Nat) : ∀ cs : List (Poly × Poly),
    allOkCs G cs = cs.all (fun cg => RK.allOk G cg.1 && RK.allOk G cg.2)
  | [] => rfl
  | cg :: cs => by
    show @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (allOkCs G cs) (allOkR G cg.2)) (allOkR G cg.1) = _
    rw [allOkCs_eq G cs, allOkR_eq, allOkR_eq, List.all_cons]
    cases RK.allOk G cg.1 <;> cases RK.allOk G cg.2 <;> rfl

theorem ibeq_eq : ∀ a b : ℤ, ibeq a b = true → a = b
  | Int.ofNat x, Int.ofNat y, h => by have : x = y := Nat.eq_of_beq_eq_true h; subst this; rfl
  | Int.ofNat _, Int.negSucc _, h => by simp [ibeq] at h
  | Int.negSucc _, Int.ofNat _, h => by simp [ibeq] at h
  | Int.negSucc x, Int.negSucc y, h => by have : x = y := Nat.eq_of_beq_eq_true h; subst this; rfl

theorem peq_eq : ∀ p q : Poly, peq p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [peq] at h
  | _ :: _, [], h => by simp [peq] at h
  | (c, m) :: p, (d, k) :: q, h => by
    change @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (peq p q) (ibeq c d)) (Nat.beq m k) = true at h
    cases hm : Nat.beq m k <;> rw [hm] at h
    · exact absurd h (by simp)
    · cases hc : ibeq c d <;> rw [hc] at h
      · exact absurd h (by simp)
      · have := peq_eq p q h
        rw [Nat.eq_of_beq_eq_true hm, ibeq_eq c d hc, this]

section Eval
variable {R : Type*} [CommRing R] {x : Nat → R}

theorem eval_addR (nv n : Nat) (p q : Poly) : RK.eval x nv (addR n p q) = RK.eval x nv p + RK.eval x nv q := by
  rw [addR_eq]; exact RK.eval_addF nv n p q

def evalO (nv : Nat) : Option Poly → R
  | none => 0
  | some a => RK.eval x nv a

theorem evalL_pairAux (nv : Nat) : ∀ (l : List Poly) (o : Option Poly),
    RK.evalL (x := x) nv (pairAux l o) = evalO (x := x) nv o + RK.evalL (x := x) nv l
  | [], none => by simp [pairAux, RK.evalL, evalO]
  | [], some a => by simp [pairAux, RK.evalL, evalO]
  | b :: l, none => by
    show RK.evalL nv (pairAux l (some b)) = _
    rw [evalL_pairAux nv l (some b)]; simp [RK.evalL, evalO]
  | b :: l, some a => by
    show RK.evalL nv (addR FUEL a b :: pairAux l none) = _
    simp only [RK.evalL]; rw [evalL_pairAux nv l none, eval_addR]; simp [evalO]; ring

theorem evalL_pairUpR (nv : Nat) (l : List Poly) : RK.evalL (x := x) nv (pairUpR l) = RK.evalL (x := x) nv l := by
  unfold pairUpR; rw [evalL_pairAux]; simp [evalO]

theorem eval_sumFR (nv : Nat) : ∀ (n : Nat) (l : List Poly), RK.eval x nv (sumFR n l) = RK.evalL (x := x) nv l
  | 0, l => RK.evalL_foldr nv l
  | _ + 1, [] => rfl
  | _ + 1, [a] => by show RK.eval x nv a = _; simp [RK.evalL]
  | n + 1, a :: b :: r => by
    show RK.eval x nv (sumFR n (pairUpR (a :: b :: r))) = _
    rw [eval_sumFR nv n, evalL_pairUpR]

/-- soundness of the fast checker, reduced to `RK.checkComb_sound`. -/
theorem checkCombF_sound {nv nf : Nat} {cs : List (Poly × Poly)} {F : Poly}
    (h : checkCombF nv nf cs F = true) (hz : ∀ cg ∈ cs, RK.eval x nv cg.2 = 0) : RK.eval x nv F = 0 := by
  unfold checkCombF at h
  cases hall : allOkCs (gd nv) cs <;> rw [hall] at h
  · exact absurd h (by simp)
  · have hF := peq_eq _ _ h
    rw [← hF, eval_sumFR, flatR_eq]
    rw [allOkCs_eq] at hall
    have hall' := List.all_eq_true.mp hall
    clear hF h hall
    induction cs with
    | nil => rfl
    | cons cg cs ih =>
      rw [List.flatMap_cons, RK.evalL_append]
      have h1 := hall' cg (by simp)
      simp only [Bool.and_eq_true] at h1
      rw [RK.evalL_pieces nv cg.1 cg.2 h1.1 h1.2, hz cg (by simp), mul_zero, zero_add]
      exact ih (fun c hc => hz c (by simp [hc])) (fun c hc => hall' c (by simp [hc]))
end Eval
end RF
