import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring
/-!
  RPK (t532u): reflective polynomial-identity checker, kernel-oriented version.
  Polynomial = list of (ℤ coefficient, packed monomial key); key = Σ e_i · 256^i (exponent digits).
  Multiplying monomials is `Nat.add` on keys, which is exact as long as every digit of both
  operands is < 128 (checked in O(1) per term with one `Nat.land` against the guard mask `gd nv`).
  Soundness never assumes sortedness or canonical form; those only affect completeness.
  Evaluated in the kernel by `decide +kernel` (no `native_decide`).
-/
namespace RK
set_option linter.unusedSectionVars false

abbrev Poly := List (ℤ × Nat)

/-! ### computable part -/

def addF : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, t :: p, [] => t :: p
  | n + 1, (c, m) :: p, (d, k) :: q =>
    bif Nat.beq m k then (bif (c + d == 0) then addF n p q else (c + d, m) :: addF n p q)
    else bif Nat.blt m k then (c, m) :: addF n p ((d, k) :: q)
    else (d, k) :: addF n ((c, m) :: p) q

def add (p q : Poly) : Poly := addF (p.length + q.length) p q

/-- guard mask: bit 7 of each of the first `n` base-256 digits. -/
def gd : Nat → Nat
  | 0 => 0
  | n + 1 => 128 + 256 * gd n

def okK (G k : Nat) : Bool := Nat.beq (k &&& G) 0

def allOk (G : Nat) : Poly → Bool
  | [] => true
  | (_, k) :: p => okK G k && allOk G p

def mulTerm (c : ℤ) (m : Nat) : Poly → Poly
  | [] => []
  | (d, k) :: q => (c * d, m + k) :: mulTerm c m q

def pieces (p q : Poly) : List Poly := p.map (fun t => mulTerm t.1 t.2 q)

def pairUp : List Poly → List Poly
  | a :: b :: r => add a b :: pairUp r
  | l => l

def sumF : Nat → List Poly → Poly
  | 0, l => l.foldr add []
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | n + 1, a :: b :: r => sumF n (pairUp (a :: b :: r))

def sumT (l : List Poly) : Poly := sumF l.length l

/-- `Σ cᵢ·gᵢ` as one normalised polynomial (balanced merge tree). -/
def comb (G : Nat) (cs : List (Poly × Poly)) : Option Poly :=
  bif cs.all (fun cg => allOk G cg.1 && allOk G cg.2) then
    some (sumT (cs.flatMap (fun cg => pieces cg.1 cg.2)))
  else none

/-- the certificate checker: `Σ cᵢ·gᵢ` normalises to exactly `F`. -/
def checkComb (nv : Nat) (cs : List (Poly × Poly)) (F : Poly) : Bool :=
  match comb (gd nv) cs with
  | some r => r == F
  | none => false

/-- literal decoding: one Nat per term, `n = (2·|c| + [c<0]) · 2^(8·nv) + key`. -/
def dec1 (B n : Nat) : ℤ × Nat :=
  let r := n / B
  (bif r % 2 == 1 then -(((r / 2 : Nat)) : ℤ) else ((r / 2 : Nat) : ℤ), n % B)

def decL (nv : Nat) (l : List Nat) : Poly := l.map (dec1 (2 ^ (8 * nv)))

/-! ### semantics -/

section Eval
variable {R : Type*} [CommRing R] (x : Nat → R)

def monK : Nat → Nat → Nat → R
  | _, 0, _ => 1
  | i, n + 1, k => x i ^ (k % 256) * monK (i + 1) n (k / 256)

def eval (nv : Nat) : Poly → R
  | [] => 0
  | (c, k) :: p => (c : R) * monK x 0 nv k + eval nv p

variable {x}

theorem land_gd_succ {k n : Nat} (h : k &&& gd (n + 1) = 0) :
    k % 256 < 128 ∧ (k / 256) &&& gd n = 0 := by
  have hb : ∀ i, (Nat.testBit k i && Nat.testBit (gd (n + 1)) i) = false := by
    intro i; have := congrArg (fun z => Nat.testBit z i) h; simpa [Nat.testBit_and] using this
  constructor
  · have h7 := hb 7
    have g7 : Nat.testBit (gd (n + 1)) 7 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [gd]; simp; omega
    rw [g7, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at h7
    simp at h7; omega
  · apply Nat.eq_of_testBit_eq; intro i
    have hi := hb (i + 8)
    have e1 : Nat.testBit (k / 256) i = Nat.testBit k (i + 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_div_two_pow]
    have e2 : Nat.testBit (gd n) i = Nat.testBit (gd (n + 1)) (i + 8) := by
      rw [← Nat.testBit_div_two_pow]; congr 1; simp only [gd]; omega
    simp [Nat.testBit_and, e1, e2, hi]

theorem monK_add : ∀ (n i a b : Nat), a &&& gd n = 0 → b &&& gd n = 0 →
    monK x i n (a + b) = monK x i n a * monK x i n b
  | 0, i, a, b, _, _ => by simp [monK]
  | n + 1, i, a, b, ha, hb => by
    obtain ⟨ha1, ha2⟩ := land_gd_succ ha
    obtain ⟨hb1, hb2⟩ := land_gd_succ hb
    have e1 : (a + b) % 256 = a % 256 + b % 256 := by omega
    have e2 : (a + b) / 256 = a / 256 + b / 256 := by omega
    simp only [monK, e1, e2, monK_add n (i + 1) (a / 256) (b / 256) ha2 hb2, pow_add]; ring

theorem monK_zero : ∀ (n i : Nat), monK x i n 0 = 1
  | 0, i => rfl
  | n + 1, i => by simp [monK, monK_zero n (i + 1)]

@[simp] theorem eval_nil (nv : Nat) : eval x nv [] = 0 := rfl
@[simp] theorem eval_cons (nv : Nat) (c : ℤ) (k : Nat) (p : Poly) :
    eval x nv ((c, k) :: p) = (c : R) * monK x 0 nv k + eval x nv p := rfl

theorem eval_append (nv : Nat) : ∀ (p q : Poly), eval x nv (p ++ q) = eval x nv p + eval x nv q
  | [], q => by simp
  | (c, m) :: p, q => by simp [eval_append nv p q]; ring

theorem eval_addF (nv : Nat) : ∀ (n : Nat) (p q : Poly), eval x nv (addF n p q) = eval x nv p + eval x nv q
  | 0, p, q => by simp [addF, eval_append]
  | _ + 1, [], q => by simp [addF]
  | _ + 1, (c, m) :: p, [] => by simp [addF]
  | n + 1, (c, m) :: p, (d, k) :: q => by
    simp only [addF]
    cases hmk : Nat.beq m k
    · cases hlt : Nat.blt m k
      · simp only [Bool.cond_false, eval_cons, eval_addF nv n ((c, m) :: p) q]; ring
      · simp only [Bool.cond_false, Bool.cond_true, eval_cons, eval_addF nv n p ((d, k) :: q)]; ring
    · have hmk' : m = k := Nat.eq_of_beq_eq_true hmk
      subst hmk'
      cases hs : (c + d == 0)
      · simp only [Bool.cond_true, Bool.cond_false, eval_cons, eval_addF nv n p q]; push_cast; ring
      · have hs' : c + d = 0 := by simpa using hs
        have hd : d = -c := by omega
        subst hd
        simp only [Bool.cond_true, eval_cons, eval_addF nv n p q]; push_cast; ring

theorem eval_add (nv : Nat) (p q : Poly) : eval x nv (add p q) = eval x nv p + eval x nv q :=
  eval_addF nv _ _ _

theorem eval_mulTerm (nv : Nat) (c : ℤ) (m : Nat) (hm : m &&& gd nv = 0) : ∀ q : Poly, allOk (gd nv) q = true →
    eval x nv (mulTerm c m q) = (c : R) * monK x 0 nv m * eval x nv q
  | [] , _ => by simp [mulTerm]
  | (d, k) :: q, h => by
    simp only [allOk, Bool.and_eq_true, okK] at h
    have hk : k &&& gd nv = 0 := Nat.eq_of_beq_eq_true h.1
    simp only [mulTerm, eval_cons, eval_mulTerm nv c m hm q h.2, monK_add nv 0 m k hm hk]; push_cast; ring

/-- sum of a list of polynomials, semantically. -/
def evalL (nv : Nat) : List Poly → R
  | [] => 0
  | a :: l => eval x nv a + evalL nv l

theorem evalL_foldr (nv : Nat) : ∀ l : List Poly, eval x nv (l.foldr add []) = evalL (x := x) nv l
  | [] => rfl
  | a :: l => by simp [List.foldr, eval_add, evalL, evalL_foldr nv l]

theorem evalL_pairUp (nv : Nat) : ∀ l : List Poly, evalL (x := x) nv (pairUp l) = evalL (x := x) nv l
  | [] => rfl
  | [a] => rfl
  | a :: b :: r => by simp [pairUp, evalL, eval_add, evalL_pairUp nv r]; ring

theorem eval_sumF (nv : Nat) : ∀ (n : Nat) (l : List Poly), eval x nv (sumF n l) = evalL (x := x) nv l
  | 0, l => evalL_foldr nv l
  | _ + 1, [] => rfl
  | _ + 1, [a] => by simp [sumF, evalL]
  | n + 1, a :: b :: r => by rw [sumF, eval_sumF nv n, evalL_pairUp]

theorem evalL_append (nv : Nat) : ∀ (l l' : List Poly), evalL (x := x) nv (l ++ l') = evalL (x := x) nv l + evalL (x := x) nv l'
  | [], l' => by simp [evalL]
  | a :: l, l' => by simp [evalL, evalL_append nv l l']; ring

theorem evalL_pieces (nv : Nat) : ∀ (p q : Poly), allOk (gd nv) p = true → allOk (gd nv) q = true →
    evalL (x := x) nv (pieces p q) = eval x nv p * eval x nv q
  | [], q, _, _ => by simp [pieces, evalL]
  | (c, m) :: p, q, hp, hq => by
    simp only [allOk, Bool.and_eq_true, okK] at hp
    have hm : m &&& gd nv = 0 := Nat.eq_of_beq_eq_true hp.1
    have := evalL_pieces nv p q hp.2 hq
    simp only [pieces, List.map_cons, evalL] at this ⊢
    rw [this, eval_mulTerm nv c m hm q hq, eval_cons]; ring

/-- soundness: if every gᵢ vanishes at x and the checker accepts, then F vanishes at x. -/
theorem checkComb_sound {nv : Nat} {cs : List (Poly × Poly)} {F : Poly} (h : checkComb nv cs F = true)
    (hz : ∀ cg ∈ cs, eval x nv cg.2 = 0) : eval x nv F = 0 := by
  unfold checkComb comb at h
  cases hall : cs.all (fun cg => allOk (gd nv) cg.1 && allOk (gd nv) cg.2)
  · simp [hall] at h
  · simp only [hall, Bool.cond_true] at h
    have hF : sumT (cs.flatMap (fun cg => pieces cg.1 cg.2)) = F := by simpa using h
    rw [← hF, sumT, eval_sumF]
    have hall' := List.all_eq_true.mp hall
    clear hF h hall
    induction cs with
    | nil => rfl
    | cons cg cs ih =>
      rw [List.flatMap_cons, evalL_append]
      have h1 := hall' cg (by simp)
      simp only [Bool.and_eq_true] at h1
      rw [evalL_pieces nv cg.1 cg.2 h1.1 h1.2, hz cg (by simp), mul_zero, zero_add]
      exact ih (fun c hc => hz c (by simp [hc])) (fun c hc => hall' c (by simp [hc]))

/-- final step: a certificate `Σ cᵢ·gᵢ = N` with a nonzero integer constant `N` is contradictory. -/
theorem checkComb_false [CharZero R] {nv : Nat} {cs : List (Poly × Poly)} {N : ℤ} (hN : N ≠ 0)
    (h : checkComb nv cs [(N, 0)] = true) (hz : ∀ cg ∈ cs, eval x nv cg.2 = 0) : False := by
  have := checkComb_sound h hz
  simp [monK_zero] at this
  exact hN this
end Eval
end RK
