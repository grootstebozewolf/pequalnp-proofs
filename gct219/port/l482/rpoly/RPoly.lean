import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
/-!
  RPoly: a small reflective polynomial-identity checker (t532u).
  Polynomials are lists of (ℚ coefficient, dense exponent vector).  All operations are
  structurally recursive (fuel where needed) so the kernel can evaluate them with
  `decide +kernel`.  Soundness never assumes sortedness: equal monomials are only
  combined after a `==` test (LawfulBEq).  Sortedness only matters for completeness.
-/
namespace RP
set_option linter.unusedSectionVars false

abbrev Mon := List Nat
abbrev Poly := List (ℚ × Mon)

/-! ### computable part -/

def mmul : Mon → Mon → Mon
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: mmul as bs

def mlt : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then mlt as bs else Nat.blt a b

def addF : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, (c, m) :: p, [] => (c, m) :: p
  | n + 1, (c, m) :: p, (d, k) :: q =>
    if m == k then
      (if c + d == 0 then addF n p q else (c + d, m) :: addF n p q)
    else if mlt m k then (c, m) :: addF n p ((d, k) :: q)
    else (d, k) :: addF n ((c, m) :: p) q

def add (p q : Poly) : Poly := addF (p.length + q.length) p q

def mulTerm (c : ℚ) (m : Mon) : Poly → Poly
  | [] => []
  | (d, k) :: q => (c * d, mmul m k) :: mulTerm c m q

def mul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => add (mulTerm c m q) (mul p q)

def normF : Nat → Poly → Poly
  | 0, p => p
  | _ + 1, [] => []
  | _ + 1, [(c, m)] => if c == 0 then [] else [(c, m)]
  | n + 1, (c, m) :: (d, k) :: p =>
    let l := (c, m) :: (d, k) :: p
    add (normF n (l.take (l.length / 2))) (normF n (l.drop (l.length / 2)))

def norm (p : Poly) : Poly := normF p.length p

def npow (one : Poly) (p : Poly) : Nat → Poly
  | 0 => one
  | n + 1 => mul p (npow one p n)

def unitM (nv i : Nat) : Mon := List.replicate i 0 ++ [1] ++ List.replicate (nv - i - 1) 0

/-- expression AST; `p` embeds an explicit polynomial literal. -/
inductive E where
  | c (q : ℚ) | v (i : Nat) | p (q : Poly)
  | add (a b : E) | sub (a b : E) | mul (a b : E) | neg (a : E) | pow (a : E) (n : Nat)
  deriving Inhabited

def E.toPoly (nv : Nat) : E → Poly
  | .c q => if q == 0 then [] else [(q, List.replicate nv 0)]
  | .v i => [(1, unitM nv i)]
  | .p q => q
  | .add a b => RP.add (a.toPoly nv) (b.toPoly nv)
  | .sub a b => RP.add (a.toPoly nv) (mulTerm (-1) [] (b.toPoly nv))
  | .mul a b => RP.mul (a.toPoly nv) (b.toPoly nv)
  | .neg a => mulTerm (-1) [] (a.toPoly nv)
  | .pow a n => npow [(1, List.replicate nv 0)] (a.toPoly nv) n

def monBind (σ : Nat → E) : Nat → Mon → E
  | _, [] => .c 1
  | i, e :: es => .mul (.pow (σ i) e) (monBind σ (i + 1) es)

def polyBind (σ : Nat → E) : Poly → E
  | [] => .c 0
  | (c, m) :: p => .add (.mul (.c c) (monBind σ 0 m)) (polyBind σ p)

/-- simultaneous substitution of variables by expressions. -/
def E.bind (σ : Nat → E) : E → E
  | .c q => .c q
  | .v i => σ i
  | .p q => polyBind σ q
  | .add a b => .add (a.bind σ) (b.bind σ)
  | .sub a b => .sub (a.bind σ) (b.bind σ)
  | .mul a b => .mul (a.bind σ) (b.bind σ)
  | .neg a => .neg (a.bind σ)
  | .pow a n => .pow (a.bind σ) n

/-- the checker: `a - b` normalises to the zero polynomial. -/
def checkEq (nv : Nat) (a b : E) : Bool := (E.sub a b).toPoly nv == []

/-! ### semantics -/

section Eval
variable {R : Type*} [Field R] [CharZero R] (x : Nat → R)

def monE : Nat → Mon → R
  | _, [] => 1
  | i, e :: es => x i ^ e * monE (i + 1) es

def eval : Poly → R
  | [] => 0
  | (c, m) :: p => (c : R) * monE x 0 m + eval p

def E.eval : E → R
  | .c q => (q : R)
  | .v i => x i
  | .p q => RP.eval x q
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => -a.eval
  | .pow a n => a.eval ^ n

variable {x}

theorem monE_mmul : ∀ (i : Nat) (a b : Mon), monE x i (mmul a b) = monE x i a * monE x i b
  | i, [], b => by simp [mmul, monE]
  | i, a :: as, [] => by simp [mmul, monE]
  | i, a :: as, b :: bs => by
    simp only [mmul, monE, monE_mmul (i + 1) as bs, pow_add]; ring

theorem monE_replicate0 : ∀ (i n : Nat), monE x i (List.replicate n 0) = 1
  | i, 0 => by simp [monE]
  | i, n + 1 => by simp [List.replicate_succ, monE, monE_replicate0 (i + 1) n]

theorem monE_append : ∀ (i : Nat) (a b : Mon), monE x i (a ++ b) = monE x i a * monE x (i + a.length) b
  | i, [], b => by simp [monE]
  | i, e :: es, b => by
    simp only [List.cons_append, monE, monE_append (i + 1) es b, List.length_cons]
    rw [show i + 1 + es.length = i + (es.length + 1) by omega]; ring

theorem monE_unitM (nv i : Nat) : monE x 0 (unitM nv i) = x i := by
  simp [unitM, monE_append, monE_replicate0, monE]

@[simp] theorem eval_nil : eval x [] = 0 := rfl
@[simp] theorem eval_cons (c : ℚ) (m : Mon) (p : Poly) :
    eval x ((c, m) :: p) = (c : R) * monE x 0 m + eval x p := rfl

theorem eval_append : ∀ (p q : Poly), eval x (p ++ q) = eval x p + eval x q
  | [], q => by simp
  | (c, m) :: p, q => by simp [eval_append p q]; ring

theorem eval_addF : ∀ (n : Nat) (p q : Poly), eval x (addF n p q) = eval x p + eval x q
  | 0, p, q => by simp [addF, eval_append]
  | _ + 1, [], q => by simp [addF]
  | _ + 1, (c, m) :: p, [] => by simp [addF]
  | n + 1, (c, m) :: p, (d, k) :: q => by
    simp only [addF]
    by_cases hmk : (m == k) = true
    · have hmk' : m = k := by simpa using hmk
      subst hmk'
      rw [if_pos hmk]
      by_cases hs : (c + d == 0) = true
      · have hs' : c + d = 0 := by simpa using hs
        have hd : d = -c := eq_neg_of_add_eq_zero_right hs'
        subst hd
        rw [if_pos hs, eval_addF n p q]
        simp only [eval_cons]; push_cast; ring
      · rw [if_neg hs]; simp only [eval_cons, eval_addF n p q]; push_cast; ring
    · rw [if_neg hmk]
      by_cases hlt : mlt m k = true
      · rw [if_pos hlt]; simp only [eval_cons, eval_addF n p ((d, k) :: q)]; ring
      · rw [if_neg hlt]; simp only [eval_cons, eval_addF n ((c, m) :: p) q]; ring

theorem eval_add (p q : Poly) : eval x (add p q) = eval x p + eval x q := eval_addF _ _ _

theorem eval_mulTerm (c : ℚ) (m : Mon) : ∀ q : Poly,
    eval x (mulTerm c m q) = (c : R) * monE x 0 m * eval x q
  | [] => by simp [mulTerm]
  | (d, k) :: q => by
    simp only [mulTerm, eval_cons, eval_mulTerm c m q, monE_mmul]; push_cast; ring

theorem eval_mul : ∀ (p q : Poly), eval x (mul p q) = eval x p * eval x q
  | [], q => by simp [mul]
  | (c, m) :: p, q => by simp only [mul, eval_add, eval_mulTerm, eval_mul p q, eval_cons]; ring

theorem eval_normF : ∀ (n : Nat) (p : Poly), eval x (normF n p) = eval x p
  | 0, p => rfl
  | _ + 1, [] => rfl
  | _ + 1, [(c, m)] => by
    simp only [normF]
    split_ifs with h
    · have : c = 0 := by simpa using h
      simp [this]
    · rfl
  | n + 1, (c, m) :: (d, k) :: p => by
    simp only [normF, eval_add, eval_normF n]
    rw [← eval_append, List.take_append_drop]

theorem eval_norm (p : Poly) : eval x (norm p) = eval x p := eval_normF _ _

theorem eval_npow (one p : Poly) (h1 : eval x one = 1) : ∀ n, eval x (npow one p n) = eval x p ^ n
  | 0 => by simp [npow, h1]
  | n + 1 => by simp [npow, eval_mul, eval_npow one p h1 n, pow_succ]; ring

theorem E.eval_toPoly (nv : Nat) : ∀ e : E, RP.eval x (e.toPoly nv) = e.eval x
  | .c q => by
    simp only [E.toPoly, E.eval]
    split_ifs with h
    · have : q = 0 := by simpa using h
      simp [this]
    · simp [monE_replicate0]
  | .v i => by simp [E.toPoly, E.eval, monE_unitM]
  | .p q => rfl
  | .add a b => by simp [E.toPoly, E.eval, eval_add, E.eval_toPoly nv a, E.eval_toPoly nv b]
  | .sub a b => by
    simp [E.toPoly, E.eval, eval_add, eval_mulTerm, E.eval_toPoly nv a, E.eval_toPoly nv b, monE]; ring
  | .mul a b => by simp [E.toPoly, E.eval, eval_mul, E.eval_toPoly nv a, E.eval_toPoly nv b]
  | .neg a => by simp [E.toPoly, E.eval, eval_mulTerm, E.eval_toPoly nv a, monE]
  | .pow a n => by
    simp only [E.toPoly, E.eval]
    rw [eval_npow _ _ (by simp [monE_replicate0]), E.eval_toPoly nv a]

theorem eval_monBind (σ : Nat → E) : ∀ (i : Nat) (m : Mon),
    (monBind σ i m).eval x = monE (fun j => (σ j).eval x) i m
  | i, [] => by simp [monBind, monE, E.eval]
  | i, e :: es => by simp [monBind, monE, E.eval, eval_monBind σ (i + 1) es]

theorem eval_polyBind (σ : Nat → E) : ∀ q : Poly,
    (polyBind σ q).eval x = RP.eval (fun j => (σ j).eval x) q
  | [] => by simp [polyBind, E.eval]
  | (c, m) :: p => by simp [polyBind, E.eval, eval_monBind, eval_polyBind σ p]

theorem E.eval_bind (σ : Nat → E) : ∀ e : E, (e.bind σ).eval x = e.eval (fun i => (σ i).eval x)
  | .c q => rfl
  | .v i => rfl
  | .p q => by simp [E.bind, E.eval, eval_polyBind]
  | .add a b => by simp [E.bind, E.eval, E.eval_bind σ a, E.eval_bind σ b]
  | .sub a b => by simp [E.bind, E.eval, E.eval_bind σ a, E.eval_bind σ b]
  | .mul a b => by simp [E.bind, E.eval, E.eval_bind σ a, E.eval_bind σ b]
  | .neg a => by simp [E.bind, E.eval, E.eval_bind σ a]
  | .pow a n => by simp [E.bind, E.eval, E.eval_bind σ a]

/-- soundness of the checker. -/
theorem checkEq_sound {nv : Nat} {a b : E} (h : checkEq nv a b = true) (x : Nat → R) :
    a.eval x = b.eval x := by
  have h0 : (E.sub a b).toPoly nv = [] := by simpa [checkEq] using h
  have := E.eval_toPoly (x := x) nv (E.sub a b)
  rw [h0] at this
  simp only [eval_nil, E.eval] at this
  exact (sub_eq_zero.mp this.symm)

end Eval
end RP
