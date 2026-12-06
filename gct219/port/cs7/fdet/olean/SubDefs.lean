import PEqualNP.Outside.L_gct_215
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa
def Q1 (x : Fin 5 → ℂ) (t : aC) : ℂ :=
  ∑ j, ∑ l, if j = l then 0 else x j * (t (1, l) + t (2, l) + t (3, l))
def R1 (x : Fin 5 → ℂ) (t : aC) : ℂ :=
  ∑ j, ∑ l, ∑ m, if j = l ∨ j = m ∨ l = m then 0 else
    x j * (t (1, l) * t (2, m) + t (1, l) * t (3, m) + t (2, l) * t (3, m))
def Y1 (x : Fin 5 → ℂ) (t : aC) : ℂ :=
  ∑ j, ∑ l, ∑ m, ∑ n, if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else
    x j * t (1, l) * t (2, m) * t (3, n)
lemma s5 (f : Fin 5 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]; ring
def fC (c : ℂ) (r : Fin 3) : ℂ := (![1, c, -1 - c] : Fin 3 → ℂ) r
def aEm (c0 c1 c2 x0 x1 x2 : ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  (![fC c0 r * x0, fC c1 r * x1, fC c2 r * x2, 0, 0] : Fin 5 → ℂ) j
noncomputable def aKm (c0 c1 c2 y0 y1 y2 : ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  (![1/3 + fC c0 r * (y0 - 1/3), 1/3 + fC c1 r * (y1 - 1/3), 1/3 + fC c2 r * (y2 - 1/3), 0, 0] : Fin 5 → ℂ) j
def aSm (c0 c1 c2 s0 s1 s2 : ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  (![fC c0 r * s0, fC c1 r * s1, fC c2 r * s2, 1, 1] : Fin 5 → ℂ) j
noncomputable def cQm (a : Fin 3 → Fin 5 → ℂ) (r : Fin 3) (j : Fin 5) : ℂ :=
  a r j - (a r 0 + a r 1 + a r 2 + a r 3 + a r 4) / 3
noncomputable def liftM (top : Fin 5 → ℂ) (bot : Fin 3 → Fin 5 → ℂ) (d : ℂ) : aC := fun p =>
  (![top, fun j => bot 0 j - d, fun j => bot 1 j - d, fun j => bot 2 j - d] : Fin 4 → Fin 5 → ℂ) p.1 p.2
noncomputable def MS (c0 c1 c2 x0 x1 x2 y0 y1 y2 d1 d2 p1 q1 p2 q2 α β : ℂ) : aC :=
  α • liftM ![p1, 0, 0, q1, 0] (cQm (aEm c0 c1 c2 x0 x1 x2)) d1 + β • liftM ![p2, 0, 0, q2, 0] (cQm (aKm c0 c1 c2 y0 y1 y2)) d2
def uB : Fin 3 → Fin 5 → ℂ := ![![1, -1, 0, 0, 0], ![1, 0, -1, 0, 0], ![0, 0, 0, 1, -1]]
def LN (t : aC) : Prop := cW t = 0 ∧ pQ t = 0 ∧ pR t = 0 ∧ yW t = 0 ∧ ∀ m, Q1 (uB m) t = 0 ∧ R1 (uB m) t = 0 ∧ Y1 (uB m) t = 0
/-- e'-lift and vs-lift in csF coordinates, as explicit matrices -/
noncomputable def M0F (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : aC := fun p =>
  (![![p0, 0, 0, q0, 0],
     ![e0 - (e0 + e1 + e2)/3 - l0, e1 - (e0 + e1 + e2)/3 - l0, e2 - (e0 + e1 + e2)/3 - l0, -(e0 + e1 + e2)/3 - l0, -(e0 + e1 + e2)/3 - l0],
     ![c0*e0 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, c1*e1 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, c2*e2 - (c0*e0 + c1*e1 + c2*e2)/3 - l0, -(c0*e0 + c1*e1 + c2*e2)/3 - l0, -(c0*e0 + c1*e1 + c2*e2)/3 - l0],
     ![(-1-c0)*e0 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, (-1-c1)*e1 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, (-1-c2)*e2 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0, -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0]] : Fin 4 → Fin 5 → ℂ) p.1 p.2
noncomputable def M1F (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : aC := fun p =>
  (![![p1, 0, 0, q1, 0],
     ![s0 - (s0 + s1 + s2 + 2)/3 - l1, s1 - (s0 + s1 + s2 + 2)/3 - l1, s2 - (s0 + s1 + s2 + 2)/3 - l1, 1 - (s0 + s1 + s2 + 2)/3 - l1, 1 - (s0 + s1 + s2 + 2)/3 - l1],
     ![c0*s0 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, c1*s1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, c2*s2 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1, 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1],
     ![(-1-c0)*s0 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, (-1-c1)*s1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, (-1-c2)*s2 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1, 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1]] : Fin 4 → Fin 5 → ℂ) p.1 p.2
/-- csF matrix: a0 • (e'-lift) + a1 • (vs-lift) -/
noncomputable def MSF (c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 : ℂ) : aC :=
  a0 • M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 + a1 • M1F c0 c1 c2 s0 s1 s2 l1 p1 q1

lemma M0F_zero (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) (j : Fin 5) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, j) = (![p0, 0, 0, q0, 0] : Fin 5 → ℂ) j := rfl
lemma M1F_zero (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) (j : Fin 5) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, j) = (![p1, 0, 0, q1, 0] : Fin 5 → ℂ) j := rfl
lemma M0F_succ (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) (r : Fin 3) (j : Fin 5) :
    M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (r.succ, j) = cQm (aEm c0 c1 c2 e0 e1 e2) r j - l0 := by
  fin_cases r <;> fin_cases j <;> simp [M0F, cQm, aEm, fC] <;> ring
lemma M1F_succ (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) (r : Fin 3) (j : Fin 5) :
    M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (r.succ, j) = cQm (aSm c0 c1 c2 s0 s1 s2) r j - l1 := by
  fin_cases r <;> fin_cases j <;> simp [M1F, cQm, aSm, fC] <;> ring

@[simp] lemma M0F_00 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, 0) = p0 := rfl
@[simp] lemma M0F_01 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, 1) = 0 := rfl
@[simp] lemma M0F_02 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, 2) = 0 := rfl
@[simp] lemma M0F_03 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, 3) = q0 := rfl
@[simp] lemma M0F_04 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (0, 4) = 0 := rfl
@[simp] lemma M0F_10 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (1, 0) = e0 - (e0 + e1 + e2)/3 - l0 := rfl
@[simp] lemma M0F_11 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (1, 1) = e1 - (e0 + e1 + e2)/3 - l0 := rfl
@[simp] lemma M0F_12 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (1, 2) = e2 - (e0 + e1 + e2)/3 - l0 := rfl
@[simp] lemma M0F_13 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (1, 3) = -(e0 + e1 + e2)/3 - l0 := rfl
@[simp] lemma M0F_14 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (1, 4) = -(e0 + e1 + e2)/3 - l0 := rfl
@[simp] lemma M0F_20 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (2, 0) = c0*e0 - (c0*e0 + c1*e1 + c2*e2)/3 - l0 := rfl
@[simp] lemma M0F_21 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (2, 1) = c1*e1 - (c0*e0 + c1*e1 + c2*e2)/3 - l0 := rfl
@[simp] lemma M0F_22 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (2, 2) = c2*e2 - (c0*e0 + c1*e1 + c2*e2)/3 - l0 := rfl
@[simp] lemma M0F_23 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (2, 3) = -(c0*e0 + c1*e1 + c2*e2)/3 - l0 := rfl
@[simp] lemma M0F_24 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (2, 4) = -(c0*e0 + c1*e1 + c2*e2)/3 - l0 := rfl
@[simp] lemma M0F_30 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (3, 0) = (-1-c0)*e0 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0 := rfl
@[simp] lemma M0F_31 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (3, 1) = (-1-c1)*e1 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0 := rfl
@[simp] lemma M0F_32 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (3, 2) = (-1-c2)*e2 - ((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0 := rfl
@[simp] lemma M0F_33 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (3, 3) = -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0 := rfl
@[simp] lemma M0F_34 (c0 c1 c2 e0 e1 e2 l0 p0 q0 : ℂ) : M0F c0 c1 c2 e0 e1 e2 l0 p0 q0 (3, 4) = -((-1-c0)*e0 + (-1-c1)*e1 + (-1-c2)*e2)/3 - l0 := rfl
@[simp] lemma M1F_00 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, 0) = p1 := rfl
@[simp] lemma M1F_01 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, 1) = 0 := rfl
@[simp] lemma M1F_02 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, 2) = 0 := rfl
@[simp] lemma M1F_03 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, 3) = q1 := rfl
@[simp] lemma M1F_04 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (0, 4) = 0 := rfl
@[simp] lemma M1F_10 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (1, 0) = s0 - (s0 + s1 + s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_11 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (1, 1) = s1 - (s0 + s1 + s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_12 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (1, 2) = s2 - (s0 + s1 + s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_13 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (1, 3) = 1 - (s0 + s1 + s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_14 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (1, 4) = 1 - (s0 + s1 + s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_20 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (2, 0) = c0*s0 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_21 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (2, 1) = c1*s1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_22 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (2, 2) = c2*s2 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_23 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (2, 3) = 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_24 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (2, 4) = 1 - (c0*s0 + c1*s1 + c2*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_30 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (3, 0) = (-1-c0)*s0 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_31 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (3, 1) = (-1-c1)*s1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_32 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (3, 2) = (-1-c2)*s2 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_33 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (3, 3) = 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1 := rfl
@[simp] lemma M1F_34 (c0 c1 c2 s0 s1 s2 l1 p1 q1 : ℂ) : M1F c0 c1 c2 s0 s1 s2 l1 p1 q1 (3, 4) = 1 - ((-1-c0)*s0 + (-1-c1)*s1 + (-1-c2)*s2 + 2)/3 - l1 := rfl
lemma uB_00 : uB 0 0 = 1 := rfl
lemma uB_01 : uB 0 1 = -1 := rfl
lemma uB_02 : uB 0 2 = 0 := rfl
lemma uB_03 : uB 0 3 = 0 := rfl
lemma uB_04 : uB 0 4 = 0 := rfl
lemma uB_10 : uB 1 0 = 1 := rfl
lemma uB_11 : uB 1 1 = 0 := rfl
lemma uB_12 : uB 1 2 = -1 := rfl
lemma uB_13 : uB 1 3 = 0 := rfl
lemma uB_14 : uB 1 4 = 0 := rfl
lemma uB_20 : uB 2 0 = 0 := rfl
lemma uB_21 : uB 2 1 = 0 := rfl
lemma uB_22 : uB 2 2 = 0 := rfl
lemma uB_23 : uB 2 3 = 1 := rfl
lemma uB_24 : uB 2 4 = -1 := rfl

end Br
end PEqualNP.Outside.L_gct_215
