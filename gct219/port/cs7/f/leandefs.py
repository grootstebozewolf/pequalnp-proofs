HDR = '''import PEqualNP.Outside.L_gct_215
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa
'''
DEFS = '''def Q1 (x : Fin 5 → ℂ) (t : aC) : ℂ :=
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
/-- csF coordinates: e' (Fourier, cols 3,4 zero) and vs (Fourier on cols 0..2, aA = 1 on cols 3,4); l = −d. -/
noncomputable def MSF (c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1 : ℂ) : aC :=
  a0 • liftM ![p0, 0, 0, q0, 0] (cQm (aEm c0 c1 c2 e0 e1 e2)) l0 + a1 • liftM ![p1, 0, 0, q1, 0] (cQm (aSm c0 c1 c2 s0 s1 s2)) l1
def uB : Fin 3 → Fin 5 → ℂ := ![![1, -1, 0, 0, 0], ![1, 0, -1, 0, 0], ![0, 0, 0, 1, -1]]
def LN (t : aC) : Prop := cW t = 0 ∧ pQ t = 0 ∧ pR t = 0 ∧ yW t = 0 ∧ ∀ m, Q1 (uB m) t = 0 ∧ R1 (uB m) t = 0 ∧ Y1 (uB m) t = 0
'''
FTR = '''
end Br
end PEqualNP.Outside.L_gct_215
'''
