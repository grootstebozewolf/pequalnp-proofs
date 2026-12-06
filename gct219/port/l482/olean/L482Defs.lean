import SubDefs
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa
/-- v0 = m1•A1 + m2•A2 + n1•B1 + n2•B2 in aA coordinates (A_i on cols 0..2, B_i on cols 3,4). -/
def V482 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (m1 m2 n1 n2 : ℂ) (r : Fin 3) : Fin 5 → ℂ :=
  ![m1 * A1 r 0 + m2 * A2 r 0, m1 * A1 r 1 + m2 * A2 r 1, m1 * A1 r 2 + m2 * A2 r 2,
    n1 * B1 r 0 + n2 * B2 r 0, n1 * B1 r 1 + n2 * B2 r 1]
def lc4 (m1 m2 n1 n2 : ℂ) (x : Fin 4 → ℂ) : ℂ := m1 * x 0 + m2 * x 1 + n1 * x 2 + n2 * x 3
/-- level L = rowZ U_η + 4 lifts: row 0 = Σ (p_k e0 + q_k e3), rows 1..3 = cQ(v0) + Σ λ_k. -/
noncomputable def M482 (A1 A2 : Fin 3 → Fin 3 → ℂ) (B1 B2 : Fin 3 → Fin 2 → ℂ) (l p q : Fin 4 → ℂ) (m1 m2 n1 n2 : ℂ) : aC :=
  fun x => (![![lc4 m1 m2 n1 n2 p, 0, 0, lc4 m1 m2 n1 n2 q, 0],
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 0 j + lc4 m1 m2 n1 n2 l,
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 1 j + lc4 m1 m2 n1 n2 l,
    fun j => cQm (V482 A1 A2 B1 B2 m1 m2 n1 n2) 2 j + lc4 m1 m2 n1 n2 l] : Fin 4 → Fin 5 → ℂ) x.1 x.2
def cs5 (V : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := V 0 j + V 1 j + V 2 j
def e5 (V : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := V 0 j * V 1 j + V 0 j * V 2 j + V 1 j * V 2 j
def S1x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ := ∑ l, if l = j then 0 else Z 0 l + Z 1 l + Z 2 l
def rx (Z : Fin 3 → Fin 5 → ℂ) (r : Fin 3) (j : Fin 5) : ℂ := ∑ l, if l = j then 0 else Z r l
def Q2x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  rx Z 0 j * rx Z 1 j + rx Z 0 j * rx Z 2 j + rx Z 1 j * rx Z 2 j -
    ∑ l, if l = j then 0 else Z 0 l * Z 1 l + Z 0 l * Z 2 l + Z 1 l * Z 2 l
def G3x (Z : Fin 3 → Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  ∑ l, ∑ m, ∑ n, if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else Z 0 l * Z 1 m * Z 2 n
/-- layer A at one pair of columns: aV, e2 and S1, Q2, G3 of cQ(v0) agree. -/
def LAc (V : Fin 3 → Fin 5 → ℂ) (j k : Fin 5) : Prop :=
  cs5 V j = cs5 V k ∧ e5 V j = e5 V k ∧ S1x (cQm V) j = S1x (cQm V) k ∧ Q2x (cQm V) j = Q2x (cQm V) k ∧
    G3x (cQm V) j = G3x (cQm V) k
def LA482 (V : Fin 3 → Fin 5 → ℂ) : Prop := LAc V 1 0 ∧ LAc V 2 0 ∧ LAc V 4 3
end Br
end PEqualNP.Outside.L_gct_215
