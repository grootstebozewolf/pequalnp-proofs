import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/- Verbatim copy of aH and G3 from lean/PEqualNP/Outside/L_gct_215.lean (aH: line 8, G3: line 178).
   Used only because building L_gct_215 itself exceeds the 4 GiB anon-RSS cap on this box. -/
noncomputable section
abbrev aH := Fin 5 → ℂ
def G3 (j : Fin 5) (x y z : aH) : ℂ := ∑ l, ∑ m, ∑ n, if j = l ∨ j = m ∨ j = n ∨ l = m ∨ l = n ∨ m = n then 0 else x l * y m * z n
