import Mathlib
/-- Degenerate case of part 1 is excluded by `hL` alone (user-supplied, t493u). Compiles (core V). Wiring: L482Param.onesQ_not_mem_W (t509u). -/
lemma degen_closed_false (a XP XQ : ℂ)
    (h : ∀ s : ℂ, (3 + s*XP) * (12*(1+s*a)*(1+s*(a+1))*((1+s*a)+(1+s*(a+1))))
        + (2 + s*XQ) * (6*(1+s*a)^2*((1+s*a)+3*(1+s*(a+1)))) = 120) : False := by
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have : (1:ℂ) = 0 := by
    linear_combination
      (7*XP*a^2/24 + 109*XP*a/288 + 74603*XP/559872 + 7*XQ*a^2/24 + 865*XQ*a/3456 + 18425*XQ/559872 + 275*a^3/288 + 24007*a^2/15552 + 37159*a/186624 + 19745/93312) * h1
      + (-7*XP*a^2/384 - 137*XP*a/1728 - 45491*XP/746496 - 7*XQ*a^2/384 - 107*XQ*a/1728 + 181*XQ/186624 - 275*a^3/1152 - 4061*a^2/10368 + 153599*a/248832 - 5509/62208) * h2
      + (373*XP*a/23328 + 10793*XP/559872 + 349*XQ*a/93312 - 6241*XQ/559872 + 275*a^3/7776 - 2513*a^2/46656 - 34889*a/62208 - 545/93312) * h3
      + (-91*XP*a/27648 - 2303*XP/559872 + 25891*XQ/8957952 + 8123*a^2/248832 + 200467*a/1492992 + 7237/1492992) * h4
  exact one_ne_zero this

#print axioms degen_closed_false
