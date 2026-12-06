import PEqualNP.Outside.L_gct_215
import SubC_www0
import SubC_www1
import SubC_www2
import SubC_wwW0
import SubC_wwW1
import SubC_wwW2
import SubC_wWw0
import SubC_wWw1
import SubC_wWw2
import SubC_Www0
import SubC_Www1
import SubC_Www2
open PEqualNP.Outside.L_gct_215
noncomputable section
namespace PEqualNP.Outside.L_gct_215
namespace Br
open Aa
theorem subCore_www (c0 c1 c2 : ℂ) (hc : c0 ^ 2 + c0 + 1 = 0) (h1 : c1 = c0) (h2 : c2 = c0)
    (e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)
    (hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))
    (H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1)) : False := by
  subst h1 h2
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core_www0 hc H
  · exact core_www1 hc H
  · exact core_www2 hc H
theorem subCore_wwW (c0 c1 c2 : ℂ) (hc : c0 ^ 2 + c0 + 1 = 0) (h1 : c1 = c0) (h2 : c2 = -1 - c0)
    (e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)
    (hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))
    (H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1)) : False := by
  subst h1 h2
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core_wwW0 hc H
  · exact core_wwW1 hc H
  · exact core_wwW2 hc H
theorem subCore_wWw (c0 c1 c2 : ℂ) (hc : c0 ^ 2 + c0 + 1 = 0) (h1 : c1 = -1 - c0) (h2 : c2 = c0)
    (e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)
    (hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))
    (H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1)) : False := by
  subst h1 h2
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core_wWw0 hc H
  · exact core_wWw1 hc H
  · exact core_wWw2 hc H
theorem subCore_Www (c0 c1 c2 : ℂ) (hc : c1 ^ 2 + c1 + 1 = 0) (h1 : c0 = -1 - c1) (h2 : c2 = c1)
    (e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 : ℂ)
    (hk : (e0 = 1 ∧ s0 = 0) ∨ (e1 = 1 ∧ s1 = 0) ∨ (e2 = 1 ∧ s2 = 0))
    (H : ∀ a0 a1, LN (MSF c0 c1 c2 e0 e1 e2 s0 s1 s2 l0 l1 p0 q0 p1 q1 a0 a1)) : False := by
  subst h1 h2
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core_Www0 hc H
  · exact core_Www1 hc H
  · exact core_Www2 hc H

end Br
end PEqualNP.Outside.L_gct_215
#print axioms PEqualNP.Outside.L_gct_215.Br.subCore_www
#print axioms PEqualNP.Outside.L_gct_215.Br.subCore_wwW
#print axioms PEqualNP.Outside.L_gct_215.Br.subCore_wWw
#print axioms PEqualNP.Outside.L_gct_215.Br.subCore_Www
