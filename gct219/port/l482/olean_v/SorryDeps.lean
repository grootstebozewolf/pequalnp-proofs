import Port7m_r
/-! t527u: list every constant in the dependency closure of `P7sV` whose own type or value mentions `sorryAx`
    (the declarations that carry a direct `sorry`). Same traversal as `Lean.collectAxioms`. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `PEqualNP.Outside.L_gct_215.Ac.Af.P7sV
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut hits : Array Name := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then hits := hits.push n
    for c in used do
      unless seen.contains c do todo := todo.push c
  let hs := hits.qsort (fun a b => a.toString < b.toString)
  logInfo m!"P7sV closure: {seen.size} constants; sorry-carrying: {hs.size}\n{hs.toList}"
