/-- At one lookup, none continues searching. A terminal loader error can be
    included in α alongside a provider identity if the context observes it. -/
private abbrev first (stages : List (Option α)) := stages.findSome? id

/-- One original recipe key is absent, or runs exactly the requester's sole
    directory search with the same expansion, requester, name and resources.
    Parent, environment and default outcomes are deliberately unconstrained. -/
theorem faithfulSingleHint (runpath useHint : Bool)
    (own ancestors environment rest : Option α) :
    let hint := if useHint then own else none
    (if runpath then first [environment,hint,own,rest]
     else first [own,ancestors,environment,hint,rest]) =
    (if runpath then first [environment,own,rest]
     else first [own,ancestors,environment,rest]) := by
  cases runpath <;> cases useHint <;> cases own <;> cases ancestors <;> cases environment <;> rfl

#print axioms faithfulSingleHint
