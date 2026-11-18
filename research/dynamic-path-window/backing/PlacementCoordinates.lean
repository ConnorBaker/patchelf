import BackingPlan

namespace ElfDenotation.IsolatedLoad
open Growth

theorem coordinates (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget fields = .ok p) :
    p.oldStart = old ∧ p.width = width ∧ p.sink = sink := by
  unfold makePlacement at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  cases made
  exact ⟨rfl,rfl,rfl⟩

end ElfDenotation.IsolatedLoad
