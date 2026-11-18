import FixedRootRemoval
import BackingPlan

namespace ElfDenotation.PreparedRemoval
open Growth NameOnly.RuntimeCore DirectBoundary IsolatedLoad

/-- Construct bytes from the actual source interpretation and a numeric destination. -/
def prepare (src : Buffer) (before : Boundary src) (rw : Program) (sink budget : Nat) :
    Except String {target : Buffer // target.size ≤ budget} := do
  let edited ← FixedRootRemoval.remove src before
  let placement ← makePlacement src edited rw.offset.val rw.fileSize.val sink budget
    (offsetFields before.image rw sink)
  return ⟨emit before.image.order placement, within_budget placement⟩

theorem succeeds (src : Buffer) (before : Boundary src) (rw : Program)
    (tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (shiftFits : before.image.layout.program.offset.val +
      (before.image.layout.program.fileSize.val-16) ≤ src.size)
    (bodyFits : rw.offset.val+rw.fileSize.val ≤ src.size) (placed : src.size ≤ sink)
    (affordable : sink+rw.fileSize.val ≤ budget)
    (offsets : GoodOffsets src.size (offsetFields before.image rw sink)) :
    ∃ target, prepare src before rw sink budget = .ok target := by
  obtain ⟨edited, edit, size⟩ := FixedRootRemoval.success src before tags tight shiftFits
  obtain ⟨plan, make⟩ := makePlacement_succeeds (size ▸ bodyFits) placed affordable offsets
  refine ⟨⟨emit before.image.order plan, within_budget plan⟩, ?_⟩
  simp [prepare, edit, make, Bind.bind, Except.bind, pure, Except.pure]

end ElfDenotation.PreparedRemoval
