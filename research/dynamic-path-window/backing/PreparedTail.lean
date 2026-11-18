import PreparedRemoval
import PlacementCoordinates
import RelocatedPrefix
import SourceTailBridge

namespace ElfDenotation.PreparedRemoval
open Growth NameOnly.RuntimeCore DirectBoundary IsolatedLoad

/-- Source-only construction law at the actual byte-producing caller. -/
theorem realizes_tail (src : Buffer) (before : Boundary src) (rw : Program)
    (tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (starts : rw.offset.val ≤ before.image.layout.program.offset.val)
    (covered : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤
      rw.offset.val+rw.fileSize.val)
    (bodyFits : rw.offset.val+rw.fileSize.val ≤ src.size) (placed : src.size ≤ sink)
    (affordable : sink+rw.fileSize.val ≤ budget)
    (offsets : GoodOffsets src.size (offsetFields before.image rw sink)) :
    ∃ target, prepare src before rw sink budget = .ok target ∧
      dynamicPrefix target.val before.image.order
        (sink+(before.image.layout.program.offset.val-rw.offset.val))
        (before.image.layout.program.fileSize.val/16) = .ok before.image.dynamic.rows.tail := by
  let base := before.image.layout.program.offset.val
  let size := before.image.layout.program.fileSize.val
  have fit : base+(size-16) ≤ src.size := by dsimp [base,size]; omega
  let edited := FixedRootRemoval.emit src base size fit
  have edit : FixedRootRemoval.remove src before = .ok edited := by
    simp [FixedRootRemoval.remove,tags,tight,base,size,fit,edited]
  have body : rw.offset.val+rw.fileSize.val ≤ edited.size := by
    simpa [edited,FixedRootRemoval.emit_size] using bodyFits
  obtain ⟨p, made⟩ := makePlacement_succeeds body placed affordable offsets
  obtain ⟨start,width,destination⟩ := coordinates p made
  have lo : p.oldStart ≤ base := start ▸ starts
  have hi : base+(size-16) ≤ p.oldStart+p.width := by rw [start,width]; dsimp [base,size]; omega
  have backed : base+size ≤ src.size := by dsimp [base,size]; omega
  have shape := tight
  simp only [FixedRootRemoval.tightExtent,Bool.and_eq_true,beq_iff_eq] at shape
  have capacity : size = (before.image.dynamic.rows.length+1)*16 := shape.1
  have enough : 16*before.image.dynamic.rows.length ≤ size-16 := by omega
  have walk := RelocatedTail.dynamic_prefix (order := before.image.order)
    src base size fit p lo hi backed enough
  have tail := walk.trans (RelocatedTail.source_tail before tags tight)
  refine ⟨⟨emit before.image.order p,within_budget p⟩, ?_, ?_⟩
  · simp [prepare,edit,made,Bind.bind,Except.bind,pure,Except.pure]
  · change dynamicPrefix _ _ (sink+(base-rw.offset.val)) (size/16) = _
    simpa [capacity,destination,start] using
      RelocatedTail.tail_full_fuel before.image.dynamic.rows tail

end ElfDenotation.PreparedRemoval
