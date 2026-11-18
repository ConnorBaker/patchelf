import FixedRootRemoval
import SharedWire

namespace ElfDenotation.FixedRootRemoval
open Growth ScheduleAudit ScheduleMaterialization SharedDocument

/-- Exact old false-branch computation, including source guards and errors. -/
theorem remove_eq_legacy (source : Buffer) (before : DirectBoundary.Boundary source) :
    remove source before = (do
      let tags := before.image.dynamic.rows.map fun r => r.1.val
      require ((tags.head? == some 29 || tags.head? == some 15) &&
        (tags.drop 1).all (fun t => t != 29 && t != 15)) "expected one leading path"
      let dyn := before.image.layout.program
      require (dyn.fileSize.val == (tags.length+1)*16 && dyn.memorySize.val == dyn.fileSize.val)
        "trial expects a tight dynamic extent"
      let write ← wireDemand source.size dyn.offset.val (dyn.fileSize.val-16)
        (fun i => source.byte (dyn.offset.val+16+i.val))
      return eagerBuffer [write] (fun i => source.byte i.val)) := by
  by_cases ht : leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true <;>
    by_cases he : tightExtent before.image.dynamic.rows.length before.image.layout.program.fileSize.val
      before.image.layout.program.memorySize.val = true <;>
    by_cases hf : before.image.layout.program.offset.val +
      (before.image.layout.program.fileSize.val-16) ≤ source.size
  all_goals simp only [leadingPath] at ht
  all_goals simp only [tightExtent] at he
  all_goals simp only [remove, leadingPath, tightExtent, List.length_map, ht, he, hf,
    ↓reduceIte, ↓reduceDIte, require, wireDemand, emit]
  all_goals rfl

end ElfDenotation.FixedRootRemoval
