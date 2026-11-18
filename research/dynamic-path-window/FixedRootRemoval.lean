import DirectBoundary
import BufferBoundary

namespace ElfDenotation.FixedRootRemoval
open Growth ScheduleAudit ScheduleMaterialization

/-- Source tag restriction of the bounded leading-path experiment. -/
def leadingPath (tags : List Nat) : Bool :=
  (tags.head? == some 29 || tags.head? == some 15) &&
    (tags.drop 1).all (fun t => t != 29 && t != 15)

def tightExtent (count fileSize memorySize : Nat) : Bool :=
  fileSize == (count+1)*16 && memorySize == fileSize

/-- Shift the source tail, including its residual stop row, at the SAME file root.
The final old row remains unchanged, exactly as in removeFirst false. -/
def emit (source : Buffer) (base size : Nat) (fit : base+(size-16) ≤ source.size) : Buffer :=
  eagerBuffer [(⟨size-16,⟨base,fit⟩,fun i => source.byte (base+16+i.val)⟩ : Assignment source.size)]
    (fun i => source.byte i.val)

def remove (source : Buffer) (before : DirectBoundary.Boundary source) : Except String Buffer :=
  let tags := before.image.dynamic.rows.map fun r => r.1.val
  let dyn := before.image.layout.program
  if leadingPath tags then
    if tightExtent tags.length dyn.fileSize.val dyn.memorySize.val then
      if fit : dyn.offset.val+(dyn.fileSize.val-16) ≤ source.size then
        .ok (emit source dyn.offset.val dyn.fileSize.val fit)
      else .error "allocated row exceeds complete output extent"
    else .error "trial expects a tight dynamic extent"
  else .error "expected one leading path"

theorem emit_size (source : Buffer) (base size : Nat) (fit) :
    (emit source base size fit).size = source.size := by
  simp [emit, eagerBuffer_eq]

theorem success (source : Buffer) (before : DirectBoundary.Boundary source)
    (tags : leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (extent : tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (fit : before.image.layout.program.offset.val +
      (before.image.layout.program.fileSize.val-16) ≤ source.size) :
    ∃ target, remove source before = .ok target ∧ target.size = source.size := by
  refine ⟨emit source before.image.layout.program.offset.val before.image.layout.program.fileSize.val fit, ?_, emit_size ..⟩
  simp [remove, tags, extent, fit]

end ElfDenotation.FixedRootRemoval
