import CheckedGapInsertion
namespace ElfDenotation.SameRootShrink
open Growth LocalRoles RoleCore SharedDocument ScheduleAudit ScheduleMaterialization
/-- Remove the leading path and reclaim its row without changing any root address. -/
def construct (source : Buffer) (before : DirectBoundary.Boundary source) : Except String Buffer := do
  let shifted ← FixedRootRemoval.remove source before
  let image := before.image
  let [(dyn,index)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "unique PT_DYNAMIC"
  let size := dyn.fileSize.val-16
  let p := image.header.phoff.val+index*56
  let h := image.header.shoff.val+image.layout.binding.index*64
  let writes ← [(p+32,size),(p+40,size),(h+32,size)].mapM fun (off,value) =>
    wireDemand source.size off 8 ((scalar64 image.order).symm (UInt64.ofNat value))
  return eagerBuffer writes (fun i => shifted.byte i.val)

/-- The shortened file and memory intervals consume a subset of the old root extent. -/
theorem extent_subset (base size point width : Nat)
    (inside : base ≤ point ∧ point+width ≤ base+(size-16)) :
    base ≤ point ∧ point+width ≤ base+size := by omega
/-- Independently useful source shape and physical field resources make the actual writer succeed. -/
theorem success (source : Buffer) (before : DirectBoundary.Boundary source) (dyn : NameOnly.RuntimeCore.Program) (index : Nat)
    (selected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) = [(dyn,index)])
    (tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (extent : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true)
    (fit : before.image.layout.program.offset.val + (before.image.layout.program.fileSize.val-16) ≤ source.size)
    (pht : before.image.header.phoff.val+index*56+48 ≤ source.size)
    (sht : before.image.header.shoff.val+before.image.layout.binding.index*64+40 ≤ source.size) :
    ∃ target, construct source before = .ok target ∧ target.size = source.size := by
  obtain ⟨shifted,removed,_⟩ := FixedRootRemoval.success source before tags extent fit
  have p32 : before.image.header.phoff.val+index*56+32+8 ≤ source.size := by omega
  have p40 : before.image.header.phoff.val+index*56+40+8 ≤ source.size := by omega
  have h32 : before.image.header.shoff.val+before.image.layout.binding.index*64+32+8 ≤ source.size := by omega
  simp only [construct,removed,selected,Bind.bind,Except.bind]
  simp [wireDemand,p32,p40,h32,List.mapM_cons,List.mapM_nil,eagerBuffer_eq,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.SameRootShrink
