import IsolatedLoad
import SharedLoadGeometry

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedFormat SharedDocument

/-- Physical and virtual views of this program extent move together in the LOAD. -/
def movedProgramOffset (w r : Program) (sink : Nat) : Option Nat :=
  if w.offset.val ≤ r.offset.val && r.offset.val+r.fileSize.val ≤ w.offset.val+w.fileSize.val &&
      w.address.val ≤ r.address.val && r.offset.val-w.offset.val == r.address.val-w.address.val then
    some (sink+(r.offset.val-w.offset.val))
  else none

/-- The selected section shares its physical start with PT_DYNAMIC. Keep spare section
capacity when backed. Otherwise the complete program extent provides a bounded window. -/
def dynamicSectionFields (fieldAt dest remaining programSize sectionSize : Nat) : List (Nat × Nat) :=
  (fieldAt,dest) :: (if sectionSize ≤ remaining then [] else [(fieldAt+8,programSize)])

/-- Header writes derived from decoded ownership and from LOAD references. -/
def offsetFields (image : Image) (w : Program) (sink : Nat) : List (Nat × Nat) :=
  let programs := image.programs.zipIdx.filterMap fun (r,i) =>
    (movedProgramOffset w r sink).map fun dest => (image.header.phoff.val+56*i+8,dest)
  let dyn := image.layout.program
  let sections := image.sections.rows.zipIdx.flatMap fun (r,i) =>
    let fieldAt := image.header.shoff.val+64*i+24
    let n := SectionVersions.field r .fileSize
    if i == image.layout.binding.index then
      match movedProgramOffset w dyn sink with
      | none => []
      | some dest => dynamicSectionFields fieldAt dest (w.offset.val+w.fileSize.val-dyn.offset.val)
          dyn.fileSize.val n
    else
      let a := SectionVersions.field r .address
      let off := SectionVersions.field r .offset
      if (SectionVersions.field r .flags).testBit 1 && SectionVersions.field r .kind != 8 &&
          w.address.val ≤ a && a < w.address.val+w.memorySize.val &&
          w.offset.val ≤ off && off+n ≤ w.offset.val+w.fileSize.val &&
          off-w.offset.val == a-w.address.val then
        [(fieldAt,sink+(a-w.address.val))]
      else []
  programs ++ sections

def GoodOffsets (length : Nat) (fields : List (Nat × Nat)) : Prop :=
  ∀ x ∈ fields, x.1+8 ≤ length ∧ x.2 < 2^64
instance : Decidable (GoodOffsets n fields) := by unfold GoodOffsets; infer_instance

/-- The checked header words used by placement and by source-side observations. -/
abbrev offsetUpdates (fields : List (Nat × Nat)) (good : GoodOffsets length fields) :
    List (OffsetUpdate length) :=
  fields.attach.map fun x => ⟨x.val.1,(good x.val x.property).1,UInt64.ofNat x.val.2⟩

def makePlacement (original edited : Buffer) (old width sink budget : Nat)
    (fields : List (Nat × Nat)) : Except String (Placement original edited budget) := do
  if hs : old+width ≤ edited.size then
    if hp : original.size ≤ sink then
      if hb : sink+width ≤ budget then
        if hu : GoodOffsets original.size fields then
          return ⟨old,width,sink,hs,hp,hb,offsetUpdates fields hu⟩
        else throw "ELF64 header offset out of bounds"
      else throw "insufficient output budget"
    else throw "append placement overlaps source"
  else throw "source writable extent out of bounds"

/-- Existence of actual placement and hence emitted bytes follows from input
lengths, the external budget and representability of the source-derived fields. -/
theorem makePlacement_succeeds (hs : old+width ≤ edited.size) (hp : original.size ≤ sink)
    (hb : sink+width ≤ budget) (hu : GoodOffsets original.size fields) :
    ∃ p, makePlacement original edited old width sink budget fields = .ok p := by
  simp [makePlacement,hs,hp,hb,hu]
  exact ⟨_, rfl⟩
end ElfDenotation.IsolatedLoad
