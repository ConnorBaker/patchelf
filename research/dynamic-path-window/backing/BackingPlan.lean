import IsolatedLoad
import SharedLoadGeometry

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedFormat SharedDocument

/-- Rebase file-backed views of the selected writable LOAD by the same displacement.
NOBITS has no file initializer. Its source file offset can be retained. -/
def offsetFields (image : Image) (w : Program) (sink : Nat) : List (Nat × Nat) :=
  let old := w.offset.val
  let va := w.address.val
  let size := w.fileSize.val
  let programs := image.programs.zipIdx.filterMap fun (r,i) =>
    if old ≤ r.offset.val && r.offset.val+r.fileSize.val ≤ old+size &&
        va ≤ r.address.val && r.offset.val-old == r.address.val-va then
      some (image.header.phoff.val+56*i+8,sink+(r.offset.val-old))
    else none
  let sections := image.sections.rows.zipIdx.filterMap fun (r,i) =>
    let a := SectionVersions.field r .address
    let off := SectionVersions.field r .offset
    let n := SectionVersions.field r .fileSize
    if (SectionVersions.field r .flags).testBit 1 && SectionVersions.field r .kind != 8 &&
        va ≤ a && a < va+w.memorySize.val && old ≤ off && off+n ≤ old+size && off-old == a-va then
      some (image.header.shoff.val+64*i+24,sink+(a-va))
    else none
  programs ++ sections

def GoodOffsets (length : Nat) (fields : List (Nat × Nat)) : Prop :=
  ∀ x ∈ fields, x.1+8 ≤ length ∧ x.2 < 2^64
instance : Decidable (GoodOffsets n fields) := by unfold GoodOffsets; infer_instance

def makePlacement (original edited : Buffer) (old width sink budget : Nat)
    (fields : List (Nat × Nat)) : Except String (Placement original edited budget) := do
  if hs : old+width ≤ edited.size then
    if hp : original.size ≤ sink then
      if hb : sink+width ≤ budget then
        if hu : GoodOffsets original.size fields then
          let updates := fields.attach.map fun x =>
            (⟨x.val.1,(hu x.val x.property).1,UInt64.ofNat x.val.2⟩ : OffsetUpdate original.size)
          return ⟨old,width,sink,hs,hp,hb,updates⟩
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
