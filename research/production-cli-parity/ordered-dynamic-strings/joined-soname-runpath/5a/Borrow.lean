import Patchelf.CLI
open Patchelf.Elf Patchelf.CLI

namespace ExtentReads

/-- A source-only resource for in-place growth: no enrolled consumer selects
    any of the edited declarations. For this source no final parse is needed. -/
theorem unborrowed (before edited : ElfFile) (src out : ByteArray) {i old new}
    (selected : before.dynamicIdx = some i)
    (source : before.sections[i]? = some old)
    (changed : edited.sections[i]? = some new)
    (unread : (before.phdrs.zipIdx.toList.flatMap fun x =>
      if x.1.type == Layout.PhType.PT_DYNAMIC && x.1.offset == old.offset && x.1.vaddr == old.addr then
        dynamicSizeReaders src before i x.2 else []) = []) :
    retainsDynamicSizeBytes src out before edited = true := by
  unfold retainsDynamicSizeBytes
  simp only [selected, source, changed]
  split
  · rfl
  · rw [unread]
    rfl

/-- This is the branch used for an observed field. A successful comparison
    means each original selector was defined and reopens the same octet. -/
theorem sameRead (reads : List SizeReader) (src out : ByteArray) (before after : ElfFile) :
    (reads.all fun r => (r.read before src).any fun byte => r.read after out == some byte) = true ↔
      ∀ r ∈ reads, ∃ b, r.read before src = some b ∧ r.read after out = some b := by
  simp only [List.all_eq_true]
  constructor
  · intro h r mem
    specialize h r mem
    cases e : r.read before src with
    | none => simp [e] at h
    | some b => exact ⟨b,rfl,by simpa [e] using h⟩
  · intro h r mem
    obtain ⟨b,old,new⟩ := h r mem
    simp [old,new]

#print axioms unborrowed
#print axioms sameRead
end ExtentReads
