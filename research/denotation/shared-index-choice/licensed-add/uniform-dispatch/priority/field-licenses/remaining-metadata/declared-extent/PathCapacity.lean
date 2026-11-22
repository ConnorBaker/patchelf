import Extent
import PathPoolAdmission
open Patchelf Elf CLI
namespace DynamicExtent
/-- The existing path-pool admission actually acquires this stronger declared resource. -/
theorem pathPool_extent {bs : ByteArray} {e : ElfFile} {p : ProgramHeader} {rows : Array DynEntry}
    (accepted : requirePathPool bs e=.ok ()) (member : p∈e.phdrs)
    (kind : p.type=Layout.PhType.PT_DYNAMIC) (found : e.dynamic=some rows) :
    p.offset.val+p.filesz.val ≤ bs.size ∧ rows.size*Layout.dynEntrySize ≤ p.filesz.val ∧
      rows.size*Layout.dynEntrySize ≤ p.memsz.val ∧ rows.back?.any (·.tag == .null) = true := by
  apply role_extent kind found
  have ok := pathPool_admission bs e
  rw [accepted] at ok
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp ok.symm
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp member
  have eq : (programReadRole bs e e.phdrs[i] == .dynamic) = true := by
    simpa [kind] using Array.all_eq_true.mp h i hi
  cases z : programReadRole bs e e.phdrs[i] <;> rw [z] at eq <;> first | rfl | contradiction
end DynamicExtent
