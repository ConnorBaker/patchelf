module
import all Patchelf.Elf.ProgramReadRole
public import Patchelf.Elf.ProgramReadRole
@[expose] public section
open Patchelf Elf
namespace DynamicExtent
theorem role_extent {bs : ByteArray} {e : ElfFile} {p : ProgramHeader} {rows : Array DynEntry}
    (kind : p.type=Layout.PhType.PT_DYNAMIC) (found : e.dynamic=some rows)
    (role : programReadRole bs e p=.dynamic) :
    p.offset.val+p.filesz.val ≤ bs.size ∧ rows.size*Layout.dynEntrySize ≤ p.filesz.val ∧
      rows.size*Layout.dynEntrySize ≤ p.memsz.val ∧ rows.back?.any (·.tag == .null) = true := by
  have diff : (Layout.PhType.PT_DYNAMIC == Layout.PhType.PT_INTERP) = false := by decide
  simp only [programReadRole,kind,BEq.rfl,Bool.true_and,diff,Bool.false_eq_true,if_false] at role
  split at role <;> simp_all only [reduceCtorEq]
  rename_i ok
  unfold Patchelf.Elf.boundDynamic at ok
  rw [found] at ok
  repeat' split at ok
  all_goals simp_all [Id.run, pure, Pure.pure] <;> grind

end DynamicExtent
