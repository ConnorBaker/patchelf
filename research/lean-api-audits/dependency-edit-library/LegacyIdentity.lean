import Patchelf.Elf.DependencyEdit
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded OrderedAdd
namespace DirectRemoval
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem absent_action (libs : List ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] libs []).apply xs=xs ↔ ∀ x∈xs, libs.contains x=false := by
  have single : (DependencyEdit.request [] libs []).change = Option.guard (fun x => !(libs.contains x)) := by
    funext x
    cases h : libs.contains x <;> simp [DependencyEdit.request,Option.guard,rename]
  have empty : (DependencyEdit.request [] libs []).added=[] := by
    simp [DependencyEdit.request,nameSet]
  simp [DependencyEdit.apply,single,empty,List.filter_eq_self]

end DirectRemoval
