import ActualCaller
import FileResult
open Patchelf Elf CLI ClassView RoleAppend
namespace FieldAssignments

theorem fileAction {src arg out dest file} (q : Publication src arg out dest file)
    {w w'} (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    withProducer ordinary (args arg dest file) (options dest) ⟨file⟩ w =
      commitPrepared (args arg dest file) (options dest) ⟨file⟩ src (out,none) w' := by
  rw [sparseCaller]
  exact q.action _ _ read

end FieldAssignments
