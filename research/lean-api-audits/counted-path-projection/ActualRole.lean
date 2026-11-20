import CountedPath
import Patchelf.CLI.PathOccurrences

namespace Patchelf.Elf.CountedPath
open ClassView
theorem actual_row (pool raw : ByteArray) (off : Nat) (force : Bool)
    (stored : pool.extract off (off + raw.size + 1) = raw.push 0) :
    pathRoleStrings pool #[(if force then 15 else 29, off)] =
      .ok #[(if force then 15 else 29, some (InterpSection.visible raw))] := by
  have h := lookup_stored _ _ _ stored
  cases force <;>
    simp [pathRoleStrings,pathStringTag,h,need,
      bind,Except.bind,pure,Except.pure]

theorem single_goal (src pool raw : ByteArray) (off : Nat) (s : PathNameSource) (force : Bool)
    (one : Patchelf.CLI.PathOccurrences.multiple s = false)
    (stored : pool.extract off (off + raw.size + 1) = raw.push 0) :
    Patchelf.CLI.PathOccurrences.goal src s raw force = .ok
      ((if raw.data.contains 0 then MappedPathSet.someMeaning else MappedPathSet.setMeaning)
        s.meaning (((StringTable.mk pool).lookup off).getD ByteArray.empty) force) := by
  simp [Patchelf.CLI.PathOccurrences.goal,one,lookup_stored _ _ _ stored,pure,Except.pure]

end Patchelf.Elf.CountedPath
