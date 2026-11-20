import Patchelf.Elf.ClassSoname
open Patchelf.Elf ClassView
namespace Patchelf.Research.StoredSoname

/-- The unchanged-value command needs no write license. Absent and present-empty are distinct. -/
theorem identity {v src text refs} (page : Nat) (keep : Bool)
    (source : view src = .ok v) (dso : v.objType = 3)
    (visible : (StringTable.mk (text.push 0)).lookup 0 = some text)
    (read : v.stringRoles src = .ok refs)
    (same : refs.all (fun row => sonameMeaning row == some text) = true) :
    setClassSoname src text page keep = .ok src := by
  simp [setClassSoname,source,dso,visible,read,same,show ByteArray.empty.isEmpty = true from rfl,
    bind,Except.bind,pure,Except.pure]

#print axioms identity
end Patchelf.Research.StoredSoname
