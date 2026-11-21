import Publish
open Patchelf Elf ClassView StoredNeeded I386Image CLI
namespace CacheRemoval
set_option linter.unusedSimpArgs false
/-- With no ordinary SET fallback available, the existing publication proof
    gives the actual MIPS role guard used to choose primary compaction. -/
def primaryRoles (src : ByteArray) (ws : Words) (names : List ByteArray) :
 Except String (PLift (retainMipsRoles src (emit src ws) (some (keptDynamicStrings names false))=.ok ())) := do
 let ⟨roles⟩ ← publication src ws names
 return ⟨by
  have h := roles {} {}
  cases check : retainMipsRoles src (emit src ws) (some (keptDynamicStrings names false)) with
  | ok u => cases u; rfl
  | error why =>
   simp only [publishedMipsRoles,check,FlagArgs.ordinaryPathSet,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.value,
    FlagArgs.has,List.lookup] at h
   contradiction⟩
end CacheRemoval
#print axioms CacheRemoval.primaryRoles
