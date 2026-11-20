import Reader
import Full
import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf
namespace Patchelf.Elf.ClassView
set_option maxHeartbeats 1500000 in
set_option smartUnfolding false in
theorem sharedPathNameSource_eq : sharedPathNameSource = pathNameSource := by
  funext src
  unfold sharedPathNameSource pathNameSource
  simp only [symbolReader_eq,bind_assoc]
  rfl
theorem sharedImports_eq (src : ByteArray) :
    (do let some s ← sharedPathNameSource src | return none
        return some (← PathVersionNeeds.importsAt src s (← PathVersionNeeds.atSource src s))) =
    (do let some s ← pathNameSource src | return none
        return some (← PathVersionNeeds.importsAt src s (← PathVersionNeeds.atSource src s))) := by
  rw [sharedPathNameSource_eq]
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.sharedPathNameSource_eq
#print axioms Patchelf.Elf.ClassView.sharedImports_eq
