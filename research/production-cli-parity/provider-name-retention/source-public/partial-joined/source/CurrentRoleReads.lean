import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
theorem stringRoleReads (v : View) (bs : ByteArray) (enrolled : Nat → Bool) :
    v.stringRoles bs enrolled = (do
      let linked ← v.dynamicStrings bs enrolled
      let some layers := v.i386Pages bs | return [linked,← runtimeStrings v bs enrolled]
      let roles ← v.i386ProgramRoles bs layers
      let mapped ← roles.mapM fun o => v.mappedRefs bs layers o enrolled
      return linked :: mapped) := rfl
end Patchelf.Elf.ClassView
