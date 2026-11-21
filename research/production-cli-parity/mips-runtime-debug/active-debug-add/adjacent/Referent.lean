import Joined
namespace Patchelf.Elf.ClassView.DebugCapacityProof
theorem movedReferent (base i old : Nat) :
    (base + 8*(i+1) + ((old + 2^32 - 8) % 2^32)) % 2^32 =
      (base + 8*i + old) % 2^32 := by
  omega
#print axioms movedReferent
end Patchelf.Elf.ClassView.DebugCapacityProof
