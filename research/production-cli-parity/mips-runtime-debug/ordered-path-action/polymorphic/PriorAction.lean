import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
def priorSetPathRefs (tag : Nat) (name : Option ByteArray) (refs : Array (Nat × ByteArray)) :=
  refs.map fun (k,s) => if pathTag k then (tag,name.getD s) else (k,s)
theorem specialized : @setPathRefs ByteArray = @priorSetPathRefs := rfl
#print axioms specialized
end Patchelf.Elf.ClassView
