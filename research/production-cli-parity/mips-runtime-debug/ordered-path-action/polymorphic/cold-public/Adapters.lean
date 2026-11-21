import OriginalReducer
namespace Patchelf.Elf.ClassView
def oldPathAction (tag : Nat) (name : Option ByteArray) (refs : Array (Nat × ByteArray)) :=
  refs.map fun (k,s) => if pathTag k then (tag,name.getD s) else (k,s)
theorem action_exact : @setPathRefs ByteArray = @oldPathAction := rfl
end Patchelf.Elf.ClassView
