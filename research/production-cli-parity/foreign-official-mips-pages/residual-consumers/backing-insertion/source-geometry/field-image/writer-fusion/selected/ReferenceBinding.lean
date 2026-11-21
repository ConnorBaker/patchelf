import SelectedReference
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion
example : SelectedReference.originalRoom = makeRoom := rfl
example : SelectedReference.originalTransport = transportOwners := rfl
theorem selected_reference_binding (input text : ByteArray) (tag : Nat) (prepend : Bool)
    (interpreter : Option ByteArray) (pageSize : Nat) (keepOld replacePath : Bool)
    (fitted : Option Nat) (extendPool replaceSoname mipsPath : Bool) :
    SelectedReference.insertDynamicString input text tag prepend interpreter pageSize keepOld replacePath fitted extendPool replaceSoname mipsPath =
    insertDynamicString input text tag prepend interpreter pageSize keepOld replacePath fitted extendPool replaceSoname mipsPath := by
  rfl
end Patchelf.Research.FieldFusion
#print axioms Patchelf.Research.FieldFusion.selected_reference_binding
