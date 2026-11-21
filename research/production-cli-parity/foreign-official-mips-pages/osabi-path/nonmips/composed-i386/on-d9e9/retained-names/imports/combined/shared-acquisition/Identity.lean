import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace SharedCommand
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for VersionReference.Request
deriving instance ReflBEq for VersionReference.Binding
deriving instance ReflBEq for PathVersionNeeds.Import
local instance : ReflBEq I386Uses where
  rfl := by intro x; cases x with
    | inl a => exact (show (a == a) = true from BEq.rfl)
    | inr b => exact (show (b == b) = true from BEq.rfl)
theorem oneRead (observe : Except String (List (I386Startup × I386Uses))) :
    (do need ((← observe) == (← observe)) "changed") =
    (do let _ ← observe; pure ()) := by
  cases observe <;> simp [need,bind,Except.bind,pure,Except.pure]
end SharedCommand
#print axioms SharedCommand.oneRead
