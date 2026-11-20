import Patchelf.Elf.Basic
namespace Patchelf.Research.FittingSlot
open Patchelf.Elf
deriving instance DecidableEq for StringTable
def fact (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

def pick (o : Option α) : Option { a // o = some a } :=
  match o with | some a => some ⟨a,rfl⟩ | none => none
end Patchelf.Research.FittingSlot
