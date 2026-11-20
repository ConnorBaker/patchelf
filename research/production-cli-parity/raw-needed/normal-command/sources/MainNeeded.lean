import PublicNeeded
import NeededDispatch
import Patchelf.Main
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

theorem main_flags (adding : Bool) (spelling dest : String) :
    _root_.main (arguments adding spelling dest) = runFlags (arguments adding spelling dest) true := by
  cases adding <;> simp [main,arguments,operation,add_dash,remove_dash] <;> rfl

theorem add_main (s : AddSource src text) (spelling dest : String)
    (initial afterOperand : Void IO.RealWorld) (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 true initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand) :
    _root_.main (arguments true spelling dest) initial =
      publicationCommand true spelling dest true src (emit src s.core.words) initial := by
  rw [main_flags]
  exact add_command s spelling dest true initial afterOperand literalDest operand reached

theorem remove_main (s : RemoveSource src text) (spelling dest : String)
    (initial afterOperand : Void IO.RealWorld) (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 true initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand) :
    _root_.main (arguments false spelling dest) initial =
      publicationCommand false spelling dest true src (emit src s.core.plan.words) initial := by
  rw [main_flags]
  exact remove_command s spelling dest true initial afterOperand literalDest operand reached

#print axioms add_main
#print axioms remove_main
end Patchelf.Research.RawNeededCommand
