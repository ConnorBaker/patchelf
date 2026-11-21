import Patchelf.Main
import LiteralDashMode
open Patchelf.CLI
namespace ModeIngress
theorem head (text dest file : String) (force : Bool) :
    let argv := (if force then ["--force-rpath"] else []) ++ ["--output",dest,"--set-rpath",text,file]
    _root_.main argv = runFlags argv true := by
  cases force <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, main, force_dash, output_dash, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> rfl


end ModeIngress
#print axioms ModeIngress.head
