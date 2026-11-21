import MainHead
import LiteralResult
open Patchelf Elf CLI
namespace ModeCommand.Literal

/-- The historical source qualifier supplies the ELF class. The literal command
needs no extra run of the qualifier or new class check. -/
theorem sourceMain (n : Names text dest file)
    (accepted : verifiedFile src text.toUTF8 force = .ok result) :
    Reached (_root_.main (argv text dest file force)) text dest file force src result.val := by
 have foreign : src[4]? = some 1 := by
   cases h : publicSource src text.toUTF8 force with
   | ok c => exact c.pure.class_
   | error err => simp [verifiedFile,h,Bind.bind,Except.bind] at accepted
 rw [show _root_.main (argv text dest file force) = runFlags (argv text dest file force) true from ModeIngress.head text dest file force]
 exact fromFile n foreign result.property

theorem sourceUseful (n : Names text dest file)
    (original : (publicSource src text.toUTF8 force).isOk = true) :
    ∃ r, verifiedFile src text.toUTF8 force = .ok r ∧ FileSpec src text.toUTF8 force r.val ∧
      Reached (_root_.main (argv text dest file force)) text dest file force src r.val := by
 have available : (verifiedFile src text.toUTF8 force).isOk = true := by
   cases h : publicSource src text.toUTF8 force with
   | error err => rw [h] at original; contradiction
   | ok c => simp [verifiedFile,h,Bind.bind,Except.bind,Except.isOk,Except.toBool,pure,Except.pure]
 cases q : verifiedFile src text.toUTF8 force with
 | error err => rw [q] at available; contradiction
 | ok r => exact ⟨r,rfl,r.property,sourceMain n q⟩

end ModeCommand.Literal
#print axioms ModeCommand.Literal.sourceMain
#print axioms ModeCommand.Literal.sourceUseful
