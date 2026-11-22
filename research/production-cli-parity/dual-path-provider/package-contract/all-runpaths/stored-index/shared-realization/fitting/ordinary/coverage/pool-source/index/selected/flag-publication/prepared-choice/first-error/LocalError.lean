import Patchelf.CLI.Flags

open Patchelf Patchelf.Elf Patchelf.CLI

namespace PreparedChoice

/-- The local catch at ordinary re-entry keeps the first error and skips every suffix. -/
theorem ordinaryMiss (a : FlagArgs) (input : ByteArray) (prior : Option String)
    (next : ParsedElf → IO α) (h : ordinaryPathInput a input = throw why) :
    ((do try ordinaryPathInput a input
         catch err => throw ((prior.map IO.userError).getD err)) >>= next) =
          throw ((prior.map IO.userError).getD why) := by
  rw [h]
  rfl

/-- Independent original parse and section-name reads are enough to specialize the error. -/
theorem ordinaryNameError (a : FlagArgs) (input : ByteArray) (prior : Option String)
    (next : ParsedElf → IO α) (p : parse input = .ok pe) (n : commandSectionNames pe.elf = .error msg) :
    ((do try ordinaryPathInput a input
         catch why => throw ((prior.map IO.userError).getD why)) >>= next) =
          throw ((prior.map IO.userError).getD (IO.userError msg)) := by
  have bad : ordinaryPathInput a input = throw (IO.userError msg) := by
    unfold ordinaryPathInput
    rw [p]
    change (IO.ofExcept (commandSectionNames pe.elf) >>= _) = _
    rw [n]
    rfl
  exact ordinaryMiss a input prior next bad

theorem ordinaryGood (a : FlagArgs) (input : ByteArray) (prior : Option String)
    (next : ParsedElf → IO α) (p : parse input = .ok pe) (n : commandSectionNames pe.elf = .ok ())
    (kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false) :
    ((do try ordinaryPathInput a input
         catch why => throw ((prior.map IO.userError).getD why)) >>= next) = next pe := by
  have good : ordinaryPathInput a input = pure pe := by
    unfold ordinaryPathInput
    rw [p]
    change (IO.ofExcept (commandSectionNames pe.elf) >>= _) = _
    rw [n]
    change (if (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = true then _ else _) = _
    rw [kind]
    rfl
  rw [good]
  rfl

end PreparedChoice
#print axioms PreparedChoice.ordinaryMiss
#print axioms PreparedChoice.ordinaryNameError
#print axioms PreparedChoice.ordinaryGood
