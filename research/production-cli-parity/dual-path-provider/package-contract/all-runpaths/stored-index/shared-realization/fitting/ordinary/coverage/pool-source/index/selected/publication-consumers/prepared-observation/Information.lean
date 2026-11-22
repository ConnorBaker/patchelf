import Values
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview
local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq

theorem noDestination (a : FlagArgs) (opts : Options) (path : System.FilePath) (src : ByteArray)
    (absent : a.value "--output" = none) :
    writeBytes a opts path src src = pure () := by
  simp [writeBytes,absent]

theorem unchangedEmpty (src : ByteArray) :
    prepareFlagFile {} {} "unused" src src = .ok (pure ()) := by
  change Except.ok (writeBytes {} {} "unused" src src) = _
  rw [noDestination _ _ _ _ rfl]


theorem noBytesFromAction (read : Except String (IO Unit) → ByteArray) :
    ¬ ∀ src, read (prepareFlagFile {} {} "unused" src src) = src := by
  intro all
  have one := all ByteArray.empty
  have two := all (ByteArray.empty.push 7)
  rw [unchangedEmpty] at one two
  have incompatible := congrArg ByteArray.size (one.symm.trans two)
  exact Nat.noConfusion incompatible

#print axioms noBytesFromAction
end PreparedReview
