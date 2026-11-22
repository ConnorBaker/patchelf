import Patchelf.Main
open Patchelf Elf CLI

namespace PreparedPublication

def expected (first later : Option (Except String α)) : Option (Except String α) :=
  match first, later with
  | some (.ok out), _ | _, some (.ok out) => some (.ok out)
  | some (.error err), _ | _, some (.error err) => some (.error err)
  | none, none => none

private theorem firstResult (x y : Option (Except String α)) :
    (if x.any Except.isOk then x else Option.merge (fun p q => MonadExcept.orelse' p q) x y) =
      expected x y := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

/-- The selected result carries the final bytes and the optional warning subject. -/
theorem selected (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile) (text : ByteArray) :
    let attempt := fun adaptive => (moveOrdinaryPool src e text adaptive).toOption.map
      (fun out => pathOrNeededBytes a opts src out)
    movedPublication? a opts src e text = expected (attempt false) (attempt true) := by
  exact firstResult _ _

theorem published (a : FlagArgs) (opts : Options) (path : System.FilePath) (src candidate : ByteArray)
    (goal : Option (List (Array (Nat × ByteArray)))) (alternative : Unit → Except String ByteArray)
    (invalidate : Bool) (h : pathOrNeededBytes a opts src candidate goal alternative invalidate = .ok value) :
    publishPathOrNeeded a opts path src candidate goal alternative invalidate =
      commitPrepared a opts path src value := by rw [publishPathOrNeeded, h]; rfl

end PreparedPublication
#print axioms PreparedPublication.selected
#print axioms PreparedPublication.published
