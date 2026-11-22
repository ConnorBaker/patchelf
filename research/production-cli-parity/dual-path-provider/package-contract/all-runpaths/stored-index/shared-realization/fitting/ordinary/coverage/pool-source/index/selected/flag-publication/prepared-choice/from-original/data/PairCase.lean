import DataMove
open Patchelf Elf CLI Moved.Publication PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "SOURCE DEST")
  let raw := "$ORIGIN/../lib".toUTF8
  let src ← IO.FS.readBinFile file
  match plannedData src raw with
  | .error why => IO.println s!"declined {why}"
  | .ok ⟨r,_⟩ =>
    let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
    let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
    let some (.ok (out,some subject)) := movedPublication? (forceArgs raw dest #[file]) cfg src pe.elf raw
      | throw (IO.userError "prepared move missing")
    unless out == r.move.clean && subject == r.move.clean do throw (IO.userError "data differs")
    commitPrepared (forceArgs raw dest #[file]) cfg ⟨file⟩ src (out,some subject)
    IO.println s!"committed {out.size} bytes, warning subject matches, adaptive={r.move.policy}"
