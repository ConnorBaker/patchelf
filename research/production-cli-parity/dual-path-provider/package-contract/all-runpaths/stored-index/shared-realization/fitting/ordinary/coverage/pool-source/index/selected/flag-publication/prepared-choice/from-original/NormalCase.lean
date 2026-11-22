import NormalForce
open Patchelf Elf CLI Moved.Publication PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "SOURCE DEST")
  let path := System.FilePath.mk file
  let raw := "$ORIGIN/../lib".toUTF8
  let src ← IO.FS.readBinFile path
  match normal src raw with
  | .error why => IO.println s!"declined {why}"
  | .ok ⟨r,_⟩ =>
    let a := forceArgs raw dest #[file]
    let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
    let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
    earlierActions a cfg path src pe (do writeOutput ⟨dest⟩ r.move.clean; warnKeptSymbol src r.move.clean)
    let out ← IO.FS.readBinFile dest
    IO.println s!"normal path {out.size} bytes, equals qualified move={out == r.move.clean}"
