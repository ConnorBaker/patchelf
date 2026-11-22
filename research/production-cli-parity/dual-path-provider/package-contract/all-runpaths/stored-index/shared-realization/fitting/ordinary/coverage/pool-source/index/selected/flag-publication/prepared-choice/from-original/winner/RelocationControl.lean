import DataRoles
open Patchelf Elf ClassView CLI PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,candidate] := args | throw (IO.userError "SOURCE CANDIDATE")
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile candidate
  let a := forceArgs "$ORIGIN/../lib".toUTF8 "DEST" #[file]
  let o : Options := {forceRpath:=true}
  let result := fun (x : Except String (ByteArray × Option ByteArray)) => x.map (fun y => y.1 == out && y.2 == some out)
  IO.println s!"path {repr (result (pathBytes a o src out))}"
  IO.println s!"path/needed {repr (result (pathOrNeededBytes a o src out))}"
  IO.println s!"relocations {repr (retainRuntimeRelocations src out)}"
