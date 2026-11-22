import FileResult
open Patchelf Elf CLI ClassView RoleAppend
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let a := "x".toUTF8
    let showStage := fun (n : String) (r : Except String Unit) => IO.println s!"{n}={repr r}"
    showStage "original" ((fromOriginal b a).map fun _ => ())
    showStage "fresh" ((fresh b a).map fun _ => ())
    showStage "offer" ((offer b a "out" file).map fun _ => ())
    showStage "publish" ((publication b a "out" file).map fun _ => ())
