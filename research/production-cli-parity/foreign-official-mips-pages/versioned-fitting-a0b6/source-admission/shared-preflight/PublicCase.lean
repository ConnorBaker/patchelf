import FittingPublic
open Patchelf.Elf ClassView StoredNeeded MipsStationary
def main (fs : List String) : IO Unit := do
  for file in fs do
    let src ← IO.FS.readBinFile file
    let text := "$ORIGIN/libs".toUTF8
    match qualify src text 4096 with
    | .error e => IO.println s!"{System.FilePath.fileName file} refused {e}"
    | .ok fit =>
      let out := emit src [(fit.slot,fit.patch)]
      let fresh := (view out).bind (·.stringRoles out)
      IO.println s!"{System.FilePath.fileName file} qualified {fresh.toOption == some (requested text fit.old)} slot {((replaceSlot src text true 4096 none true).toOption == some out)} public {((setClassPath src text true none 4096 false).toOption == some out)}"
