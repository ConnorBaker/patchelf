import PublicPlace
open Patchelf.Elf ClassView VersionSupport Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [file,destination] := args | throw (IO.userError "source destination")
  let src ← IO.FS.readBinFile file
  let request := "$ORIGIN/lib".toUTF8
  let s := (← IO.ofExcept (publicPlace src request false)).val
  let basis ← IO.ofExcept (PathOccurrences.evidence src request false)
  let out ← IO.ofExcept (basis.place src request false none (fun _ => .error "unavailable ordinary candidate"))
  IO.FS.writeBinFile destination (← IO.ofExcept (PathOccurrences.check src s request false out))
