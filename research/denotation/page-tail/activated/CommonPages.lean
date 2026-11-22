import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "FILE")
  let b ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view b)
  let ph := fun i => v.format.field b v.format.program (v.phBase i)
  for (role,mode) in [("main",ProgramTableUse.linuxMain),("opened",.glibcOpened),("both",.both)] do
    match activeWorlds v ph mode with
    | .ok worlds => IO.println s!"{role}: {worlds.map (fun (page,roles) => (page,roles.length))}"
    | .error e => IO.println s!"{role}: {e}"
