import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let source :: others := args | throw <| IO.userError "source and targets required"
  let old ← IO.FS.readBinFile source
  let frame ← IO.ofExcept (retainedNotes old)
  for target in others do
    let out ← IO.FS.readBinFile target
    IO.println (repr (target, (NoteFrame.common frame).check out))
