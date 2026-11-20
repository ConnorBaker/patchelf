import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView

def main (args : List String) : IO Unit := do
  let original :: candidates := args | throw (IO.userError "original ELF and candidates required")
  let src ← IO.FS.readBinFile original
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  for f in candidates do
    let bytes ← IO.FS.readBinFile f
    let checked := (MappedPathSet.check src s "$ORIGIN/alternate".toUTF8 true bytes).map (fun _ => ())
    IO.println (repr (f,checked))
