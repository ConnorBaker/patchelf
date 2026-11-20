import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [source,path,destination] := args | throw (IO.userError "source request destination")
  let src ← IO.FS.readBinFile source
  let text := path.toUTF8
  let res ← IO.ofExcept (PathOccurrences.evidence src text false)
  let out ← IO.ofExcept (res.place src text false none (fun _ => .error "preferred writer unavailable"))
  IO.FS.writeBinFile destination out
