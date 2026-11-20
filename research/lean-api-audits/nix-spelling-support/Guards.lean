import Projection
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [file, req] := args | throw (IO.userError "source request")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile req
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let (vs,_) ← IO.ofExcept (versionResources src s)
  IO.println s!"ordinary-supported={supported s} versions-supported={supported s true} bounded={bounded s} versionNames={vs.length} width={text.size}"
