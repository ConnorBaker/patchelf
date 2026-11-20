import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView MappedPathSet
def main (files : List String) : IO Unit := do
 for file in files do
  let src ← IO.FS.readBinFile file
  let result : Except String (Bool × Bool) := do
    let some s ← pathNameSource src | throw "source"
    let req := "q".toUTF8
    let dst ← shortened src s req false
    let some t ← pathNameSource dst | throw "target"
    let left ← PathVersionNeeds.atSource src s
    let right ← PathVersionNeeds.atSource dst t
    let ok := (Patchelf.CLI.PathOccurrences.check src s req false dst).isOk
    return (left == right,ok)
  IO.println (repr (file,result))
