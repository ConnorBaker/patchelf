import Patchelf.CLI.PathOccurrences
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [input,output,text] := args | throw (IO.userError "INPUT OUTPUT TEXT")
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile output
  let result : Except String String := do
    let some before ← pathNameSource src | throw "source outside profile"
    let some after ← pathNameSource dst | throw "target outside profile"
    let old ← PathVersionNeeds.atSource src before
    let fresh ← PathVersionNeeds.atSource dst after
    let _ ← Patchelf.CLI.PathOccurrences.check src before text.toUTF8 false dst
    return if old == fresh then "same requirements; complete check accepted" else "different requirements"
  IO.println (repr result)
