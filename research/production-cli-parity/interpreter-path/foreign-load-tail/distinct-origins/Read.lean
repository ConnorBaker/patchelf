import Names
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for arg in args do
    let bs ← IO.FS.readBinFile arg
    let v ← IO.ofExcept (view bs)
    let names ← IO.ofExcept (interpreterWorldValues v bs (mappedName v bs))
    let kernel := (v.kernelInterpreter bs).map String.fromUTF8!
    let named := (v.interpreter bs).map String.fromUTF8!
    IO.println s!"{System.FilePath.fileName arg} section={repr named} kernel={repr kernel} mapped={repr (names.map (fun (p,b) => (p,String.fromUTF8! b)))}"
