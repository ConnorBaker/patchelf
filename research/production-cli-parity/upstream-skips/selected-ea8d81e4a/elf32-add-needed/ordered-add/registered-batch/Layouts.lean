import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [inputs,outputs] := args | throw (IO.userError "input and output directories")
  for stem in ["ordinary","large","client","stripped"] do
    let src ← IO.FS.readBinFile (inputs++"/"++stem)
    let n := "libbar.so".toUTF8
    let more := ["libfoo.so".toUTF8]
    for (label,compact,choice) in [("compact",true,Prefix.first),("sparse",false,.first),("single-rel",false,.tag 17)] do
      match prepareLayout src n 4096 compact (some choice) more with
      | .error why =>
        IO.println s!"{stem} {label} refuses {why}"
        if label != "single-rel" && !(label=="compact" && (stem=="client" || stem=="stripped")) then throw (IO.userError why)
      | .ok p =>
        if label=="single-rel" then throw (IO.userError "one REL tag recruited twice")
        IO.FS.writeBinFile (outputs++"/"++stem++"-"++label) p.image.out
        IO.println s!"{stem} {label} {p.rows.size} rows, {p.image.out.size} bytes"
