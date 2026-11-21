import UsefulAdd
import Patchelf.Main
open AcceptedAdd
#eval show IO Unit from do
  let name := "libfoo.so"
  let raw := name.toUTF8
  for (file,expected) in [("inputs/ordinary",3688),("inputs/large",3688),("watch",5428),("nobits",5428),
      ("boundary-before",3688),("boundary-first",3688),("boundary-changed",5428),("boundary-last",3688),
      ("boundary-end",3688),("below",5428),("equal",3688)] do
    let src ← IO.FS.readBinFile file
    let result ← IO.ofExcept (fromOriginal src raw)
    unless result.val.size==expected do throw <| IO.userError s!"{file}: wrong size {result.val.size}"
    let sets := if file.startsWith "inputs/" then [1,2] else [1]
    for repeats in sets do
      let d := "final.out"
      IO.FS.writeBinFile d "SENTINEL".toUTF8
      let rc ← _root_.main ((List.replicate repeats ["--add-needed",name]).flatten ++ ["--output",d,file])
      let written ← IO.FS.readBinFile d
      unless rc==0 && written==result.val do throw <| IO.userError s!"{file}: mismatch"
      IO.println s!"{file} x{repeats} exact={result.val.size}"
