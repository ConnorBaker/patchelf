import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  let root := (← IO.getEnv "CASES").getD "data"
  let source ← IO.FS.readBinFile (root++"/add-needed-anchor-stripped")
  let some fixed := sourceAnchor source | throw (IO.userError "original declaration missing")
  for n in ["add-needed-anchor-stripped.first","foreign-tag","relro-less","relro-more"] do
    let file := root++"/"++n
    let src ← IO.FS.readBinFile file
    let observe : ByteArray → Except String (Array String) := fun (b : ByteArray) => do
      let v ← view b
      let some ls := v.i386Pages b | throw "missing pages"
      let rs ← fixedRefs v b ls fixed.table (· == 1)
      return rs.map fun r => (String.fromUTF8? r.2).getD "?"
    let dest := n++".out"
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let rc ← _root_.main ["--add-needed","libbar.so","--output",dest,file]
    let out ← IO.FS.readBinFile dest
    IO.println (n,rc,observe src,if out=="sentinel".toUTF8 then "sentinel" else reprStr (observe out))
