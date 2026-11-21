import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
private def read (b : ByteArray) (q : Span) : Except String (Array String) := do
  let v ← view b
  let some ls := v.i386Pages b | throw "pages"
  return (← fixedRefs v b ls q (·==1)).map fun (r : Nat × ByteArray) => (String.fromUTF8? r.2).getD "?"
#eval show IO Unit from do
  for n in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
    let a := "data/"++n
    let fs := [a,a++".first",a++".first.libbar.so"]
    let anchors ← fs.mapM fun (f : String) => do
      let b ← IO.FS.readBinFile f
      return ((sourceAnchor b).getD ⟨⟨0,0⟩,#[]⟩).table
    let src := fs.getLast!
    let dst := src++".third"
    IO.FS.writeBinFile dst "SENTINEL".toUTF8
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dst,src]
    let b ← IO.FS.readBinFile dst
    IO.println s!"{n} third={rc} bytes={b.size} roots={(anchors.map fun a => repr (read b a))}"
