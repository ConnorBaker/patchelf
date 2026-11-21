import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["ordinary","large","add-needed-anchor","add-needed-anchor-stripped"] do
    let orig ← IO.FS.readBinFile ("data/"++n)
    let initial := (sourceAnchor orig).getD ⟨⟨0,0⟩,#[]⟩
    let file := "data/"++n++".first"
    let src ← IO.FS.readBinFile file
    let current := (sourceAnchor src).getD ⟨⟨0,0⟩,#[]⟩
    for name in ["libbar.so","libfoo.so"] do
      let dst := file++"."++name
      IO.FS.writeBinFile dst "SENTINEL".toUTF8
      let rc ← _root_.main ["--add-needed",name,"--output",dst,file]
      let b ← IO.FS.readBinFile dst
      let direct := checkedAddLayout src name.toUTF8 4096 true (some .first)
      let atVA := fun (q : Span) => do
        let v ← view b
        let some ls := v.i386Pages b | throw "pages"
        return (← fixedRefs v b ls q (·==1)).map fun (r : Nat × ByteArray) => (String.fromUTF8? r.2).getD "?"
      IO.println s!"{n} {name} {rc} {b.size} compact={repr (direct.map ByteArray.size)} initial={repr (atVA initial.table)} current={repr (atVA current.table)}"
