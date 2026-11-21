import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
    let f := "data/"++n
    let b ← IO.FS.readBinFile f
    let f1 := f++".unregistered"
    let a ← IO.ofExcept (checkedAddLayout b "libfoo.so".toUTF8 4096 true none)
    IO.FS.writeBinFile f1 a
    let f2 := f1++".second"
    IO.FS.writeBinFile f2 "SENTINEL".toUTF8
    let rc ← _root_.main ["--add-needed","libbar.so","--output",f2,f1]
    let init := ((sourceAnchor b).getD ⟨⟨0,0⟩,#[]⟩).table
    let obs := fun (x : ByteArray) => do
      let v ← view x
      let some ls := v.i386Pages x | throw "pages"
      return (← fixedRefs v x ls init (·==1)).map fun (r : Nat × ByteArray) => (String.fromUTF8? r.2).getD "?"
    let out ← IO.FS.readBinFile f2
    IO.println s!"{n} first={repr (obs a)} permit={rc} then={repr (obs out)}"
