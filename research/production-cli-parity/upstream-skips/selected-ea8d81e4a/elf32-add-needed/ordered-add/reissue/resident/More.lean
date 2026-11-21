import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
 let output := (← IO.getEnv "REISSUE_OUT").getD "series"
 IO.FS.createDirAll output
 for n in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
  let original := "data/"++n
  let base ← IO.FS.readBinFile original
  let some a := sourceAnchor base | throw (IO.userError "source")
  let mut previous := original
  for j in [:8] do
   let name := if j%2==0 then "libfoo.so" else "libbar.so"
   let dest := output++"/"++n++"."++toString (j+1)
   IO.FS.writeBinFile dest "SENTINEL".toUTF8
   let rc ← _root_.main ["--add-needed",name,"--output",dest,previous]
   let b ← IO.FS.readBinFile dest
   let ns := do let v ← view b
                let some ls := v.i386Pages b | throw "pages"
                let xs ← fixedRefs v b ls a.table (·==1)
                return xs.map (fun (r : Nat × ByteArray) => (String.fromUTF8? r.2).getD "?")
   let dyn := (sourceAnchor b).map (fun z => z.names.map (fun (r : Nat × ByteArray) => (String.fromUTF8? r.2).getD "?"))
   IO.println s!"{n} {j+1} rc={rc} size={b.size} fixed={repr ns} selected={dyn}"
   if rc != 0 then break
   previous := dest
