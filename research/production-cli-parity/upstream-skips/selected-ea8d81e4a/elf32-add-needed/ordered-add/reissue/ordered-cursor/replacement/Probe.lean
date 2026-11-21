import Patchelf.Main
open Patchelf Elf CLI StoredNeeded ClassView MappedRequirements NeededReplacement
#eval show IO Unit from do
 for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
  let src ← IO.FS.readBinFile n
  for newName in ["libbar.so","libfoo.so"] do
   let ps := [("libfoo.so".toUTF8,newName.toUTF8)]
   let a := foreignStored src ps
   let b := checkedProvider src ps 4096
   let s := elect src
   let l := (a >>= fun out => s >>= fun o => checkElected o out ps)
   let pre := (a >>= fun out => retainForeignOperands src out)
   IO.println s!"{n} {newName} stored {repr (a.map (·.size))}, checked {repr (b.map (·.size))}, same {a.toOption == b.toOption}, roles {repr l}, ops {repr pre}"
