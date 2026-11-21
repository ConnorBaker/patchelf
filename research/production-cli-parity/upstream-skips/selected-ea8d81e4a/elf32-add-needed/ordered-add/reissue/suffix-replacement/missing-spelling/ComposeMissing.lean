import Patchelf.Main
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement OrderedAdd
#eval show IO Unit from do
 for file in ["data/add-needed-anchor.2","data/add-needed-anchor-stripped.2"] do
  let src ← IO.FS.readBinFile file
  let old := "libfoo.so".toUTF8
  let name := "foo".toUTF8
  let ps := [(old,name)]
  let some q := dependencyCursor src | throw (IO.userError "cursor")
  let a : FlagArgs := {replacements := ps, values := [("--output",.inl "dest")]}
  let compose := fun (mode : Bool) => do
    let stage ← checkedAddLayout src name 4096 mode ((sourceAnchor src).map fun _ => .first)
    dependencySlots stage q (.request [] [name] ps)
  for (label,result) in [("addcompact", checkedAddLayout src name 4096 true ((sourceAnchor src).map fun _ => .first)), ("addsparse", checkedAddLayout src name 4096 false ((sourceAnchor src).map fun _ => .first)), ("combinedcompact",compose true),("combinedsparse",compose false)] do
   match result with
   | .error why => IO.println s!"{file} {label} declines: {why}"
   | .ok out =>
    IO.FS.writeBinFile (file++".missing-"++label) out
    let names := (dependencyReadings out q).map (·.map (·.map String.fromUTF8!))
    IO.println s!"{file} {label} {out.size}: {repr names}, terminal={repr (checkDependencyRequest src out q a (.request [] [] ps))}"
