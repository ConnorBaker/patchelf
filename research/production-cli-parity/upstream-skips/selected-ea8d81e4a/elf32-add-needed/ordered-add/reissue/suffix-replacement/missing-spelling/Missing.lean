import Patchelf.Main
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement OrderedAdd
#eval show IO Unit from do
 for file in ["data/add-needed-anchor.2","data/add-needed-anchor-stripped.2"] do
  let src ← IO.FS.readBinFile file
  let old := "libfoo.so".toUTF8
  let name := "foo".toUTF8
  let ps := [(old,name)]
  let some s ← IO.ofExcept (MappedRequirements.elect src) | throw (IO.userError "roles")
  let some q := dependencyCursor src | throw (IO.userError "cursor")
  let obs ← IO.ofExcept (interpret src)
  let some check := providerCheck? src ps | throw (IO.userError "names")
  let a : FlagArgs := {replacements := ps, values := [("--output",.inl "dest")]}
  for (label,result) in [("stored",foreignStored src ps),("class-fit",replaceSlot src name false 4096 (some old)),("serial",foreignReplaceWithSpelling src ps 4096),("provider",checkedProvider src ps 4096),("materials",do let (writes,reads) ← spellingMaterials src old name s; spellBytes src writes reads),("originalSpelling",originalSpelling src ps s obs),("providerPath",providerPathSpelling src none ps check),("providerPlan",do let ws ← providerPathPlan src none ps s true true; pure (emit src ws)),("occurrence",do let ws ← occurrencePlan src ps s; pure (emit src ws))] do
   match result with
   | .error why => IO.println s!"{file} {label} declines: {why}"
   | .ok out =>
    IO.FS.writeBinFile (file++".missing-"++label) out
    let names := (dependencyReadings out q).map (·.map (·.map String.fromUTF8!))
    IO.println s!"{file} {label} {out.size}: {repr names}, terminal={repr (checkDependencyRequest src out q a (.request [] [] ps))}"
