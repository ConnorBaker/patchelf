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
  let some v := (view src).toOption | throw (IO.userError "view")
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let some (_,idx) := rows.find? (fun (t,k) => t == 1 && (StringTable.mk (pool.file.bytes src)).lookup k == some old) | throw (IO.userError "no original")
  let field : Span := ⟨pool.file.pos+idx,name.size+1⟩
  let a0 := spellBytes src [(field,name.push 0)] (v.compactionReads dyn)
  for (label,result) in [("word-only",a0),("reserve-empty-path",pathWithNeededStorage src ByteArray.empty [name] false 4096 false),("reserve-path",pathWithNeededStorage src ".".toUTF8 [name] false 4096 false),("insert-only",do let s ← pathWithNeededStorage src ".".toUTF8 [name] false 4096 false; dependencySlots s q (.request [] [] ps))] do
   match result with
   | .error why => IO.println s!"{file} {label} declines: {why}"
   | .ok out =>
    IO.FS.writeBinFile (file++".missing-"++label) out
    let names := (dependencyReadings out q).map (·.map (·.map String.fromUTF8!))
    IO.println s!"{file} {label} {out.size}: {repr names}, terminal={repr (checkDependencyRequest src out q a (.request [] [] ps))}"
