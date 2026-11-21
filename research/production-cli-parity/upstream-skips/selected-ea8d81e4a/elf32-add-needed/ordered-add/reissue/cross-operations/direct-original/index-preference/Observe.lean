import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd

def main (args : List String) : IO Unit := do
  let [source,target] := args | throw (IO.userError "source target")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let some q := dependencyCursor src | throw (IO.userError "cursor")
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let before ← IO.ofExcept (dependencyReadings src q)
  IO.println s!"before={repr (before.map (·.map String.fromUTF8!))}"
  IO.println s!"after={repr ((dependencyReadings out q).map (·.map (·.map String.fromUTF8!)))}"
  IO.println s!"objectsEqual={(i386PathObjects src).toOption==(i386PathObjects out).toOption}"
  let a : FlagArgs := {replacements := [("libbar.so".toUTF8,"libfoo.so".toUTF8)]}
  let e := DependencyEdit.request [] [] a.replacements
  IO.println s!"guard={repr (checkDependencyRequest src out q a e)}"
  let candidate := dependencySlots src q e
  IO.println s!"slots={repr (candidate.map fun b => ((i386PathObjects src).toOption==(i386PathObjects b).toOption,checkDependencyRequest src b q a e))}"
  let oldKeys := rows.toList.filterMap (fun r => if r.1==1 then some r.2 else none)
  IO.println s!"oldindices={repr oldKeys}; newindices={repr ((view out >>= fun w => w.format.rows out dyn.file).map fun rs => rs.toList.filterMap (fun r => if r.1==1 then some r.2 else none))}"
