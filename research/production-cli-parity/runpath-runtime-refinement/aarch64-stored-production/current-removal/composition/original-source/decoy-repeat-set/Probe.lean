import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def report (r : Except String (Array (Nat × ByteArray))) : String :=
  match r with
  | .error e => "error " ++ e
  | .ok refs => reprStr ((refs.filter (fun r => r.1 == 15 || r.1 == 29)).map
      (fun r => (r.1,String.fromUTF8! r.2)))

def main (args : List String) : IO Unit := do
  let reference :: files := args | throw (IO.userError "reference files")
  let baseline ← IO.FS.readBinFile reference
  let obs ← IO.ofExcept (StoredRunpath.observe baseline)
  for file in files do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    let reg := StoredRunpath.observe bs
    let stored := match reg with
      | .error e => "error " ++ e
      | .ok (rs,ns) => s!"{report (.ok rs)}; names={ns.size}; equalNames={ns == obs.2}; equalRefs={rs == obs.1}"
    let linked := do
      let dyn ← v.section bs ".dynamic"
      let some pool := v.sections[dyn.link]? | throw "missing linked string table"
      refStrings (pool.file.bytes bs) (← v.format.rows bs dyn.file)
    IO.println (String.intercalate "\t" [file,stored,report linked,report (runtimeStrings v bs)])
