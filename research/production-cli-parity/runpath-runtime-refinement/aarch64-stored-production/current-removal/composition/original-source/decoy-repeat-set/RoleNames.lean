import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

private def summary (ref : Array (Option ByteArray)) (rows : Except String (Array (Option ByteArray))) :=
  match rows with
  | .error e => "error " ++ e
  | .ok rs => s!"count={rs.size} equalAll={rs == ref} changedOrdinals={(repr ((Array.range ref.size).filter (fun i => rs[i]? != ref[i]?))).pretty 10000}"

def compareRoles (v : View) (bs : ByteArray) (useRuntime : Bool) := do
  let role ← v.directStringRole bs "runtime origin" "runtime coordinate" "missing tag"
  let symAddr ← StoredRunpath.uniqueValue role.rows.toList 6
  let i ← uniqueIndex v.sections (fun s => s.kind == 11 && s.addr == symAddr) "DYNSYM"
  let some sym := v.sections[i]? | throw "missing symbol section"
  let targets ← v.backing bs symAddr sym.file.len
  let some linked := v.sections[sym.link]? | throw "missing symbol-linked pool"
  let pool := if useRuntime then role.pool else linked.file
  StoredRunpath.names v.format ((if useRuntime then targets else sym.file).bytes bs) (pool.bytes bs)

def main (args : List String) : IO Unit := do
  let ref :: files := args | throw (IO.userError "reference files")
  let (r,_) ← IO.ofExcept (StoredRunpath.read (← IO.FS.readBinFile ref))
  for file in files do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    IO.println (String.intercalate "\t" [file,summary r.names (compareRoles v bs false),summary r.names (compareRoles v bs true)])
