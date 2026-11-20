import Patchelf.Elf.PathDynamicAdvance

open Patchelf.Elf Patchelf.Elf.ClassView

def inspectSource (bytes : ByteArray) := do
  let some s ← pathNameSource bytes | throw "ineligible source"
  return s

def remain (r : PathNameRole) := r.rows.filter DynamicRows.retained

def summary (old new : PathNameSource) : Except String String := do
  let some linked := old.linked[0]? | throw "no linked rows"
  let interesting : PathNameRole → Array (Nat × Nat) := fun (r : PathNameRole) =>
    r.rows.filter fun row => row.1 == 29 || row.1 == 0x6ffffffb
  let roles := old.worlds.map fun (p,rs) => (p,rs.map interesting)
  let rawKept := new.linked.map (·.rows) == old.linked.map remain &&
    (new.worlds.map fun (p,rs) => (p,rs.map fun (r : PathNameRole) => r.rows)) ==
    (old.worlds.map fun (p,rs) => (p,rs.map remain))
  let strings := old.worlds.all fun (_,rs) => rs.all (fun r => r.strings == linked.strings)
  return s!"linked={repr (interesting linked)} worlds={repr roles} sameSourceStrings={strings} ownRows={rawKept} ownMeaning={new.meaning == old.meaning.withoutPaths}"

def main (args : List String) : IO Unit := do
  match args with
  | ["set",file,destination] =>
    let src ← IO.FS.readBinFile file
    match advancePathAt src 1 with
    | .ok bs => IO.FS.writeBinFile destination bs; IO.println "ok"
    | .error why => IO.println s!"refused {why}"
  | ["check",file,destination] =>
    let src ← IO.FS.readBinFile file
    let dst ← IO.FS.readBinFile destination
    let old ← IO.ofExcept (inspectSource src)
    let new ← IO.ofExcept (inspectSource dst)
    IO.println (← IO.ofExcept (summary old new))
    IO.println s!"search={repr ((advanceLeadingPath src).map fun _ => ())}"
  | _ => throw (IO.userError "use set or check and two paths")
