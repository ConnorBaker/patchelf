import ModeChecked
open Patchelf.Elf ClassView StoredNeeded MappedPathSet

/-- Locate the unique original path field and its own section-linked string pool. -/
def linkedSlot (src text : ByteArray) : Except String (Words × Span × Nat × Nat) := do
  let some s ← pathNameSource src | throw "no elected source"
  let [r] := s.linked.toList | throw "requires one section-linked role"
  let [(row, i)] := r.rows.toList.zipIdx.filter (fun p => pathTag p.1.1) | throw "requires one path"
  let some sec := s.view.sections.find? (fun sec => sec.kind == 6 && sec.file == r.extent) | throw "no section owner"
  let some pool := s.view.sections[sec.link]? | throw "no linked pool"
  let some old := (StringTable.mk r.pool).lookup row.2 | throw "no original spelling"
  let cell := s.view.format.dynamic.locate .tag (r.extent.pos + i*s.view.format.dynamic.size)
  let tag : Words := if row.1 == 15 then [] else [(cell,encode s.view.format cell.len 15)]
  let slot := Span.mk (pool.file.pos + row.2) (old.size+1)
  let fields := (slot,rewritePathRange (slot.bytes src) 0 old.size text) :: tag
  return (fields,pool.file,row.2,old.size)

def main (args : List String) : IO Unit := do
  let [file, arg] := args | throw (IO.userError "expected ORIGINAL REQUEST")
  let src ← IO.FS.readBinFile file
  let text := arg.toUTF8
  let .ok (fields,pool,start,n) := linkedSlot src text | throw (IO.userError "cannot elect linked slot")
  IO.println s!"source pool {pool.pos} + {start} length {n}, {fields.length} assignments"
  match VersionSupport.ModeChecked.checkedFromPlan src text true fields pool start n with
  | .ok _ => IO.println "original checkedFromPlan: accepted"
  | .error e => IO.println s!"original checkedFromPlan: {e}"
  let .ok (some source) := pathNameSource src | throw (IO.userError "cannot elect actual source")
  let out := emit src fields
  match check src source text true out with
  | .ok _ => IO.println "actual MappedPathSet.check: accepted"
  | .error e => IO.println s!"actual MappedPathSet.check: {e}"
