import PhysicalRows
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image SingleSource

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "FILE"
  let src ← IO.FS.readBinFile file
  let q ← IO.ofExcept (acquire src "$ORIGIN/../lib".toUTF8 true)
  let some r := q.s.linked[0]? | throw <| IO.userError "no linked table"
  let f := q.s.view.format
  let area := r.extent
  let predicted := rows q r
  let writes := q.p.words
  let image := image q.p src
  let actual ← IO.ofExcept (f.rows image area)
  let same := actual == predicted
  let paths := r.rows.filter (fun v => pathTag v.1)
  let mut mapped := 0
  for (_,rs) in q.s.worlds do
    for role in rs do
      let m ← IO.ofExcept (q.s.view.runtimeOrigin (some role.layers) src role.extent.pos role.extent.len)
      unless m == area && role.rows == r.rows do throw <| IO.userError "different mapped physical origin"
      mapped := mapped+1
  let mutableCells := r.rows.toList.zipIdx.flatMap fun (row,i) => [.tag,.value].filterMap fun k =>
    if PhysicalRows.writable row.1 k then some (PhysicalRows.cell f area i k) else none
  let kept := PhysicalRows.retained f area r.rows
  IO.println s!"active={r.rows.size} proposed={predicted.size} originalPaths={paths.size} mappedSame={mapped} fieldEdits={mutableCells.length} retained={kept.length} actualDecoderMatches={same}"
  let init := fun (xs : Array (Nat × Nat)) => xs.findIdx? fun v => v.1 == 12
  IO.println s!"DT_INIT ordinals {repr (init r.rows)} -> {repr (init actual)}, NULL ordinals {r.rows.size} -> {actual.size}"
  IO.println s!"NULL values {f.field src f.dynamic (area.pos+r.rows.size*f.dynamic.size) .value} -> {f.field image f.dynamic (area.pos+actual.size*f.dynamic.size) .value}"
  let certificate := PhysicalRows.decoded q r area
  match certificate with
  | .ok _ => unless same do throw <| IO.userError "decoder mismatch"
  | .error why => throw <| IO.userError why
  IO.println s!"certified {writes.length} assignments, first NULL at {area.pos+predicted.size*f.dynamic.size}"
