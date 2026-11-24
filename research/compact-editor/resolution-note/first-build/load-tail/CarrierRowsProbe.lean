import CarrierRows

open Editor Editor.Header Editor.ResolutionNote

private def check (file : ByteArray) (wanted : E Views) (counts : List (Option Nat)) : IO Unit := do
  let (_,ps) ← IO.ofExcept (Section.rows file true)
  let found := (ps.toList.filter (·.kind == 4)).map fun p => (CacheRows.row file ps p).toOption.map List.length
  unless found == counts do throw <| IO.userError s!"row counts {found}, expected {counts}"
  for result in [inspect file, CacheRows.denotation file] do
    let equal := match result, wanted with
      | .ok a, .ok b => a == b
      | .error a, .error b => a == b
      | _, _ => false
    unless equal do throw <| IO.userError "unexpected named, runtime or error reading"

private def controls (file desc : ByteArray) : IO Unit := do
  let (_,ps) ← IO.ofExcept (Section.rows file true)
  let [property,cache] := ps.toList.filter (·.kind == 4) | throw <| IO.userError "expected two PT_NOTEs"
  unless property.alignment == 8 && property.file.len == 32 && cache.alignment == 4 do
    throw <| IO.userError "unexpected GNU note geometry"
  let f := Header.format file
  let good := ByteArray.mk #[102,0,0]
  let bad := "bad".toUTF8
  let early := fun data => emit file [(property.file.pos,
    f.encode 6 4 ++ f.encode 3 4 ++ f.encode noteType 4 ++ owner ++ ⟨Array.replicate 6 0⟩ ++ data ++ ⟨Array.replicate 5 0⟩)]
  let late := (desc.extract 0 (desc.size-2)) ++ "xx".toUTF8
  let both := fun ds => Except.ok (Views.mk (some (some desc)) ds)
  check (early good) (both [good,desc]) [some 1,some 1]
  check (emit (early good) [(cache.file.pos+20,late)]) (.ok ⟨some (some late),[good,late]⟩) [some 1,some 1]
  check (early bad) (.error "a resolution cache note is already present with an invalid descriptor") [some 1,some 1]
  check (emit (early bad) [f.putWord cache.base (f.rowSize true) (cache.file.len-1)])
    (.error "partially file-backed runtime note") [some 1,none]

/-- Inputs are the provider path followed by three original/published DSO pairs in the documented order. -/
def main (args : List String) : IO Unit := do
  let [provider,prop,published,buildId,buildIdOut,mixed,mixedOut] := args | throw <| IO.userError "expected seven arguments"
  let desc := "libz.so.1".toUTF8.push 0 ++ ("=" ++ provider).toUTF8.push 0 |>.push 0
  let empty := Except.ok (Views.mk none [])
  let changed := Except.ok (Views.mk (some (some desc)) [desc])
  let out ← IO.FS.readBinFile published
  check (← IO.FS.readBinFile prop) empty [some 0]
  check out changed [some 0,some 1]
  check (← IO.FS.readBinFile buildId) empty [some 0]
  check (← IO.FS.readBinFile buildIdOut) changed [some 1]
  check (← IO.FS.readBinFile mixed) empty [some 0,some 0]
  check (← IO.FS.readBinFile mixedOut) changed [some 0,some 1]
  controls out desc
  IO.println "Six package readings and four changed-file controls agree."
