import IndependentRow
def main (args : List String) : IO Unit := do
  let [before, after, provider] := args | throw <| IO.userError "inputs"
  let old ← IO.FS.readBinFile before
  let newFile ← IO.FS.readBinFile after
  let wanted := "libz.so.1".toUTF8 ++ ⟨#[0]⟩ ++ "=".toUTF8 ++ provider.toUTF8 ++ ⟨#[0, 0]⟩
  for q in [4096, 8192, 16384, 32768, 65536] do
    unless IndependentNote.loader old q == some (some wanted) && IndependentNote.loader newFile q == some none do
      throw <| IO.userError s!"unexpected observation at {q}"
  let some x := IndependentNote.observe old | throw <| IO.userError "source meaning"
  let some y := IndependentNote.observe newFile | throw <| IO.userError "final meaning"
  unless x.named == some (some wanted) && y.named == none do throw <| IO.userError "named reading"
  let some (base,header) := IndependentNote.leadingHeader? old | throw <| IO.userError "original header inverse"
  unless header.size == 56 && header == newFile.extract base (base + header.size) do
    throw <| IO.userError "independent header inverse differs from the running package"
  let some original := OccurrenceErase.observe? old | throw <| IO.userError "original section election"
  let s := original.named
  let clear := DedicatedDirectory.blankBytes
  let candidate := Editor.Header.emit old [(base,header),(s.base,clear ((Editor.Header.format old).stride false)),
    (s.file.pos,clear s.file.len)]
  unless candidate == newFile do throw <| IO.userError "complete original-derived package differs"
  IO.println s!"Five source/final loader readings, both names, {header.size} header bytes and all {candidate.size} file bytes passed."
#print axioms IndependentNote.first_at
#print axioms IndependentNote.inherited
