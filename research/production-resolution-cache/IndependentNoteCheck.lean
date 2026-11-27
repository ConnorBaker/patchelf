import IndependentFile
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
  let some result := IndependentFile.derive? old | throw <| IO.userError "no original-derived edit"
  unless result.out == newFile do throw <| IO.userError "whole-file inverse differs from the running package"
  IO.println s!"Five source/final loader readings, both names and all {newFile.size} derived file bytes passed."
#print axioms IndependentNote.first_at
#print axioms IndependentNote.inherited
