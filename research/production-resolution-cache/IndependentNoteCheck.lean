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
  let some (_,_,worlds) := result.source.original.programs.find? (fun (_,_,ws) => ws.any (·.any (·.2.frame.isSome))) |
    throw <| IO.userError "original mapped packet"
  let some (original,record) := worlds.reduceOption.find? (·.2.frame.isSome) | throw <| IO.userError "mapped root"
  let some frame := record.frame | throw <| IO.userError "mapped contribution"
  let changed (i : Nat) := [(i,ByteArray.mk #[newFile[i]! ^^^ 1])]
  let dormant := changed (original.pos+frame.pos)
  let live := changed (original.stop-1)
  unless Editor.Header.preserves newFile result.frame dormant && !(Editor.Header.preserves newFile result.frame live) do
    throw <| IO.userError "published NOTE permissions"
  let bytes (w : Editor.Header.Writes) := Editor.Header.emit newFile w
  let carriers (b : ByteArray) := (IndependentNote.observe b).map (·.carriers)
  unless carriers (bytes dormant) == some y.carriers && carriers (bytes live) != some y.carriers &&
      y.loaderByPage == ((IndependentNote.observe (bytes live)).map (·.loaderByPage)).getD [] &&
      Editor.ResolutionNote.state (bytes live) == Editor.ResolutionNote.state newFile do
    throw <| IO.userError "opaque independent payload or reader distinction"
  IO.println s!"Five source/final loader readings, both names and all {newFile.size} derived file bytes passed."
#print axioms IndependentNote.first_at
#print axioms IndependentNote.inherited
