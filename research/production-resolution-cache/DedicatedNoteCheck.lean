import ElfTheory.CachedReplacement

open Editor.ResolutionNote

/-- Same canonical named bytes, aligned differently for the segment's consumer. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected package directory")
  let dir : System.FilePath := dir
  for alignment in [4,8] do
    let src ← IO.FS.readBinFile (dir / s!"canonical-align-{alignment}.so")
    let v ← IO.ofExcept (inspect src)
    let some (some desc) := v.named | throw (IO.userError "missing named cache")
    let expected := if alignment == 4 then [desc] else []
    let (out,_) ← IO.ofExcept (eraseWith (ElfTheory.CachedReplacement.storage src) src)
    unless v.runtime == expected && (← IO.ofExcept (inspect out)) == (⟨none,[]⟩ : Views) do
      throw (IO.userError "unexpected source or erased note interpretation")
