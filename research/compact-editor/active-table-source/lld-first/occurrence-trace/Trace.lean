import Editor.Versions

open Editor Acquisition

/-- Run the version query used by the command and expose its ordered reads. -/
def main (args : List String) : IO Unit := do
  let [file, atPos, size, count] := args | throw (IO.userError "expected file, offset, size, count")
  let b ← IO.FS.readBinFile file
  let nat (s : String) := match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError "expected natural number")
  let q := (Versions.wordQuery (Header.format b) b.size (← nat atPos) (← nat size) (← nat count) true).run
  let rows ← IO.ofExcept (q.run b)
  for (provider, pos, value) in rows do
    IO.println s!"word {provider} {pos} {value}"
  for a in q.spans b do
    IO.println s!"read {a.pos} {a.len}"
