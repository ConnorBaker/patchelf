import ElfTheory.Reference

/-- Exercise the theory on pool bytes and a DT_NEEDED index recovered by the fixture. -/
def main (args : List String) : IO UInt32 := do
  let [poolFile, old, name] := args | return 2
  let some previous := old.toNat? | return 2
  let pool ← IO.FS.readBinFile poolFile
  let request := (ElfTheory.Reference.inverse pool ()).compile name.toUTF8
  let some result := ElfTheory.Dependent.solve? request (fun _ => previous) | return 1
  IO.println (result ())
  return 0
