import OriginalTables

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for tag in [15,29] do
      let result := (ModeWitness.acquire src "/nonexistent".toUTF8 tag).map fun s => s.roles.map (·.table.pos)
      IO.println s!"{System.FilePath.fileName path} mode={tag} {repr result}"
