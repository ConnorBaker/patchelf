import OriginalTables
def bench (args : List String) : IO Unit := do
  let files ← args.mapM (fun (path : String) => IO.FS.readBinFile (System.FilePath.mk path))
  let go ← IO.monoNanosNow
  let mut n := 0
  for _ in [:20] do
    for b in files do
      for tag in [15,29] do
        let s ← IO.ofExcept (ModeWitness.acquire b "/nonexistent".toUTF8 tag)
        n := n + s.roles.length
  let stop ← IO.monoNanosNow
  IO.println s!"{n} {(stop-go)/1000000}ms"
