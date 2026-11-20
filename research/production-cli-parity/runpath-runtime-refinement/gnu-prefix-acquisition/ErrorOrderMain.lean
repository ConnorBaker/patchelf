import SelectedHash
open ElfDenotation Growth
def main (args : List String) : IO Unit := do
  for path in args do
    let source := Buffer.ofByteArray (← IO.FS.readBinFile path)
    let image ← IO.ofExcept (SharedDocument.decode source)
    let start ← IO.monoMsNow
    match SelectedHash.readGNU 11 source image with
    | .ok _ => IO.println s!"accepted {path}"
    | .error e => IO.println s!"{path}: {e}; readerMs={ (← IO.monoMsNow) - start}"
