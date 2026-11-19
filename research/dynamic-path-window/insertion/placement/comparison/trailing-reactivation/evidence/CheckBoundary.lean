import StrippedRemovalSource
open ElfDenotation Growth
def main (args : List String) : IO Unit := do
  for path in args do
    let file := Buffer.ofByteArray (← IO.FS.readBinFile path)
    match DirectBoundary.readBoundary file with
    | .ok _ => IO.println "ok"
    | .error e => IO.println s!"error: {e}"
