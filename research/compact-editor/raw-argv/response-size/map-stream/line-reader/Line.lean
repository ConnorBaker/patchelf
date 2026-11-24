def main (args : List String) : IO Unit := do
  let h ← IO.FS.Handle.mk (System.FilePath.mk args.head!) .read
  let line ← h.getLine
  IO.println line.toUTF8.data
