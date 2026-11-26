import ElfTheory.Needed

def main (args : List String) : IO UInt32 := do
  let input :: output :: old :: name :: coords := args | return 2
  let some keep := coords.mapM String.toNat? | return 2
  let source ← IO.FS.readBinFile input
  let some file := ElfTheory.Needed.replace? source old.toUTF8 name.toUTF8 keep | return 1
  IO.FS.writeBinFile output file
  return 0
