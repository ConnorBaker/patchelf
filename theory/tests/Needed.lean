import ElfTheory.NeededPool

def main (args : List String) : IO UInt32 := do
  let input :: output :: old :: name :: start :: length :: coords := args | return 2
  let some pos := start.toNat? | return 2
  let some len := length.toNat? | return 2
  let some keep := coords.mapM String.toNat? | return 2
  let src ← IO.FS.readBinFile input
  let some out := ElfTheory.NeededPool.replace? src old.toUTF8 name.toUTF8 ⟨pos,len⟩ keep | return 1
  IO.FS.writeBinFile output out
  return 0
