import ElfTheory.VersionEdit

def main (args : List String) : IO UInt32 := do
  let [input, nameOnly, joint, old, newName] := args | return 2
  let src ← IO.FS.readBinFile input
  let old := old.toUTF8
  let name := newName.toUTF8
  let writable : Editor.Header.Area := ⟨0, 0⟩
  let some a := ElfTheory.NeededPool.replace? src old name writable | return 1
  let some b := ElfTheory.VersionEdit.replace? src old name writable | return 1
  let groups := ElfTheory.VersionOwners.names
  unless groups src == some ([old], [old]) && groups a == some ([name], [old]) &&
      groups b == some ([name], [name]) do return 1
  IO.FS.writeBinFile nameOnly a
  IO.FS.writeBinFile joint b
  return 0
