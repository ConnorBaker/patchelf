import ElfTheory.VersionEdit

private def pairs : List String → Option (List (ByteArray × ByteArray))
  | [] => some []
  | old :: fresh :: rest => ((old.toUTF8,fresh.toUTF8) :: ·) <$> pairs rest
  | [_] => none

def main (args : List String) : IO UInt32 := do
  let input :: output :: names := args | return 2
  let some changes := pairs names | return 2
  let src ← IO.FS.readBinFile input
  let some out := ElfTheory.VersionEdit.edit? src (fun n => (changes.lookup n).getD n) ⟨0,0⟩ | return 1
  IO.FS.writeBinFile output out
  return 0
