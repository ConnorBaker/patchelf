import Joint
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [input,out] := args | throw (IO.userError "SOURCE OUT")
  let src ← IO.FS.readBinFile input
  let ⟨q,_⟩ ← IO.ofExcept (fromOriginal src "$ORIGIN/../lib".toUTF8 true)
  IO.FS.writeBinFile out (image q.p src)
  IO.println s!"{q.p.words.length} writes, {q.p.reads.length} ranges, {q.s.linked.size} linked and {q.s.worlds.length} mapped worlds"
