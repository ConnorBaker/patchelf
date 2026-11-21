import Linked
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [input,out] := args | throw (IO.userError "SOURCE OUT")
  let src ← IO.FS.readBinFile input
  let q ← IO.ofExcept (acquire src "$ORIGIN/../lib".toUTF8 true)
  let _ ← IO.ofExcept q.complete
  for i in [:q.s.linked.size] do
    let _ ← IO.ofExcept (q.linked i)
  IO.FS.writeBinFile out (image q.p src)
  IO.println s!"original licensed {q.p.words.length} words and {q.p.reads.length} reads, linked {q.s.linked.size}"
