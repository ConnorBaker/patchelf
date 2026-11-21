import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource
def main (args : List String) : IO Unit := do
  let [input,reference] := args | throw (IO.userError "original and candidate")
  let src ← IO.FS.readBinFile input
  let target ← IO.FS.readBinFile reference
  let q ← IO.ofExcept (acquire src "$ORIGIN/../lib".toUTF8 true)
  let addr := 1050164
  let writes := q.p.words.filter fun (s,bytes) => s.pos ≤ addr && addr < s.pos+bytes.size
  unless writes.isEmpty && target == image q.p src && src[addr]? == some 1 && target[addr]? == some 1 do
    throw (IO.userError "unexpected support or output")
  IO.println s!"{q.p.words.length} assignments, {writes.length} cover the st_info byte, original and complete candidate both contain 1"
