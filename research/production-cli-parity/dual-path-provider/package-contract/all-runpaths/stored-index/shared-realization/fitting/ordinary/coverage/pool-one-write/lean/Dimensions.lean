import SingleSource
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let src ← IO.FS.readBinFile input
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let raw := "$ORIGIN/../lib".toUTF8
  let first ← IO.ofExcept (PoolSource.select src s raw true)
  let mid ← IO.ofExcept (DynamicRows.write src first.words first.reads)
  let some roles ← IO.ofExcept (pathNameSource mid) | throw (IO.userError "missing intermediate")
  let second ← IO.ofExcept (prepare mid roles 15 true false (counted := some raw))
  let (_,_,ws,reads) ← IO.ofExcept (Single.placement src s raw true)
  IO.println s!"first {first.words.length} × {first.reads.length}; second {second.sites.size + second.fixed.length} × {second.reads.length}; single {ws.length} × {reads.length}"
