import Patchelf.Elf.MappedPathSet
open Patchelf Patchelf.Elf ClassView

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let t ← IO.monoMsNow
  let some source ← IO.ofExcept (pathNameSource src) | IO.println s!"{file}: outside profile"
  let elected := (← IO.monoMsNow)-t
  let t1 ← IO.monoMsNow
  let (linked,worlds) ← IO.ofExcept (MappedPathSet.readOnlyObjectsAt src source)
  -- Force observed bytes through an IO action before reading the timer.
  let count := linked.foldl (fun n r => n+(r.2.2.getD ByteArray.empty).size) 0
  IO.println s!"{file}: {linked.length} objects, {count} bytes, {worlds.length} worlds"
  let elapsed := (← IO.monoMsNow)-t1
  IO.println s!"source {elected}ms; object+summary-IO {elapsed}ms"
