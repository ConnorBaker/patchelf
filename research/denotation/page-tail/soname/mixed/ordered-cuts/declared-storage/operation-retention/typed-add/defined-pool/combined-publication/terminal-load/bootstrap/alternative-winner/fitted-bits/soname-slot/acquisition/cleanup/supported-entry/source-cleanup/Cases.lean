import Bridge
open Patchelf Elf ClassView StoredCleanup
def main (args : List String) : IO Unit := do
  let [file,mode,old,dest] := args | throw (IO.userError "SOURCE SET-or-FORCE old-window OUTPUT")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source")
  let (r,area) ← IO.ofExcept ((← IO.ofExcept (MappedPathSet.pools src s)).head?.elim (.error "no pool") Except.ok)
  let some row := r.rows.find? (fun (tag,_) => ClassView.pathTag tag) | throw (IO.userError "no source path")
  let window := Span.mk (area.pos+row.2) (old.toUTF8.size+1)
  let q ← IO.ofExcept (original src "/original/long".toUTF8 (mode=="FORCE") window (old.toUTF8.push 0))
  IO.println s!"source={repr (window.bytes src)} pos={window.pos} pre={repr (window.bytes q.storedBytes)} out={repr (window.bytes q.out)} check={repr (consumer.check src q.out)}"
  IO.FS.writeBinFile dest q.out
