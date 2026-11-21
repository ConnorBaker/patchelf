import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "original provider file")
  let b ← IO.FS.readBinFile file
  let placed ← IO.ofExcept (setClassPath b "/nonexistent".toUTF8 true none 4096 false)
  let v ← IO.ofExcept (view placed)
  let pool ← IO.ofExcept (v.section placed ".dynstr")
  let some load := v.segments.find? (fun p => p.kind==1 && pool.file.pos≥p.file.pos && pool.file.pos+pool.file.len≤p.file.pos+p.file.len) | throw (IO.userError "pool owner")
  IO.FS.writeBinFile (file++".prepared") placed
  IO.FS.writeBinFile (file++".occupied") (placed.set! (load.file.pos+load.file.len) 1)
