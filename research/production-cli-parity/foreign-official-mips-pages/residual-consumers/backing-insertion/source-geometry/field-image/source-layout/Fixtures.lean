import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [provider] := args | throw (IO.userError "original MIPS provider")
  let src ← IO.FS.readBinFile provider
  let prepared ← IO.ofExcept (setClassPath src "/nonexistent".toUTF8 true none 4096 false)
  let v ← IO.ofExcept (view prepared)
  let pool ← IO.ofExcept (v.section prepared ".dynstr")
  let some p := v.segments.find? (fun s => s.kind==1 && pool.file.pos≥s.file.pos &&
      pool.file.pos+pool.file.len≤s.file.pos+s.file.len) | throw (IO.userError "pool owner")
  IO.FS.writeBinFile (provider++".prepared") prepared
  IO.FS.writeBinFile (provider++".occupied") (prepared.set! (p.file.pos+p.file.len) 1)
