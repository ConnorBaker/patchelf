import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let v ← IO.ofExcept (view src)
    let di ← IO.ofExcept (uniqueIndex v.segments (·.kind == 2) "dynamic")
    let d ← IO.ofExcept (v.section src ".dynamic")
    let some h := v.segments[di]? | throw (IO.userError "missing segment")
    let pt := h.file
    let s := d.file
    let rows ← IO.ofExcept (v.format.rows src s)
    IO.println (repr (pt.pos,pt.len,s.pos,s.len,rows.size))
    IO.println (repr (v.format.checkSpare src pt rows.size, v.format.checkSpare src s rows.size))
    IO.println (repr ((runtimeStrings v src).map Array.size,(v.dynamicStrings src).map Array.size,
      (runtimeRelocations src).map (·.2.size)))
    IO.println (repr ((setClassPath src (ByteArray.mk #[255]) false none 4096 false).map ByteArray.size))
