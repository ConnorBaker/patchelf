import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (argv : List String) : IO Unit := do
  let [input,request,destination] := argv | throw (IO.userError "source request output")
  let original ← IO.FS.readBinFile input
  let v ← IO.ofExcept (view original)
  let b ← IO.ofExcept (mipsPathSource v original false)
  let out ← IO.ofExcept (insertDynamicString b request.toUTF8 15 false none 4096 false true none false false true)
  IO.FS.writeBinFile destination out
  IO.println (b.size,out.size)
