import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
def main (argv : List String) : IO Unit := do
  let [file,text,out] := argv | throw (IO.userError "INPUT TEXT OUT")
  let src ← IO.FS.readBinFile file
  let request := text.toUTF8
  let v ← IO.ofExcept (view src)
  IO.println s!"stored {(StoredRunpath.set v src request).isOk}"
  let result ← IO.ofExcept (setClassPath src request false none 4096 false)
  IO.FS.writeBinFile out result
  let (rows,names) ← IO.ofExcept (StoredRunpath.observe src)
  let (rows',names') ← IO.ofExcept (StoredRunpath.observe result)
  IO.println s!"class {result.size} retain names {names == names'} ordered append {rows' == rows.push (29,request)}"
