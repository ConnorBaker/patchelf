import Stored
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
def main (args : List String) : IO Unit := do
  let [file,dest,path] := args | throw (IO.userError "source dest request")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "unacquired")
  let _ ← IO.ofExcept (RealStored.qualifies src path.toUTF8 false)
  let out ← IO.ofExcept (stored src s 29 path.toUTF8)
  IO.FS.writeBinFile dest out
