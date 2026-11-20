import Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for path in args do
    let bytes ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view bytes)
    let names := fun (result : Except String (Array (Nat × ByteArray))) =>
      result.map fun xs => xs.toList.map fun (k,bs) => (k,String.fromUTF8? bs)
    IO.println (repr (path,names (v.dynamicStrings bytes),names (runtimeStrings v bytes)))
