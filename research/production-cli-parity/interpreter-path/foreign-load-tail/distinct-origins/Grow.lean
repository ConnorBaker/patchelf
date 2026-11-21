import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "two paths required")
  let b ← IO.FS.readBinFile src
  let v ← IO.ofExcept (view b)
  let z ← IO.ofExcept (growInterpreter v b "/packages/relocated/toolchain/lib/ld.so.1".toUTF8 4096 false)
  IO.FS.writeBinFile out z
