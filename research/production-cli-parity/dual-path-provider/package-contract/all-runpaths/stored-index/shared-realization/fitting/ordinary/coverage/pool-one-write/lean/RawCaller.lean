import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let [input,out,mode] := args | throw (IO.userError "SOURCE OUT MODE")
  let src ← IO.FS.readBinFile input
  let s ← IO.ofExcept (pathNameSource src)
  let raw := "$ORIGIN/../lib".toUTF8 ++ ⟨#[0,255,7]⟩
  let outBytes ← IO.ofExcept (chooseRawSet src s raw (mode=="force") (.error "ordinary unavailable"))
  IO.FS.writeBinFile out outBytes
