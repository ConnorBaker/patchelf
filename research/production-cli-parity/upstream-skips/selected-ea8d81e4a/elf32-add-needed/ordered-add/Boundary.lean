import Patchelf.Main
open Patchelf Elf ClassView CLI
#eval show IO Unit from do
  for n in ["before","first","changed","last","end"] do
    let b ← IO.FS.readBinFile ("boundary-"++n)
    let out := addBeforeDynamic b "libfoo.so".toUTF8 4096
    IO.println s!"{n} {repr (out.map ByteArray.size)}"
