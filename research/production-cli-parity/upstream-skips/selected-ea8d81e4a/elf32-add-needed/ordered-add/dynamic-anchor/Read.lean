import Patchelf.Main
open Patchelf Elf CLI
#eval show IO Unit from do
  let b ← IO.FS.readBinFile "client"
  for (name,compact) in [("compact",true),("sparse",false)] do
    let out ← IO.ofExcept <| checkedAddLayout b "libfoo.so".toUTF8 4096 compact
    IO.FS.writeBinFile name out
