import Patchelf.Main
open Patchelf Elf CLI
#eval show IO Unit from do
  let b ← IO.FS.readBinFile "client"
  let capture := fun compact => checkedAddLayout b "libfoo.so".toUTF8 4096 compact
  IO.println s!"layouts={repr ((capture true).map ByteArray.size, (capture false).map ByteArray.size)}"
  let out ← IO.ofExcept (capture false)
  IO.FS.writeBinFile "sparse" out
