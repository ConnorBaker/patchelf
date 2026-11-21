import Patchelf.Main
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
 let d := (← IO.getEnv "REISSUE_OUT").getD "series"
 IO.FS.createDirAll d
 for n in ["foreign-tag","no-read","relro-less","relro-more","ordinary.unregistered","add-needed-anchor.unregistered","add-needed-anchor-stripped.unregistered"] do
  let f := "data/"++n
  let g := d++"/"++n++".control"
  IO.FS.writeBinFile g "SENTINEL".toUTF8
  let rc ← _root_.main ["--add-needed","libbar.so","--output",g,f]
  let b ← IO.FS.readBinFile g
  IO.println s!"{n} rc={rc} size={b.size} unchanged={b=="SENTINEL".toUTF8}"
