import Patchelf.Main
open Patchelf Elf CLI ClassView
#eval show IO Unit from do
  for n in ["ordinary","large"] do
    let src ← IO.FS.readBinFile ("inputs/"++n)
    let dst := n++".normal"
    IO.FS.writeBinFile dst "SENTINEL".toUTF8
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dst,"inputs/"++n]
    let r := addBeforeDynamic src "libfoo.so".toUTF8 4096
    let bytes ← IO.FS.readBinFile dst
    IO.println s!"{n} rc={rc}, direct={repr (r.map ByteArray.size)}, public equal={r.toOption == some bytes}, sent={bytes=="SENTINEL".toUTF8}"
