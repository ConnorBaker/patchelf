import Patchelf.Main
open Patchelf Elf CLI ClassView
#eval show IO Unit from do
  for n in ["below","equal","above","unaltered"] do
    let src := "data/"++n
    let dst := src++".normal"
    let b ← IO.FS.readBinFile src
    let alt := checkedAddLayout b "libfoo.so".toUTF8 4096 false
    IO.FS.writeBinFile dst "sentinel".toUTF8
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dst,src]
    let out ← IO.FS.readBinFile dst
    if let .ok x := alt then IO.FS.writeBinFile (src++".sparse") x
    IO.println s!"{n} rc={rc} bytes={out.size} sparse={repr (alt.map ByteArray.size)}"
