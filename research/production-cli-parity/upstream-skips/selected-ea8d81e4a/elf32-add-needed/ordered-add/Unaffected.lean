import Patchelf.Main
open Patchelf Elf ClassView CLI
#eval show IO Unit from do
  for name in ["ordinary","large"] do
    let inFile := "gnu/"++name
    let src ← IO.FS.readBinFile inFile
    let dst := inFile++".out"
    let old := addDynamicNeededBytes src ["libfoo.so".toUTF8] 4096 false
    let r ← _root_.main ["--add-needed","libfoo.so","--output",dst,inFile]
    let out ← IO.FS.readBinFile dst
    IO.println s!"{inFile} main={r} prior source choice={old.toOption==some out} size={out.size}"
