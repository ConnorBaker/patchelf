import Patchelf.Main
open Patchelf Elf CLI
#eval show IO Unit from do
  for file in ["add-needed-anchor.2","add-needed-anchor-stripped.2"] do
    let path := "data/"++file
    let src ← IO.FS.readBinFile path
    let out := path++".missing-normal"
    IO.FS.writeBinFile out "SENTINEL".toUTF8
    let rc ← _root_.main ["--replace-needed","libfoo.so","foo","--output",out,path]
    let bytes ← IO.FS.readBinFile out
    let some q := OrderedAdd.dependencyCursor src | throw (IO.userError "no source cursor")
    IO.println s!"{file} rc={rc} bytes={bytes.size}"
    if rc==0 then
      for b in [src,bytes] do
        IO.println s!"{(← IO.ofExcept (OrderedAdd.dependencyReadings b q)).map (·.map String.fromUTF8!)}"
