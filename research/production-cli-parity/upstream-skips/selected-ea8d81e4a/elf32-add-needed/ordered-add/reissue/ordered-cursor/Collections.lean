import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["short","blocked","equal","empty","invalid","different"] do
    let src ← IO.FS.readBinFile n
    let cursor := dependencyCursor src
    IO.println s!"{n} original read {repr (cursor.map fun q => (dependencyReadings src q).map (List.map (List.map String.fromUTF8?)))}"
    let dest := n++"-foo"
    IO.FS.writeFile dest "SENTINEL"
    let rc ← _root_.main ["--remove-needed","libfoo.so","--output",dest,n]
    IO.println s!"{n} exit {rc}"
