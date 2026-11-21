import FittingPublic
open Patchelf.Elf ClassView StoredNeeded MipsStationary
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let req := if file.endsWith "aux-both" then "ZxGLIBC_2.34".toUTF8 else "ZZZlibc.so.6".toUTF8
    match qualify src req 4096 with
    | .error why => IO.println s!"{System.FilePath.fileName file}: refused {why}"
    | .ok p =>
      let out := emit src [(p.slot,p.patch)]
      IO.println s!"{System.FilePath.fileName file}: rights {p.reads.length}, changed {out != src}, normal {((setClassPath src req true none 4096 false).toOption == some out)}, retained {p.reads.all (fun r => r.bytes out == r.bytes src)}"
