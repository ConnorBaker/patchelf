import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd CLI
#eval show IO Unit from do
  for file in ["different","different-meaning","longer-section","longer-program","readonly","spare"] do
    let src ← IO.FS.readBinFile file
    let a := sourceAnchor src
    let name := "libfoo.so".toUTF8
    let prior := addDynamicNeededBytes src [name] 4096 false
    let combined := addForeign src src [name] 4096 false true
    let expected := (prior.toOption <|> (addBeforeDynamic src name 4096).toOption)
    IO.println s!"{file} enrolled={a.isSome} previous={prior.isOk} selected={combined.isOk} sameValueAsUnregistered={combined.toOption==expected}"
