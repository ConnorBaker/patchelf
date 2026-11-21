import Patchelf.Main
open Patchelf Elf ClassView StoredNeeded MappedRequirements NeededReplacement

#eval show IO Unit from do
  for offset in [29,30,31] do
    let file := s!"coherent-{offset}"
    let source ← IO.FS.readBinFile file
    let result ← IO.FS.readBinFile (file++".actual")
    let text := "$ORIGIN/b".toUTF8
    let path := some (29,text)
    let pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
    let staged ← IO.ofExcept (setClassPath source text false none 4096 false)
    IO.FS.writeBinFile (file++".stage") staged
    IO.println s!"{offset} four/original={repr (checkPathStringRoles source result path pairs stringRefTag)} nine/staged={repr (checkPathStringRoles staged result path pairs pathStringTag)} nine/original={repr (checkPathStringRoles source result path pairs pathStringTag)}"
