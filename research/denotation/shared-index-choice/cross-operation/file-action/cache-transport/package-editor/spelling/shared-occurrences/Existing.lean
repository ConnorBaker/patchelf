import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "source"
  let src ← IO.FS.readBinFile file
  let old ← IO.ofExcept <| packageObjectReads src [(25,47),(25,50)]
  let (((f,sites),_),_) ← IO.ofExcept <| (selectWith (fun s _ _ => s) src.size).run src
  for s in sites do
    let val ← IO.ofExcept <| decode f s (s.word.bytes src)
    let w := action [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)] val
    if w != val then IO.println s!"{s.word.pos} {s.choose w.2 (permits src old.frame f s)}"
