import CachedActions
import DropOriginal
open Patchelf Patchelf.Elf ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file, req] := args | throw (IO.userError "FILE REQUEST")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile req
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let body := (FileTrailer.split src pe.elf).body
  IO.println s!"full={src.size} body={body.size} dropOriginal={(dropOriginal src pe).isSome} actions={(actionFacts body text pe "output" #[file]).isSome}"
