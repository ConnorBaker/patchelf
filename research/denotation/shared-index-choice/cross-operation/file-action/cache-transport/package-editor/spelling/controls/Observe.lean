import Patchelf.CLI.Flags
import Patchelf.Elf.PathVersionNeeds

open Patchelf Elf ClassView

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw <| IO.userError "SOURCE RESULT"
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile dst
  let parsed ← IO.ofExcept ((parse a).mapError (fun e => reprStr e))
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let some req ← IO.ofExcept (NeededReplacement.request a parsed.elf pairs)
    | throw <| IO.userError "missing replacement"
  let accepted := (req.check b).isOk
  let ids := [(25,47),(25,50)]
  let objects ← IO.ofExcept (packageObjectReads a ids)
  discard <| IO.ofExcept (objects.reopen a b ids)
  let some old ← IO.ofExcept (pathNameSource a) | throw <| IO.userError "missing source roles"
  let some new ← IO.ofExcept (pathNameSource b) | throw <| IO.userError "missing result roles"
  let verA ← IO.ofExcept (PathVersionNeeds.atSource a old)
  let verB ← IO.ofExcept (PathVersionNeeds.atSource b new)
  IO.println [old.meaning.symbols.1 == new.meaning.symbols.1,old.meaning.symbols.2 == new.meaning.symbols.2,
    verA.1 == verB.1,verA.2 == verB.2,(validateBytes a).isOk,(validateBytes b).isOk,accepted]
