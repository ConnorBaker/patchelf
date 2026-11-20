import Patchelf.Elf.NeededSpelling
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let [source,other] := args | throw (IO.userError "source and counterexample")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile other
  let some a ← IO.ofExcept (MappedRequirements.elect src) | throw (IO.userError "missing source")
  let some b ← IO.ofExcept (MappedRequirements.elect dst) | throw (IO.userError "missing alias")
  let expected ← IO.ofExcept (roleNotes src)
  let actual ← IO.ofExcept (roleNotes dst)
  let names := a.meaning [] == b.meaning []
  let cache := match (noRuntimeCache dst.size).run dst with | .error e => e | .ok _ => "accepted"
  IO.println (repr (names,expected == actual,(NeededReplacement.retainForeignOperands src dst).isOk,
    ((noRuntimeCache src.size).run src).isOk,cache))
