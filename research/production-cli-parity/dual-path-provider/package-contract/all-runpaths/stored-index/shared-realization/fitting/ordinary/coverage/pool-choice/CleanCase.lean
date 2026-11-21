import Cleanup
import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [a,b,d,hold] := args | throw (IO.userError "source moved dest holding original offset or zero")
  let src ← IO.FS.readBinFile a
  let mid ← IO.FS.readBinFile b
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original")
  let n := hold.toNat?.getD 0
  let extra : List Span := if n == 0 then [] else [⟨n,1⟩]
  let out ← IO.ofExcept (cleanupTrial src source mid extra true)
  let w := "$ORIGIN/../lib".toUTF8
  let _ ← IO.ofExcept (check src source w true out)
  IO.FS.writeBinFile d out
