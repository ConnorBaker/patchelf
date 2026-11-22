import Registered
import StagedStorage
import CutValidity
open Patchelf Elf Encoder CLI ClassView MappedPathSet OriginalField PoolSource
def stage (src raw : ByteArray) := do
  let ⟨c,_⟩ ← withCut src raw (P:=fun t=>PLift t.IsValid) (CutValidity.source src raw)
  let ⟨m,_⟩ ← DynamicStorage.staged src c.roles c.original c.image c.storageIndex c.reads
  return (c.cut,m.combinedWords.length,m.clean.size)
def main (files : List String) : IO Unit := do
  for f in files do
    IO.println s!"{f}: {repr (stage (← IO.FS.readBinFile f) "$ORIGIN/../lib/long-directory-name".toUTF8)}"
