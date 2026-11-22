import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  let b ← IO.FS.readBinFile file
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8),("--output",.inl dest)],files := #[file]}
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some (.perRole s arg named) := addPathRequest? a b e | return 3
  let p ← IO.ofExcept (prepare b s 29 (keepInPlace:=true))
  IO.println s!"fixed={p.fixed.length}, reads={p.reads.length}, sites={p.sites.size}"
  let ready := storedRoleAppend a {outputPath:=some ⟨dest⟩} b e s arg named
  IO.println s!"ready={repr (ready.map ByteArray.size)}"
  return ← runFlags ["--add-rpath","x","--output",dest,file]
