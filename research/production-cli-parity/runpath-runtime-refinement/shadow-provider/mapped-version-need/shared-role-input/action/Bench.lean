import Patchelf.Elf.NeededSpelling
open Patchelf.Elf.MappedRequirements
open Patchelf.Elf.StoredNeeded

def main (args : List String) : IO Unit := do
  let [source, target, count] := args | throw <| IO.userError "source target repeats"
  let input ← IO.ofExcept (elect (← IO.FS.readBinFile source))
  let files := #[← IO.FS.readBinFile target, ← IO.FS.readBinFile source]
  let pairs : List Names := [("libchoice.so".toUTF8,"other.so".toUTF8)]
  let start ← IO.monoNanosNow
  let mut success := 0
  for i in [:count.toNat!] do
    if (checkElected input files[i%2]! pairs).isOk then success := success + 1
  let elapsed ← IO.monoNanosNow
  IO.println (repr (success,elapsed-start))
