import Compare
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file, reps, variant] := args | throw <| IO.userError "file reps variant"
  let bs ← IO.FS.readBinFile file
  let n := reps.toNat!.max 1
  let run := if variant == "old" then ElfFile.Previous.validateBytesAtPools else validateBytesAtPools
  let start ← IO.monoNanosNow
  let mut passed := 0
  for i in [:n] do
    if (run bs 6 (if i % 7 == 6 then 5 else 6)).isOk then passed := passed + 1
  IO.println s!"{file} {n} {variant} {passed} {(← IO.monoNanosNow) - start}"
