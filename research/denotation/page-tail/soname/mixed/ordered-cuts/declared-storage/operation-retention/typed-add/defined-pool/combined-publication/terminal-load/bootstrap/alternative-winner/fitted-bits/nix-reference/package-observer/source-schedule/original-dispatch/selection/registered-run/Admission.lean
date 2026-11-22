import WindowPolicy
open Patchelf Elf ClassView CLI

def main (argv : List String) : IO Unit := do
  let [file, destination, text, key, va, mask] := argv | throw (IO.userError "six arguments required")
  let input ← IO.FS.readBinFile file
  let output ← IO.FS.readBinFile destination
  let address := va.toNat!
  let bits := mask.toNat!.toUInt8
  let registered := SourceWindow.observers address bits key.toUTF8
  let opts : Options := { outputPath := some destination, consumers := registered }
  let a : FlagArgs := { values := [("--set-rpath", .inr text.toUTF8), ("--output", .inl destination)],
                        files := #[file] }
  let candidate := admittedStored? a opts input (windowChoice address bits key.toUTF8)
  let fresh := checkFileContext opts input output
  IO.println (reprStr (candidate.isSome, candidate.any (fun r => r.val.1 == output), fresh))
