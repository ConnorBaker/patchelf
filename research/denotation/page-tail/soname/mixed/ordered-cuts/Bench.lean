import Patchelf.CLI.Flags
open Patchelf Elf CLI

def main (args : List String) : IO Unit := do
  let passes :: paths := args | throw (IO.userError "iterations, source paths")
  let count := passes.toNat?.getD 1
  for path in paths do
    let start ← IO.monoMsNow
    let mut accepted := 0
    let mut size := 0
    for _ in [:count] do
      let src ← IO.FS.readBinFile path
      let e ← IO.ofExcept ((parse src).mapError reprStr)
      match separateOrdinaryPool {} src e.elf "$ORIGIN/../lib/long-directory-name".toUTF8 false with
      | .ok out => accepted := accepted+1; size := out.size
      | .error _ => pure ()
    IO.println s!"{path} {accepted} {size} {(← IO.monoMsNow)-start}"
