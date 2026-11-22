import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO UInt32 := do
  let [original, out, text] := args | return 2
  let src ← IO.FS.readBinFile original
  let candidate ← IO.FS.readBinFile out
  let raw := text.toUTF8
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let sites ← IO.ofExcept (MappedPathSet.pools src s)
  let objects ← IO.ofExcept (MappedPathSet.objectProtection src s)
  let versions ← IO.ofExcept (MappedPathSet.versionResources src s)
  let mut indices : List (Option Nat) := []
  for (r,area) in sites do
    let some rest := setLastString? r.strings 14 none | return 5
    let names := MappedPathSet.roleNames s {r with strings := rest} true
    indices := MappedPathSet.spellingIndex r.pool raw names
      (MappedPathSet.relativeReads area (objects ++ versions)) :: indices
  IO.println s!"{indices.length} roles: {reprStr indices.eraseDups}"
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let reads ← IO.ofExcept (InitialLoadTail.acquire s.view src)
  let result := placeStringTails src e reads candidate >>= checkSoname src s raw
  match result with
  | .error msg => IO.println msg; return 1
  | .ok b => return if b == candidate then 0 else 4
