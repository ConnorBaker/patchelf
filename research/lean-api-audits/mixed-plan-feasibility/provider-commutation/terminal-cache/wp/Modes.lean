import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded NeededReplacement
def main : IO Unit := do
  let src ← IO.FS.readBinFile "original"
  let before ← IO.ofExcept (providerRows src (← IO.ofExcept (view src)))
  for (label,old,name) in [("identity","libchoice.so".toUTF8,"libchoice.so".toUTF8),
      ("missing","missing.so".toUTF8,"else.so".toUTF8),
      ("alter","libchoice.so".toUTF8,"other.so".toUTF8),
      ("counted","libchoice.so".toUTF8,⟨#[97,0,98]⟩)] do
    let ps := [(old,name)]
    let a : FlagArgs := {replacements:=ps, values:=[("--output",.inl "mode-out")]}
    IO.FS.writeBinFile "mode-out" "sentinel".toUTF8
    let status ← try flagFile a {outputPath:=some "mode-out"} "original"; pure "ok" catch e => pure (toString e)
    let out ← IO.FS.readBinFile "mode-out"
    let raw := view out >>= providerRows out
    IO.println s!"{label}: {status}; identity={out==src}; oracle={raw.toOption == some (before.map (renameProviderRefs ps))}; sentinel={out=="sentinel".toUTF8}"
