import EarlierWitness
open Patchelf.Elf.NeededReplacement
def main (args : List String) : IO Unit := do
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8),("other.so".toUTF8,"libchoice.so".toUTF8)]
  for f in args do
    let src ← IO.FS.readBinFile f
    match earlierAbsent src pairs with
    | .ok ⟨allPages⟩ =>
      let _on4096 := allPages 4096
      IO.println s!"{f}: certified earlier refusal for every page size"
    | .error e => IO.println s!"{f}: {e}"
