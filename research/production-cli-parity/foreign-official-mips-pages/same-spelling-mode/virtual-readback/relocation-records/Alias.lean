import ModeRelocs
open Patchelf Elf ClassView StoredNeeded
def trialAlias (src : ByteArray) (tag : Nat) := do
  let s ← ModeWitness.acquire src "/nonexistent".toUTF8 tag
  let c ← ModeVirtual.capture s
  let q := ModeRelocations.source s c
  let out := emit src s.ws
  return (q.toOption.isSome, retainRuntimeRelocations src out,
    (mipsPathMode s.v src "/nonexistent".toUTF8 tag).map fun (b : ByteArray) => b.size)
def aliases : IO Unit := do
  let paths ← IO.getEnv "MODE_RELOC_FILES"
  for p in paths.get!.splitOn ":" do
    let b ← IO.FS.readBinFile (System.FilePath.mk p)
    for tag in [15,29] do
      IO.println s!"{(System.FilePath.mk p).fileName} {tag} {repr (trialAlias b tag)}"
#eval aliases
