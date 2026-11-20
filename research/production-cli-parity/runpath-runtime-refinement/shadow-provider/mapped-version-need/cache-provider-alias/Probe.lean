import Patchelf.Elf.NeededSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
def report (key : String) (out : Except String ByteArray) : IO Unit := do
  match out with
  | .error e => IO.println s!"{key} error {e}"
  | .ok bs => IO.println s!"{key} ok cache={repr (((noRuntimeCache bs.size).run bs).map fun _ => ())}"
def main (files : List String) : IO Unit := do
  for path in files do
    IO.println path
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    IO.println s!"allowed {MappedVersym.pointerAllowed v [52] ⟨21924,4⟩}"
    let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8)]
    report "source" (.ok src)
    let some elected ← IO.ofExcept (MappedRequirements.elect src) | throw (IO.userError "no source")
    report "stored" (foreignStored src pairs)
    report "stored.finish" ((foreignStored src pairs).bind fun mid => finishWith src mid (some elected) pairs)
    report "fitting.finish" ((replaceSlot src "other.so".toUTF8 false 4096 (some "libchoice.so".toUTF8)).bind fun mid => finishWith src mid (some elected) pairs)
    report "early" (foreignReplace src pairs 4096)
    report "sparse" (StoredNeeded.interpret src >>= replaceStoredOccurrences src pairs elected)
    report "normal" (foreignReplaceWithSpelling src pairs 4096)
