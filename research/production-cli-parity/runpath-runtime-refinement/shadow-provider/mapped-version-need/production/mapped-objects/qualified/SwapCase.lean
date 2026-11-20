import Public136
import ObjectProjection
open VersionWord.Joint Patchelf.Elf.NeededReplacement Patchelf.Research.NeededPublic
def inspectSwap (xs : List String) : IO Unit := do
  for s in xs do
    let src ← IO.FS.readBinFile s
    match qualify src with
    | .error e => IO.println s!"{s}: {e}"
    | .ok _ =>
      let dst ← IO.ofExcept (foreignReplaceWithSpelling src swap 4096)
      IO.println s!"{s}: certified; re-elected={((observedObjects src).toOption == (observedObjects dst).toOption)}"
