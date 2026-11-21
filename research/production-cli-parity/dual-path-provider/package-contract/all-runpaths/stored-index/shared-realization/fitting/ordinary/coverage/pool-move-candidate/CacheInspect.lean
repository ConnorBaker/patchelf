import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
 def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view b)
    let parsed ← IO.ofExcept ((parse b).mapError CLI.parseErrorMessage)
    let owner := ResolutionCache.cacheOwner b parsed.elf
    IO.println s!"{file}: cacheOwner={repr (owner.map (fun o => o.map (fun (i,n) => (i,n.isSome))))} runtimeNotes={repr ((v.runtimeCacheNotes b).map List.length)} sourceAbsence={((StoredNeeded.noRuntimeCache b.size).run b).isOk}"
