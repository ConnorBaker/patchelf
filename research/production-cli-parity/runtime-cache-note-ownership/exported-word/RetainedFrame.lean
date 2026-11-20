import Patchelf.CLI.Flags
open Patchelf.Elf ClassView
def main (argv : List String) : IO Unit := do
  let first :: rest := argv | throw (IO.userError "original and candidate paths required")
  let original ← IO.FS.readBinFile first
  let frame ← IO.ofExcept (retainedNotes original)
  for f in rest do
    let b ← IO.FS.readBinFile f
    let v ← IO.ofExcept (view b)
    let rs ← IO.ofExcept (v.runtimeCacheNotes b)
    let pe ← IO.ofExcept ((parse b).mapError reprStr)
    let owner ← IO.ofExcept (ResolutionCache.cacheOwner b pe.elf)
    let vs ← IO.ofExcept (retainedNotes b)
    IO.println (repr (f,(validateBytes b).isOk,rs.length,owner.isSome,vs.map List.length,checkRetainedNotes frame b))
