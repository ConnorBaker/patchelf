import CachePublication
import SourceFile
open Patchelf.Elf ClassView

def main (argv : List String) : IO Unit := do
  let expected :: files := argv | throw (IO.userError "CACHE-ORDINAL FILE...")
  for file in files do
    let b ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse b).mapError reprStr)
    let owner ← IO.ofExcept (ResolutionCache.cacheOwner b pe.elf)
    let v ← IO.ofExcept (view b)
    let notes ← IO.ofExcept (v.runtimeCacheNotes b)
    unless owner.map Prod.fst == expected.toNat? && notes.isEmpty == expected.toNat?.isNone do
      throw (IO.userError "cache directory and/or mapped NOTE classification mismatch")
    IO.println s!"{file} {repr (owner.map Prod.fst)}"
