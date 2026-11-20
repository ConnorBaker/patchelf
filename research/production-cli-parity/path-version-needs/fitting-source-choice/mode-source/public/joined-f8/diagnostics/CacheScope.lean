import ForceActionSource
open Patchelf.Elf Patchelf.Research.FreshPath
def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let p ← IO.ofExcept ((parse src).mapError reprStr)
    IO.println (repr (f,(ResolutionCache.cacheOwner src p.elf).map (·.isNone),
      (changedAction src "$ORIGIN/providers".toUTF8 p).map (fun _ => true)))
