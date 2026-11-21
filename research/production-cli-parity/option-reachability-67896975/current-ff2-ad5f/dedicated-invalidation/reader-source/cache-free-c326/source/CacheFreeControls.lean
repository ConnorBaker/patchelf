import CacheFreeSource
open Patchelf Elf ClassView StoredNeeded CacheRemoval
 def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for name in ["libfoo.so","libc.so.6"] do
      let result := do
        let p ← cacheErasure src
        let dep ← planNeededRemoval src [name.toUTF8] false
        let v ← view src
        let ⟨_⟩ ← cacheFree src (p.val.words++dep.words) v
        let out := emit src (p.val.words++dep.words)
        let actual := (noRuntimeCache out.size).run out
        pure actual.isOk
      IO.println s!"{file} {name}: {result}"
