import NoteResources
open Patchelf Elf ClassView StoredNeeded CacheRemoval
 def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for name in ["libfoo.so","libc.so.6"] do
      let result := do
        let p ← cacheErasure src
        let dep ← planNeededRemoval src [name.toUTF8] false
        let v ← view src
        let notes ← noteResources src (p.val.words++dep.words) v
        pure notes.val.length
      IO.println s!"{file} {name}: {result}"
