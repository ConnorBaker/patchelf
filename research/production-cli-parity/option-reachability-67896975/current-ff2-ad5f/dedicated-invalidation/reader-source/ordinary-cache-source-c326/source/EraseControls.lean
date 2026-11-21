import EraseAfterSource
open Patchelf Elf ClassView StoredNeeded CacheRemoval
 def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for name in ["libfoo.so","libc.so.6"] do
      let result := do
        let proof ← erasureSource src [name.toUTF8]
        let actual ← eraseDedicatedCacheAfter src (emit src proof.dependency.words)
        pure (actual==proof.cache.val.output (emit src proof.dependency.words))
      IO.println s!"{file} {name}: {result}"
