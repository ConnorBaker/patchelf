import Source
import PhysicalSource
open CacheRetry
#eval do
  let src ← IO.FS.readBinFile "cached"
  for n in ["libbar.so".toUTF8,"libfoo.so".toUTF8,(← IO.FS.readBinFile "found.req"),(← IO.FS.readBinFile "missing.req")] do
    match physical src n with
    | .error e => IO.println ("physical refused",e)
    | .ok p => IO.println ("source-only physical", p.cache.val.cells.length,p.dep.length)
    match checked src n with
    | .error e => IO.println ("public refused",e)
    | .ok out => IO.println ("ordinary equation",(← IO.FS.readBinFile (if n == "libfoo.so".toUTF8 then "new/changed" else "new/readd")) == out.val)
