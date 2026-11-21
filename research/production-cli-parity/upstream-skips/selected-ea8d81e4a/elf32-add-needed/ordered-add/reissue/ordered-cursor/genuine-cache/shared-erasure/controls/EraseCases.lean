import EraseI386
#eval do
  let b ← IO.FS.readBinFile "../cached"
  for name in ["libbar.so".toUTF8,"libfoo.so".toUTF8,(← IO.FS.readBinFile "../found.req")] do
    match CacheRetry.erasure b name with
    | .ok x => IO.println ("licensed",x.val.dep.length)
    | .error e => IO.println ("error",e)
