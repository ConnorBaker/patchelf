import NeededCacheChoice

/- The isolated runner reads raw name bytes from files, so every POSIX byte
    representable in an ELF string has a faithful input representation. -/
#eval do
  let path (key : String) : IO System.FilePath := do
    let some value ← IO.getEnv key | throw (IO.userError ("missing " ++ key))
    return ⟨value⟩
  let src ← IO.FS.readBinFile (← path "NEEDED_INPUT")
  let old ← IO.FS.readBinFile (← path "NEEDED_OLD")
  let new ← IO.FS.readBinFile (← path "NEEDED_NEW")
  let out ← IO.ofExcept (Patchelf.Research.NeededPublic.certifiedReplacement src old new)
  IO.FS.writeBinFile (← path "NEEDED_OUTPUT") out.val
