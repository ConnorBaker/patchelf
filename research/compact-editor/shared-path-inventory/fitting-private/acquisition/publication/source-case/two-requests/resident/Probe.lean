import Case
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "installed/stripped.so"
  unless (Resident.certificate src "prefix-libvalue.so" "libvalue.so").isSome do
    throw (IO.userError "declined stripped original")
  IO.println "stripped version-index neighbor qualifies"
