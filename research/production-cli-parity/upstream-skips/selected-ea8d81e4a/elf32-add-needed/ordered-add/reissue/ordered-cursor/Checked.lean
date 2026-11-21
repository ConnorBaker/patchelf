import Publication
open CompiledDependencies
#eval show IO Unit from do
  for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2","equal","different","short"] do
    let src ← IO.FS.readBinFile n
    let result ← IO.ofExcept (fromChecks src "libfoo.so".toUTF8)
    unless result.val == (← IO.FS.readBinFile (n++"-foo")) do throw (IO.userError n)
    IO.println s!"{n} checked winner + normal file, {result.val.size}"
