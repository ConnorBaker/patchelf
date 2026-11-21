import UsefulAdd
open AcceptedAdd
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "client"
  let result ← IO.ofExcept (fromOriginal src "libfoo.so".toUTF8)
  unless (← IO.FS.readBinFile "selected") == result.val do throw (IO.userError "unexpected publication")
  IO.println s!"source-qualified exact output {result.val.size}"
