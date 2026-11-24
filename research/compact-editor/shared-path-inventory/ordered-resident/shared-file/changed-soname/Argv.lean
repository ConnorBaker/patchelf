import SonameFile
open Editor in
#eval show IO Unit from do
  let some root ← IO.getEnv "CONTROLS" | throw (IO.userError "controls required")
  let src ← IO.FS.readBinFile (root ++ "/dynamic/raw-original.so")
  let dst ← IO.FS.readBinFile (root ++ "/dynamic/argv.so")
  let some result := OrderedNames.sonameFile src "libanswer.so" | throw (IO.userError "literal refused")
  let original := (ByteArray.empty.push 255) ++ "hared.so".toUTF8
  unless result.val.2 == some original && Header.emit src result.val.1 == dst do
    throw (IO.userError "original print or final file differs")
  unless (OrderedNames.sonameFile src "@operand").isNone do throw (IO.userError "nonliteral qualified")
