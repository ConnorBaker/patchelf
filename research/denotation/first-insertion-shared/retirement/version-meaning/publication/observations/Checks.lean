import Correspondence
open Editor Header VersionObservation

private def expect (file : String) (name ver : String) : IO Unit := do
  let b ← IO.FS.readBinFile file
  let (nm,version,hash,value) ← IO.ofExcept (observe b name.toUTF8)
  unless nm == name.toUTF8 && version == ver.toUTF8 do throw (IO.userError "wrong binding")
  IO.println s!"{file} {name} {ver} {hash} {value}"

private def checks : IO Unit := do
  let sym := "exported_api".toUTF8
  let bytes ← IO.FS.readBinFile "version-one"
  let patch : Writes := [(982,ByteArray.mk #[3])]
  let (nm,version,_,_) ← IO.ofExcept (observeAt (View.schedule bytes patch) sym)
  unless nm == sym && version == "MYAPP_2.0".toUTF8 && (preserved bytes bytes patch sym).isNone do
    throw (IO.userError "version reassignment escaped retention")
  unless (preserved bytes bytes (patch ++ [(982,ByteArray.mk #[2])]) sym).isSome do
    throw (IO.userError "restored association refused")
  for f in ["vexe-lld","version-one","version-two"] do
    expect f "exported_api" (if f == "version-two" then "MYAPP_2.0" else "MYAPP_1.0")
  for f in ["renamed-original","renamed-callback","callback-before-rename"] do
    expect f "portable_package_api" "MYAPP_1.0"
    let b ← IO.FS.readBinFile f
    unless (observe b sym).isOk == false do throw (IO.userError "old symbol still offered")

#eval checks
#print axioms VersionObservation.observe_historical
