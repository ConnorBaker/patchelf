import WheelDirectory
open Editor Header
#eval show IO Unit from do
  let path := (← IO.getEnv "CASES_DIR").get! ++ "/default-fresh/original.so"
  let src ← IO.FS.readBinFile path
  let byte := src.extract 7 8
  unless byte == ByteArray.mk #[0] do throw <| IO.userError "expected SYSV OS ABI"
  let same : Writes := [(7,byte)]
  let restore : Writes := [(7,ByteArray.mk #[3]),(7,byte)]
  unless emit src same == src && emit src restore == src &&
      (Wheel.predicted src same).isSome && (Wheel.predicted src restore).isNone do
    throw <| IO.userError "header assignment license"
  IO.println "identical ELF and fresh geometry; same byte accepted, changed-and-restored OS ABI refused"
