import MixedPackage
open Patchelf.Elf ClassView VersionWord.Joint
#eval show IO Unit from do
  let src ← IO.FS.readBinFile ((← IO.getEnv "MIXED_SOURCE").getD "")
  let edited ← IO.FS.readBinFile ((← IO.getEnv "MIXED_EDITED").getD "")
  for dst in ["VER_2","choice"] do
    match coveredWorld src "libchoice.so".toUTF8 dst.toUTF8 4096 with
    | .ok _ => IO.println s!"{dst}: original-source priority theorem accepted"
    | .error e => throw (IO.userError e)
  match Mixed.package src with
  | .ok _ => IO.println "Original: qualified normal combined command and both provider actions"
  | .error e => throw (IO.userError e)
  match Mixed.package edited with
  | .ok _ => throw (IO.userError "already-replaced input unexpectedly qualified as an effective rename")
  | .error why => IO.println s!"Already-replaced input outside effective single-rename profile: {why}"
