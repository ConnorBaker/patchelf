import GroupMain
open Patchelf Elf ClassView CLI GroupDispatch
private def runRegression : IO Unit := do
  let some root ← IO.getEnv "MIPS_REGRESSION" | throw (IO.userError "missing fixture folder")
  for name in ["genuine","split","at7","at8"] do
    let file := root++"/"++name
    let raw ← IO.FS.readBinFile file
    let src := raw.set! 7 9
    IO.FS.writeBinFile file src
    for linux in [false,true] do
      for force in [false,true] do
        let code : UInt8 := if linux then 3 else 0
        let text := "/nonexistent"
        let expected := OsAbiCheck.verifiedFile src text.toUTF8 force code
        for order in [false,true] do
          let dest := root++"/result"
          IO.FS.writeBinFile dest "sentinel".toUTF8
          let rc ← _root_.main (command order text (if linux then "Linux" else "SYSV") dest file force)
          let out ← IO.FS.readBinFile dest
          match expected with
          | .ok value =>
            unless rc==0 && out==value.val do throw (IO.userError "accepted source/Main output mismatch")
            IO.println (name,linux,force,order,"accepted",out.size)
          | .error error =>
            unless name=="at7" && rc != 0 && out=="sentinel".toUTF8 do throw (IO.userError ("unexpected source decline: "++error))
            IO.println (name,linux,force,order,"refused",error)
          unless (← IO.FS.readBinFile file)==src do throw (IO.userError "original input changed")
#eval runRegression
