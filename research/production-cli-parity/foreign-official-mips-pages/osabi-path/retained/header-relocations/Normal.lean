import Patchelf.Main
open Patchelf Elf ClassView

#eval show IO Unit from do
  let some files ← IO.getEnv "RELOCATION_CASES" | throw (IO.userError "missing inputs")
  let some tmp ← IO.getEnv "RELOCATION_DIR" | throw (IO.userError "missing output directory")
  for name in files.splitOn ":" do
    let src := (← IO.FS.readBinFile name).set! 7 9
    let input := tmp++"/normal-input"
    let dst := tmp++"/normal-output"
    IO.FS.writeBinFile input src
    for force in [false,true] do
      IO.FS.writeBinFile dst "sentinel".toUTF8
      let status ← _root_.main ((if force then ["--force-rpath"] else []) ++
        ["--output",dst,"--set-os-abi","linux","--set-rpath","/nonexistent",input])
      let out ← IO.FS.readBinFile dst
      IO.println s!"{System.FilePath.fileName name} force={force} status={status} size={out.size} sentinel={out=="sentinel".toUTF8}"
