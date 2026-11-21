import Patchelf.Main
def verifyLiteral : IO Unit := do
  let some dir ← IO.getEnv "SOURCE_DIRECTORY" | throw (IO.userError "source directory")
  let some dest ← IO.getEnv "FAMILY_DEST" | throw (IO.userError "destination")
  for name in ["source.elf","200-200-200","208-240-200"] do
    let src := (System.FilePath.mk dir / name).toString
    let bytes ← IO.FS.readBinFile src
    for force in [false,true] do
      for pathFirst in [false,true] do
        let a := ["--set-rpath",""]
        let b := ["--set-os-abi","SYSV"]
        let args := (if force then ["--force-rpath"] else []) ++ (if pathFirst then a++b else b++a) ++ ["--output",dest,src]
        IO.FS.writeBinFile dest "sentinel".toUTF8
        let rc ← _root_.main args
        unless rc==0 && (← IO.FS.readBinFile dest)==bytes do throw (IO.userError s!"failed {args}")
        IO.println s!"{name} {force} {pathFirst} {bytes.size}"
#eval verifyLiteral
