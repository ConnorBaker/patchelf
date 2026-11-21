import GroupFile
open Patchelf.Elf

def verifyGroupedFiles : IO Unit := do
  let some sources ← IO.getEnv "GROUPED_INPUTS" | throw (IO.userError "missing GROUPED_INPUTS")
  let some dest ← IO.getEnv "GROUPED_OUTPUTS" | throw (IO.userError "missing GROUPED_OUTPUTS")
  IO.FS.createDirAll dest
  for name in ["split","at7","at8"] do
    let src := (← IO.FS.readBinFile (System.FilePath.mk sources / name)).set! 7 9
    for code in ([0,3] : List UInt8) do
      for force in [false,true] do
        let key := s!"{name}-{code}-{force}"
        match OsAbiCheck.verifiedFile src "/nonexistent".toUTF8 force code with
        | .error reason => IO.println s!"{key} refused {reason}"
        | .ok result =>
          IO.FS.writeBinFile (System.FilePath.mk dest / key) result.val
          IO.println s!"{key} ok {result.val.size}"

#eval verifyGroupedFiles
