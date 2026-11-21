import CacheWrite
open Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
def reportCases : IO Unit := do
  let some files ← IO.getEnv "ELF_CASES" | throw <| IO.userError "ELF_CASES missing"
  for path in files.splitOn ":" do
    let src ← IO.FS.readBinFile path
    let text := "$ORIGIN/libs".toUTF8
    for f in [false,true] do
      let result := CacheMode.certified src text "out" f
      if let .ok ⟨ws,_⟩ := result then IO.FS.writeBinFile (path++(if f then ".offer15" else ".offer29")) (emit src ws)
      IO.println (System.FilePath.fileName path,f,repr <| result.map fun x => x.val.length)
#eval reportCases
