import Patchelf.CLI.Flags
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "SOURCE DEST")
  let src ← IO.FS.readBinFile file
  let parsed ← IO.ofExcept ((parse src).mapError (fun e => (ValidateFailure.parseFailed e).message))
  let (out,_) ← IO.ofExcept (ResolutionCache.removeWithProgramMap src parsed.elf)
  IO.FS.writeBinFile dest out
