import Patchelf.CLI.Flags
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [srcPath,out] := args | throw (IO.userError "source dest")
  let src ← IO.FS.readBinFile srcPath
  let w := "$ORIGIN/../lib".toUTF8
  let .ok (some s) := pathNameSource src | throw (IO.userError "original")
  let moved ← IO.ofExcept (MappedPathSet.moveRawPool src s w true)
  IO.FS.writeBinFile out moved
  for (label,result) in [("check",MappedPathSet.check src s w true moved),("finish",MappedPathSet.finish src s w true moved)] do
    match result with
    | .error e => IO.println (label++": "++e)
    | .ok b => IO.FS.writeBinFile (out++"."++label) b; IO.println (label++" OK")
