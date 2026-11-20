import Patchelf.Elf.ResolutionCache
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let .ok pe := parse src | throw (IO.userError "malformed test input")
    match ResolutionCache.removeWithProgramMap src pe.elf with
    | .error why => IO.println s!"{name}: {why}"
    | .ok (out,_) =>
      IO.FS.writeBinFile (name++".clean") out
      IO.println s!"{name}: emitted"
