import Patchelf.Elf.ResolutionCache
import Patchelf.CLI.Flags
open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected one ELF input"
  let src ← IO.FS.readBinFile file
  let .ok p := parse src | throw <| IO.userError "parse failed"
  match ResolutionCache.removeWithProgramMap src p.elf with
  | .ok _ => IO.println "removed"
  | .error err => IO.println err
