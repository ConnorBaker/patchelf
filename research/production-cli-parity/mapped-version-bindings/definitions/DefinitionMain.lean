import Patchelf.Elf.MappedDefinitions
open Patchelf.Elf

def main (args : List String) : IO UInt32 := do
  let [mode, source, target] := args | throw (IO.userError "mode source target")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile target
  let result := if mode == "repair" then MappedDefinitions.repair src dst
    else MappedDefinitions.check src dst |>.map (fun _ => dst)
  match result with
  | .ok _ => IO.println "accepted"; return 0
  | .error e => IO.eprintln e; return 1
