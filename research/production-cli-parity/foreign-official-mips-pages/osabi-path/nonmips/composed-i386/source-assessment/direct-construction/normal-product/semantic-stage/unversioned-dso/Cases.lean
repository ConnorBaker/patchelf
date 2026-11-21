import Qualified
open Patchelf Elf ClassView I386Construction
private def status (r : Except String α) := match r with
  | .ok _ => "ok"
  | .error e => e
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original")
  let b ← IO.FS.readBinFile file
  for raw in [".","$ORIGIN/libs"] do
    for c in ([0,3] : List UInt8) do
      let h := header b c
      let stage ← IO.ofExcept h
      for force in [false,true] do
        let t := raw.toUTF8
        let tag := if force then 15 else 29
        IO.println (raw,c,force,status h,status (PoolAppend.original stage.staged t),
          status (PoolAppend.Direct.prepare stage.staged t tag 4096),status (qualified b t force c))
