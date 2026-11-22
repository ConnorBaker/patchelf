import Patchelf.CLI.PathOccurrences
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [filename] := args | throw (IO.userError "SOURCE")
  let src ← IO.FS.readBinFile filename
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let out ← IO.ofExcept (MappedPathSet.shortened src s "$ORIGIN/new".toUTF8 false)
  let other := PathVersionPlacement.repair src s out (fun _ => .ok (37 : Nat))
  let fail := PathVersionPlacement.repair src s out (fun _ => (.error "private callback diagnostic" : Except String Nat))
  match other,fail with
  | .ok 37,.error "no compatible version placement" => IO.println "callback 37; rejected candidate continues search"
  | _,_ => throw (IO.userError "wrong opaque value or diagnostic")
