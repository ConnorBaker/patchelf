import Canonical
open Patchelf Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [file,text,dest] := args | throw (IO.userError "source request dest")
  let src ← IO.FS.readBinFile file
  match parse src with
  | .error err => IO.println s!"parse error {reprStr err}"
  | .ok pe =>
    let opts : Options := {forceRpath := true}
    match CanonicalFitting.fromBytes opts src text.toUTF8 with
    | .error err => IO.println s!"declined {err}"
    | .ok certified =>
      match replaceMultiplePathsBytes opts src pe.elf text.toUTF8 with
      | .ok (.bytes out) =>
        unless certified.val.2 == out do throw (IO.userError "direct computation differs")
        IO.FS.writeBinFile dest out
        IO.println s!"source-certified and directly evaluated bytes {out.size}"
      | _ => throw (IO.userError "direct computation failed")
