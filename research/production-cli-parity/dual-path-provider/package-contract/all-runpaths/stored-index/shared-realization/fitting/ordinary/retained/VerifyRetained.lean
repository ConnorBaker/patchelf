import OrdinaryRetained

open Patchelf Patchelf.Elf Patchelf.CLI CanonicalFitting
def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "source request destination")
  let src ← IO.FS.readBinFile file
  let text := request.toUTF8
  let .ok parsed := parse src | throw (IO.userError "original parse")
  let opts : Options := {forceRpath := true}
  let .ok sel := select opts src text parsed.elf | throw (IO.userError "ordinary canonical selector")
  match OrdinaryRetained.selected sel.val src text with
  | .error e => throw (IO.userError s!"retained original qualification: {e}")
  | .ok _ => IO.FS.writeBinFile dest (sel.val.image opts src text)
