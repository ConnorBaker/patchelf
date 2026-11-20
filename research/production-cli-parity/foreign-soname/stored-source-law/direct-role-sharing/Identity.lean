import StoredSonameIdentity
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [file,name] := args | throw (IO.userError "expected file and requested name")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let rows ← IO.ofExcept (v.stringRoles src)
  let t := name.toUTF8
  unless v.objType == 3 && (StringTable.mk (t.push 0)).lookup 0 == some t &&
    rows.all (fun row => sonameMeaning row == some t) do throw (IO.userError "identity source refused")
  let out ← IO.ofExcept (setClassSoname src t 4096 false)
  unless out == src do throw (IO.userError "identity bytes differ")
  IO.println s!"qualified identity with {rows.length} roles, {src.size} unchanged bytes"
