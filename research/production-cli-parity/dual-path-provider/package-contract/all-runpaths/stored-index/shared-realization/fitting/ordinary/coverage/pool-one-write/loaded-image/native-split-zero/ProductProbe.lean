import Patchelf.Elf.MappedPathSet

open Patchelf Elf ClassView

def main (args : List String) : IO Unit := do
  let [file,address,length] := args | throw (IO.userError "file address length")
  let bytes ← IO.FS.readBinFile file
  let some addr := address.toNat? | throw (IO.userError "address")
  let some len := length.toNat? | throw (IO.userError "length")
  let some source ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "no path roles")
  let area : Span := ⟨addr,len⟩
  for (page,roles) in source.worlds do
    for role in roles do
      let u := zeroFillCovers role.layers area
      match objectPayload source.view bytes role.layers area with
      | .error reason => IO.println s!"{page} zeroFillCovers={u} objectPayload error: {reason}"
      | .ok v => IO.println s!"{page} zeroFillCovers={u} objectPayload ok: {v.1} zero={v.2.isNone}"
  match MappedPathSet.initialObjects bytes with
  | .error reason => IO.println s!"initialObjects error: {reason}"
  | .ok _ => IO.println "initialObjects ok"
