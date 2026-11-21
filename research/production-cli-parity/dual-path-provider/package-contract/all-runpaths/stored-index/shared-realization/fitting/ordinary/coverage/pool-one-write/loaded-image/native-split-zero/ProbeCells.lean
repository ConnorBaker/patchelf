import ZeroCells
import Patchelf.Elf.MappedPathSet

open Patchelf Elf ClassView

def main (args : List String) : IO Unit := do
  let [file,address,length] := args | throw (IO.userError "file address length")
  let bytes ← IO.FS.readBinFile file
  let some source ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "no path roles")
  let area : Span := ⟨address.toNat!,length.toNat!⟩
  for (page,roles) in source.worlds do
    for role in roles do
      let u := ZeroCells.uniform role.layers area
      match ZeroCells.payload source.view bytes role.layers area with
      | .error reason => IO.println s!"{page} uniform={u} payload error: {reason}"
      | .ok v => IO.println s!"{page} uniform={u} payload ok: {v.1} zero={v.2.isNone}"
