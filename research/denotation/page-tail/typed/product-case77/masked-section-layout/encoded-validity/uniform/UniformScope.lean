import UniformFamily
open Patchelf Elf ClassView MappedPathSet CLI TypedPlaced
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "original file")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source observation")
  let v ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
  let some f := family? pe.elf v | throw (IO.userError "invalid representative")
  let some ⟨all⟩ := f.uniform? | throw (IO.userError "original outside universal family")
  for n in [34,68,255,256,257] do
    let text := (if n=34 then "$ORIGIN/../lib/long-directory-name" else "$ORIGIN/" ++ String.ofList (List.replicate (n-8) 'x')).toUTF8
    let cfg : Options := {forceRpath:=true}
    if h : v.dynstr.findOffsetOf text=none then
      have _ := all cfg s text h
      let out ← IO.ofExcept (separateOrdinaryPool cfg src pe.elf text)
      IO.println s!"{n} {out.size} {(validateBytes out).isOk}"
    else throw (IO.userError "original already contains spelling")
