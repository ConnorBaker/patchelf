import FirstCandidate
open Patchelf Elf CLI ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [file,txt] := args | throw <| IO.userError "file path"
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "no roles"
  let raw := txt.toUTF8
  let result := replaceMultiplePathsBytes {forceRpath:=true} src pe.elf raw
  let showCandidate := fun (out : ByteArray) => ((check src s raw true out).isOk,(validateBytes out).isOk)
  IO.println s!"{file}/{txt} identity={(check src s raw true src).isOk} skip={!supported s || !bounded s} fitted={repr (result.toOption.bind fun | .bytes b => some (showCandidate b) | _ => none)}"
  if txt == "$ORIGIN/." then
    let ordinary := do
      let .bytes b ← result.mapError reprStr | throw "missing ordinary bytes"
      return b
    let compact ← IO.ofExcept (chooseSet src (some s) raw true ordinary)
    unless (check src s raw true compact).isOk && (validateBytes compact).isOk &&
        !(PathOccurrences.check src s raw true compact).isOk do
      throw (IO.userError "expected a certified compact result differing in occurrences")
    IO.println s!"compact={compact.size}, stored={(storedMode? src raw pe.elf true).isSome}"
