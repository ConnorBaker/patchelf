import UniformFamily
open Patchelf Elf ClassView CLI TypedPlaced
def main (xs : List String) : IO Unit := do
  let [file] := xs | throw (IO.userError "file")
  let original ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse original).mapError reprStr)
  let v ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
  let raw := "$ORIGIN/typed-missing".toUTF8
  IO.println s!"sourceValid={(validateBytes original).isOk} interp={v.interp.isSome} versionNeed={v.verneed.map (·.entries.size)} versym={v.versym.map (·.size)} needed={v.dynamic.map (·.needed.size)}"
  match family? pe.elf v with
  | none => IO.println "anchor declined"
  | some f => IO.println s!"original qualifies both: typedFamily={f.uniform?.isSome} originalMiss={(v.dynstr.findOffsetOf raw).isNone}"
  let some s ← IO.ofExcept (pathNameSource original) | return
  let t := layout {forceRpath:=true} pe.elf s v raw
  IO.println s!"originalContainsPath={v.dynamic.any (fun d => d.rpath.isSome || d.runpath.isSome)} typedLayoutValid={decide t.IsValid}"
