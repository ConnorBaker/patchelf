import PreparedRoles
import CheckedMove

open Patchelf Elf ClassView MappedPathSet CLI PackageRpath.Publication

private def stamp : Except String α → String
  | .ok _ => "ok"
  | .error e => "error: " ++ e

def main (args : List String) : IO Unit := do
  let [name,mode] := args | throw (IO.userError "source and mode")
  let src ← IO.FS.readBinFile name
  let raw := "$ORIGIN/../lib".toUTF8
  let actual := name ++ ".actual"
  let dest := if mode == "dispatch" then actual else name ++ "." ++ mode ++ ".prepared"
  let a := forceArgs raw dest #[name]
  let opts : Options := {forceRpath := true,outputPath := some ⟨dest⟩}
  if mode == "dispatch" then
    flagFile a opts ⟨name⟩
    return
  if mode == "earlier" then
    let out ← IO.FS.readBinFile actual
    let pe ← ordinaryPathInput a src
    let p := storedMode? src raw pe.elf true
    let earlier ← ordinaryPathBody a opts src true pe
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
    let some target ← IO.ofExcept (pathNameSource earlier) | throw (IO.userError "missing target")
    let first := PathOccurrences.check src s raw true earlier
    let preferred ← preferredPathOutput a opts src
    let parts := FileTrailer.split src pe.elf
    IO.println s!"source body {parts.body.size}/{src.size}, nonzero holes {(parts.holes.filter (FileTrailer.hasData src)).size}, checked mode == preferred {p == some preferred}"
    IO.println s!"stored-mode {p.isSome}; body == preferred {earlier == preferred}; direct check same {(first.toOption == some earlier)}; preferred == actually written {preferred==out}; numeric {(MappedPathSet.policies target == MappedPathSet.policies s)}"
    return
  let bytes ← IO.FS.readBinFile (if mode=="original" then actual else name++"."++mode)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source has no roles")
  let some t ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "target has no roles")
  let wanted := setMeaning s.meaning raw true
  let flags := fun (v : PathNameSource) => v.linked.map fun r => r.rows.filter (·.1==0x6ffffffb)
  IO.println s!"linked-FLAGS_1 {repr (flags s)} -> {repr (flags t)}"
  IO.println s!"normalized request {normalize t.meaning == wanted}, retained numeric policies {policies s == policies t}"
  let objects : Except String Unit := do
    retainObjectValues src bytes (← initialObjectsAt src s) (← initialObjectsAt bytes t)
  IO.println s!"retained relocations {stamp (retainRuntimeRelocations src bytes)}, initial objects {stamp objects}, version needs {stamp (PathVersionNeeds.check src s bytes t)}"
  IO.println s!"construction check {stamp (check src s raw true bytes)}, typed and cache check {stamp (Moved.Requested.validation bytes)}"
  let direct := prepareFlagFile a opts ⟨name⟩ src bytes
  let ready := preparePathOrNeeded a opts ⟨name⟩ src bytes
  IO.println s!"prepareFlagFile {stamp direct}, preparePathOrNeeded {stamp ready}"
  let write ← IO.ofExcept ready
  write
  unless (← IO.FS.readBinFile dest) == bytes do throw (IO.userError "prepared action emitted different bytes")
