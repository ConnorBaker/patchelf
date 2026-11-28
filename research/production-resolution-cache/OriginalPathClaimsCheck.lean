import CachedPath
import OccurrenceErase
import ElfTheory.FirstPath

open Editor Editor.Header ElfTheory Editor.ResolutionNote

private def env (key : String) : IO String := do
  let some s ← IO.getEnv key | throw (IO.userError key)
  return s

private def require (ok : Bool) (s : String) : IO Unit := unless ok do throw (IO.userError s)

#eval show IO Unit from do
  let f ← env "ELF_CLAIMS_INPUT"
  let original ← IO.FS.readBinFile (← env "ELF_CLAIMS_BASE")
  let b ← IO.FS.readBinFile f
  let name := (← env "ELF_CLAIMS_NAME").toUTF8
  let kind ← env "ELF_CLAIMS_KIND"
  if kind == "same-occurrences" then
    require (OccurrenceErase.remaining original == some (ResolutionNote.state b)) "rebound residual"
    return
  if kind == "alternative" then
    require (CachedPath.reads original b name false).isSome "alternate failed original-to-final observations"
    return
  let plan := fun x => erasure (CachedReplacement.storage x) x
  let .ok (writes,held) := plan b | throw (IO.userError "no erasure plan")
  require ((plan original).toOption == some (writes,held)) "different erase schedule or different held bytes"
  let .ok (mid,_) := eraseWith (CachedReplacement.storage b) b | throw (IO.userError "no realized erasure")
  let some o := Removal.original? b | throw (IO.userError "missing original roots")
  let area : Area := ⟨(← env "ELF_CLAIMS_POS").toNat!,1⟩
  let footprint := writes.map fun (p,x) => (⟨p,x.size⟩ : Area)
  let some both := Removal.subscribers? b o.root o.rows (area :: footprint) | throw (IO.userError "no union")
  let covers (xs : List Area) := xs.any (·.overlaps area)
  require (!covers held && covers both == (kind == "conflict" || kind == "neighbor")) "original object election"
  require (mid == emit b writes && area.bytes mid == area.bytes b) "erasure altered watched byte"
  let out := FirstPath.set? mid name
  let accepted := kind != "conflict" && kind != "redirect"
  require ((FirstPath.set? b name) == (if accepted then out else none)) "ordinary cached source"
  if kind != "redirect" then require (CachedReplacement.removePaths? b).isSome "ordinary REMOVE"
  require (out.isSome == (kind != "conflict")) "conditional path election"
  let fit := (Addition.direct? mid name false).isSome
  require (fit == (kind != "growth" && kind != "conflict")) "different fitting route"
  IO.FS.writeBinFile (f ++ ".mid") mid
  IO.println s!"{kind}: {writes.length} erase writes, {held.length} erase-held areas, original union watches={covers both}, fitting={fit}, full setter={out.isSome}"
  if let some r := out then
    require ((OccurrenceErase.remaining b == some (ResolutionNote.state r)) == (kind != "redirect")) "occurrence residual"
    require ((CachedPath.reads b r name false).isSome == (kind != "redirect")) "full original-to-final observations"
    IO.FS.writeBinFile (f ++ ".expected") r
