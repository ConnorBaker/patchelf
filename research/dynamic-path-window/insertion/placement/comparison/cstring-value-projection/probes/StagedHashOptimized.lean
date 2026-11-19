import TypedGapInsertion
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion UsefulConstruction TypedGapInsertion
private def stamp (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush
private def timed (label : String) (f : Unit → Except String α) : IO α := do
  stamp s!"BEGIN {label}"
  let t ← IO.monoMsNow
  match f () with
  | .error e =>
    stamp s!"END {label} ms={(← IO.monoMsNow)-t} error={e}"
    throw (IO.userError e)
  | .ok a =>
    stamp s!"END {label} ms={(← IO.monoMsNow)-t} ok"
    return a

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let t ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile input
  stamp s!"END readBinFile ms={(← IO.monoMsNow)-t} bytes={bytes.size}"
  let t ← IO.monoMsNow
  let source := Buffer.ofByteArray bytes
  stamp s!"END Buffer.ofByteArray ms={(← IO.monoMsNow)-t} size={source.size} first={source.byte 0}"
  let (order,h) ← timed "runtimeHeader" fun _ => runtimeHeader source
  let programs ← timed "readPrograms" fun _ => readPrograms source order h
  stamp s!"programs={programs.length} sections={h.shnum.val}"
  let dynamic ← timed "SharedDynamicFormat.decode" fun _ => SharedDynamicFormat.decode dynamicOwners source order programs
  stamp s!"dynamicRows={dynamic.rows.length} poolSize={dynamic.pool.size}"
  let retained ← timed "opaqueRanges" fun _ => RoleCore.opaqueRanges source programs dynamic.rows
  stamp s!"retained={retained.length}"
  let sections ← timed "decodeOwnedWith" fun _ => SharedSectionFormat.decodeOwnedWith sectionOwners source order h
    dynamic.pool.address dynamic.pool.offset dynamic.pool.size
  stamp s!"sectionRows={sections.rows.length}"
  let _ ← timed "checkLayout" fun _ => checkLayout programs sections dynamic.rows
  let selected ← timed "selectFamily.need" fun _ => OwnerCatalogue.selectFamily OwnerCatalogue.need source programs
    dynamic.rows sections.rows sections.names dynamic.pool.address dynamic.pool.offset dynamic.pool.size
  let versions ← timed "decodeBoth.need" fun _ => match selected with
    | none => .ok []
    | some s => SharedFormat.Versions.decodeBoth source order ⟨dynamic.pool.offset,dynamic.pool.size⟩ s.runtime
      ⟨dynamic.pool.offset,dynamic.pool.size⟩ s.sectionArea s.count
  stamp s!"versionNeeds={versions.length}"
  let image ← timed "SharedDocument.decode.full" fun _ => SharedDocument.decode source
  let _ ← timed "hash.poolStart" fun _ => SelectedHash.poolStart source image
  let table ← timed "hash.SelectedSymbols.select" fun _ => SelectedSymbols.select source image
  stamp s!"symbolCount={table.count} symbolOffset={table.offset}"
  let cells ← timed "hash.readCells" fun _ => SymbolObservation.readCells source order dynamic.pool.offset dynamic.pool.size table.offset table.count
  stamp s!"symbolCells={cells.length}"
  let _ ← timed "hash.readSysV" fun _ => SelectedHash.readSysV cells.length source image
  let _ ← timed "hash.readGNU" fun _ => SelectedHash.readGNU cells.length source image
  let hash ← timed "SelectedHash.capture" fun _ => SelectedHash.capture source image
  stamp s!"symbolCells={hash.cells.length}"
  let defs ← timed "SelectedVersionDefinitions.capture" fun _ => SelectedVersionDefinitions.capture source image
  stamp s!"definitions={defs.runtime.length}"
  let before ← timed "readBoundary.full" fun _ => DirectBoundary.readBoundary source
  let _ ← timed "qualifiedSites" fun _ => PathWindowEdit.qualifiedSites source before
  let _ ← timed "poolSectionSite" fun _ => PathWindowEdit.poolSectionSite source before
  let watch ← timed "watch" fun _ => InsertionContext.watch source before
  let _ ← timed "context.observe" fun _ => InsertionContext.observe source before watch
  let _ ← timed "GNU.observe" fun _ => GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image)
  stamp "DONE"
