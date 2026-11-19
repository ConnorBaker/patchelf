import DirectBoundary
import RetainedGNUQueries
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore

local instance : DecidableEq ByteOrder := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance
local instance : DecidableEq SectionVersions.Section := by
  intro a b
  exact decidable_of_iff ((Schema.interpret .little (sectionTable .elf64)).symm a =
    (Schema.interpret .little (sectionTable .elf64)).symm b) (Equiv.apply_eq_iff_eq _)
deriving instance DecidableEq for ElfDenotation.SelectedHash.Observation

def main (args : List String) : IO Unit := do
  let [oldFile,newFile] := args | throw (IO.userError "SOURCE TARGET")
  let old := Buffer.ofByteArray (← IO.FS.readBinFile oldFile)
  let fresh := Buffer.ofByteArray (← IO.FS.readBinFile newFile)
  let before ← IO.ofExcept (DirectBoundary.readBoundary old)
  let after ← IO.ofExcept (DirectBoundary.readBoundary fresh)
  IO.println s!"actualBoundary=ok;symbols={before.symbolCells.length};needRecords={before.image.versions.length};defRecords={before.definitions.length}"
  let cells := decide (before.symbolCells=after.symbolCells)
  let changedNames := ((before.symbolCells.zip after.symbolCells).filter
    (fun pair => decide (pair.1.semanticName ≠ pair.2.semanticName))).length
  IO.println s!"changedSelectedSymbolNames={changedNames}"
  let needs := decide (before.image.versions=after.image.versions)
  let defs := decide (before.definitions=after.definitions)
  let sv := decide (before.hash.sysv=after.hash.sysv)
  let gn := decide (before.hash.gnu=after.hash.gnu)
  let allQueries : Bool := if same : before.hash = after.hash then
      if rows : before.image.sections.rows = after.image.sections.rows then
        if names : before.image.sections.names = after.image.sections.names then
          have _agreement := GNURoleQuery.retained_queries same
            (GNURoleQuery.roles_of_sections before.image after.image rows names)
          true
        else false
      else false
    else false
  IO.println s!"sufficientAllGNUQueryEqualityCertificate={allQueries}"
  let roles := decide (before.hash.symbols.map (GNURoleQuery.meaning (GNURoleQuery.roles before.image) before.hash.order) =
    after.hash.symbols.map (GNURoleQuery.meaning (GNURoleQuery.roles after.image) after.hash.order))
  let profile := GNURoleQuery.comparison before.hash before.hash (GNURoleQuery.roles before.image) (GNURoleQuery.roles before.image)
  IO.println s!"sourceGNUCertification={match profile with | .ok _ => "ok" | .error e => e}"
  IO.println s!"symbolCells={cells};versionNeeds={needs};versionDefinitions={defs};sysv={sv};gnu={gn};GNURoleMeanings={roles}"
  let mut fullCount := 0
  let mut prefixCount := 0
  for cell in before.symbolCells do
    let i := cell.nameIndex.toNat
    let support := ((cstringAt 2016 1703 i).run old).support
    let nextSupport := ((cstringAt 2016 1703 i).run fresh).support
    let changed := support.filter (fun j => old.byte j != fresh.byte j)
    let prefixChanged := (List.range (cell.text.val.length+1)).filter
      (fun j => old.byte (2016+i+j) != fresh.byte (2016+i+j))
    fullCount := fullCount+changed.length
    prefixCount := prefixCount+prefixChanged.length
    if support != nextSupport then throw (IO.userError "trace support changed")
  IO.println s!"wholeSuffixTraceChangedByteOccurrences={fullCount};firstNULFootprintChangedByteOccurrences={prefixCount};fullSuffixSupportsEqual=true"
  for i in [0,56,57,1659,1661,1691,1702,1703] do
    let a := readText old 2016 1703 i
    let b := readText fresh 2016 1703 i
    IO.println s!"index={i};source={a.toOption.map (fun x => x.val.map UInt8.toNat)};target={b.toOption.map (fun x => x.val.map UInt8.toNat)};same={decide (a=b)}"
  if !(cells && needs && defs && sv && gn && roles) then throw (IO.userError "retained observation changed")
