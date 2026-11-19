import NamedSelectedAddress
open ElfDenotation Growth Growth.FormatSpec NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization
open ScalarDescriptionProbe UsefulConstruction
private def inspect (source : Buffer) (path : LocalRoles.RoleCore.Text) : Except String String := do
  let before ← DirectBoundary.readBoundary source
  let writes ← TypedGapInsertion.scheduleWithReuse true source before .runpath path
  let initial := applyAssignments writes.pht (fun i => source.byte i.val)
  let fits := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  return s!"source-ok;pht={writes.pht.length};suffix={writes.suffix.length};header={TypedGapInsertion.headerMask? before (writes.pht++writes.suffix)};columns={SelectedSuffix.compatible? before.image.order before.image.header initial writes.suffix fits};accepts={TypedGapInsertion.NamedSelectedAddress.accepts before writes}"
def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "SOURCE TEXT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect source ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error error => IO.println s!"error:{error}"
  else throw (IO.userError "NUL")
