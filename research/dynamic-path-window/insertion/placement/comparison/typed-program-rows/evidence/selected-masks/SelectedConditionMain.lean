import TypedGapInsertion
import ProgramTableMeaning
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion
private def inspect (source target : Buffer) (path : Text) : Except String String := do
  let before ← DirectBoundary.readBoundary source
  let image := before.image
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "RX selection"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "RW selection"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "RELRO selection"
  let [(_,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "DYNAMIC selection"
  let edited ← preparePath before (some (.runpath,path))
  let poolSize := edited.val.pool.bytes.size
  let dynSize := (edited.val.dynamicPlans.length+1)*16
  let backing := backingFor true source image rw relro wi li dynSize
  let typed ← GapProgramAction.rows rx rw relro ri wi li di poolSize dynSize backing image.programs
  let writes ← rowDemands source.size image.order (program .elf64) image.header.phoff.val
    (typed.map (programValuesEquiv .elf64).symm)
  let initialTable :=  eagerBuffer writes (fun i => source.byte i.val)
  let mut mismatches : List Nat := []
  for (p,i) in typed.zipIdx do
    for j in List.range 56 do
      if j < 4 || (p.kind.val == 2 && 16 ≤ j && j < 24) then
        let coordinate :=  image.header.phoff.val+i*56+j
        if target.byte coordinate != initialTable.byte coordinate then mismatches := mismatches ++ [coordinate]
  let actual ← readPrograms target image.order image.header
  let expected := (typed.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val)
  let selected := (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val)
  return s!"backing={backing};poolSize={poolSize};dynSize={dynSize};maskMismatches={repr mismatches};expected={repr expected};selected={repr selected};sameSelection={expected == selected}"
def main (args : List String) : IO Unit := do
  let [input,output,text] := args | throw (IO.userError "SOURCE TARGET TEXT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let target := Buffer.ofByteArray (← IO.FS.readBinFile output)
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect source target ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error error => IO.println s!"error:{error}"
  else throw (IO.userError "NUL")
