import QualifyInsertion
import EditWithUndo
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion UsefulConstruction TypedGapInsertion
private def inspect (source : Buffer) (mode : RequestedEffects.PathMode) (path : Text) : Except String ((Buffer × Buffer) × String) := do
  let before ← DirectBoundary.readBoundary source
  let image := before.image
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "RX selection"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "RW selection"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "RELRO selection"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites source before
  let ps ← PathWindowEdit.poolSectionSite source before
  if placement : sourcePlacement? true source before mode path rx rw relro dyn ri wi li di sym got ss ps = true then
    let witness ← qualifyUseful placement
    have success := editWithUndo_useful placement witness.1 witness.2.down
    match actual : TypedGapInsertion.editWithUndo source mode path with
    | .error _ =>
      have impossible : False := by
        obtain ⟨result,ok⟩ := success
        rw [ok] at actual
        cases actual
      return impossible.elim
    | .ok result =>
      return (result.val,s!"literalUseful=certified;publicHistory=ok;watch={witness.1.address}/{witness.1.size};sameSize={result.val.1.size==source.size};exactUndo={result.val.2.toByteArray==source.toByteArray};bothEffects=certified")
  else throw "source placement"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "CASES_TSV")
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line != "" then
      let [label,input,modeName,text,output] := line.splitOn "\t" | throw (IO.userError "bad case")
      let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
      let mode := if modeName == "rpath" then RequestedEffects.PathMode.rpath else .runpath
      let bytes := text.toUTF8.data.toList
      if h : ∀ b ∈ bytes, b ≠ 0 then
        match inspect source mode ⟨bytes,h⟩ with
        | .ok (target,msg) =>
          IO.FS.writeBinFile output target.1.toByteArray
          IO.FS.writeBinFile (output++".undo") target.2.toByteArray
          IO.println s!"{label}\t{msg}"
        | .error error => IO.println s!"{label}\terror:{error}"
      else throw (IO.userError "NUL")
