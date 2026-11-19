import ShrinkContextAdmission
import TypedGapInsertion
open ElfDenotation Growth LocalRoles RoleCore NameOnly.RuntimeCore

private def current (source : Buffer) (before : DirectBoundary.Boundary source) (watch : InsertionContext.Watch)
    (middle : Buffer) (request : Option (RequestedEffects.PathMode × Text)) : Except String String := do
  let mid ← (DirectBoundary.readBoundary middle).mapError ("source boundary: " ++ ·)
  if let some r := request then
    let _ ← CheckedGapInsertion.certify before mid (some r) watch
  let old ← InsertionContext.observe middle mid watch
  let [(_,idx)] := mid.image.programs.zipIdx.filter (fun e => e.1.kind.val == 2) | throw "source PT_DYNAMIC"
  let admission := SameRootShrink.admitShrinkContext middle mid idx watch
  let result (compact : Bool) := do
    let target ← if compact then SameRootShrink.construct middle mid else PathWindowEdit.removeFirst middle mid false
    let after ← DirectBoundary.readBoundary target
    let value ← InsertionContext.observe target after watch
    let _ ← CheckedGapInsertion.certify mid after none watch
    return s!"ok;oldWidth={mid.image.layout.program.fileSize.val};width={after.image.layout.program.fileSize.val};watch={value == old};restored={CheckedGapInsertion.entries after.image == CheckedGapInsertion.entries before.image}"
  let showResult := fun (r : Except String String) => match r with | .ok x => x | .error msg => msg
  return s!"profile={match admission with | .ok _ => "ok" | .error e => e};fixed={showResult (result false)};compact={showResult (result true)}"

def main (args : List String) : IO Unit := do
  let casesFile :: paths := args | throw (IO.userError "CASES_TSV [ORIGINAL MIDDLES...]")
  for l in (← IO.FS.readFile casesFile).splitOn "\n" do
    if l != "" then
      let [label,path,modeName,text] := l.splitOn "\t" | throw (IO.userError "case")
      let source := Buffer.ofByteArray (← IO.FS.readBinFile path)
      let m := if modeName == "rpath" then RequestedEffects.PathMode.rpath else .runpath
      let bytes := text.toUTF8.data.toList
      if h : ∀ b ∈ bytes, b ≠ 0 then
        let req : RequestedEffects.PathMode × Text := (m,⟨bytes,h⟩)
        let result := do
          let before ← DirectBoundary.readBoundary source
          let watch ← InsertionContext.watch source before
          let middle ← TypedGapInsertion.constructWithReuse true source before req.1 req.2
          current source before watch middle (some req)
        IO.println s!"{label}\t{match result with | .ok x => x | .error e => e}"
  if let orig :: mids := paths then
    let source := Buffer.ofByteArray (← IO.FS.readBinFile orig)
    for path in mids do
      let middle := Buffer.ofByteArray (← IO.FS.readBinFile path)
      let result := do
        let before ← DirectBoundary.readBoundary source
        let watch ← InsertionContext.watch source before
        current source before watch middle none
      IO.println s!"{path}\t{match result with | .ok x => x | .error e => e}"
