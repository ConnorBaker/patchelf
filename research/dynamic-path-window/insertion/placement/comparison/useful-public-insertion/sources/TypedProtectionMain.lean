import TypedProtectionReadback
import GeometricSourceAdmission
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion UsefulConstruction
private def admitted (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : Program) (ri wi li di sym got ss ps : Nat) : Bool :=
  @decide (PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) (by
    rw [placementConditions_iff]
    infer_instance)
private def inspect (source : Buffer) (path : Text) : Except String String := do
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
  let placement := admitted source before .runpath path rx rw relro dyn ri wi li di sym got ss ps
  let geometry := TypedGapInsertion.GeometricSourceAdmission.geometry? true source before .runpath path
    rx rw relro ri wi li di sym got ss ps
  let fullGeometry := TypedGapInsertion.FullTableSourceGeometry.geometry? true source before .runpath path
    rx rw relro ri wi li di sym got ss ps
  let watch ← InsertionContext.watch source before
  let oldContext ← InsertionContext.observe source before watch
  let budget := decide (sourceBacking true source before .runpath path rw relro wi li ≤ rw.address.val % 4096)
  let accepted ← TypedGapInsertion.NamedSelectedAddress.sourceAccepts true source before .runpath path
  let target ← TypedGapInsertion.constructWithReuse true source before .runpath path
  let after ← DirectBoundary.readBoundary target
  let newContext ← InsertionContext.observe target after watch
  let (order,header) ← runtimeHeader target
  let programs ← readPrograms target order header
  let elected := (programs.filter fun p => p.kind.val == 2).map fun p => p.address.val
  let expected := rw.address.val-sourceBacking true source before .runpath path rw relro wi li
  return s!"placement={placement};sourceContext=true;residueBudget={budget};targetContext=true;contextSame={decide (newContext = oldContext)};geometry={geometry};fullGeometry={fullGeometry};poolNoWrap={decide (rx.address.val+rx.fileSize.val+requestedPoolSize before .runpath path ≤ 2^64)};sourceAccepts={accepted};headerTableLocationSame={header.phoff == before.image.header.phoff && header.phnum == before.image.header.phnum};elected={elected};expected={expected}"
def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "SOURCE TEXT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect source ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error error => IO.println s!"error:{error}"
  else throw (IO.userError "NUL")
