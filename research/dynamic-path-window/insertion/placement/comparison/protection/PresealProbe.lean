import PresealOwner
import CheckedGapInsertion
import GapExpectedPrograms
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument NameOnly.RuntimeCore
open ElfDenotation.GapInsertion
private def admitted (source : Buffer) (before : DirectBoundary.Boundary source) (path : Text)
    (rx rw relro dyn : Program) (ri wi li di sym got ss ps : Nat) : Bool :=
  @decide (PlacementConditions true source before .runpath path rx rw relro dyn ri wi li di sym got ss ps)
    (by rw [placementConditions_iff]; infer_instance)
private def probe (src : Buffer) (path : Text) : Except String String := do
  let before ← DirectBoundary.readBoundary src
  let image := before.image
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5) | throw "RX"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) | throw "RW"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552) | throw "RELRO"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) | throw "DYNAMIC"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src before
  let ps ← PathWindowEdit.poolSectionSite src before
  let fields := sourceFields true src before .runpath path rx rw relro ri wi li di sym got ss ps
  let rwFlags := decide (ProgramColumnsCompatible src image.order (image.header.phoff.val+wi*56)
    fields (fun column => column != 1) rw)
  let dynFlags := decide (ProgramColumnsCompatible src image.order (image.header.phoff.val+di*56)
    fields (fun column => column != 1) dyn)
  let loadCompatible := image.programs.zipIdx.all fun item => decide
    (ProgramColumnsCompatible src image.order (image.header.phoff.val+item.2*56) fields
      (loadColumns true (item.1.kind.val == 1))
      (GapLoadDesired.loadDesired rw rx wi ri (sourceBacking true src before .runpath path rw relro wi li)
        (requestedPoolSize before .runpath path) item))
  let headerKept := keepsBytes src image.order fields 0 64
  let watch ← InsertionContext.watch src before
  let sourceContext := match InsertionContext.observe src before watch with | .ok _ => "ok" | .error e => e
  let dst ← constructWithReuse true src before .runpath path
  let (order,header) ← runtimeHeader dst
  let programs ← readPrograms dst order header
  let [freshDyn] := programs.filter (fun p => p.kind.val == 2) | throw "fresh DYNAMIC"
  let [owner] := programs.filter (fun p => p.kind.val == 1 && p.address.val ≤ freshDyn.address.val &&
    freshDyn.address.val+freshDyn.fileSize.val ≤ p.address.val+p.fileSize.val) | throw "owner"
  let after ← DirectBoundary.readBoundary dst
  let targetContext := match InsertionContext.observe dst after watch with | .ok _ => "ok" | .error e => e
  let e := sourceBacking true src before .runpath path rw relro wi li
  let width := requestedDynamicSize before .runpath path
  let compatible := fun (i : Nat) => ProgramColumnsCompatible src image.order (image.header.phoff.val+i*56) fields
  let dynColumns := decide (compatible di (loadColumns true true) (dynamicDesired dyn rw e width))
  let wanted := {relro with
    address := GapExpectedPrograms.word (relro.address.val-e)
    memorySize := GapExpectedPrograms.word (relro.memorySize.val+e)}
  let relroColumns := decide (compatible li (fun col => !(col == 3 || col == 6)) wanted)
  let useful := admitted src before path rx rw relro dyn ri wi li di sym got ss ps &&
    (InsertionContext.observe src before watch).isOk && headerKept && loadCompatible &&
    dynColumns && rwFlags && dynFlags && relroColumns && e ≤ rw.address.val%4096
  return s!"allSourcePremises={useful};placement={admitted src before path rx rw relro dyn ri wi li di sym got ss ps};loadCompatible={loadCompatible};headerKept={headerKept};rwFlagCompatible={rwFlags};dynFlagCompatible={dynFlags};oldDynFlags={dyn.flags.val};newDynFlags={freshDyn.flags.val};ownerFlags={owner.flags.val};sourceContext={sourceContext};targetContext={targetContext}"
def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "INPUT TEXT")
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match probe src ⟨bytes,h⟩ with | .ok result => IO.println result | .error e => throw (IO.userError e)
  else throw (IO.userError "NUL")
