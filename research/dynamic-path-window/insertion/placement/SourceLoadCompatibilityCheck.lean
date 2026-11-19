import SourceDynamicExtents
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument NameOnly.RuntimeCore
open ElfDenotation.GapInsertion
private def admitted (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : Program) (ri wi li di sym got ss ps : Nat) : Bool :=
  @decide (PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) (by
    rw [placementConditions_iff]
    infer_instance)
private def probe (src : Buffer) (path : Text) : Except String String := do
  let before ← DirectBoundary.readBoundary src
  let image := before.image
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "RX selection"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "RW selection"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "RELRO selection"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src before
  let ps ← PathWindowEdit.poolSectionSite src before
  let fields := sourceFields true src before .runpath path rx rw relro ri wi li di sym got ss ps
  let size := requestedDynamicSize before .runpath path
  let backing := sourceBacking true src before .runpath path rw relro wi li
  let poolSize := requestedPoolSize before .runpath path
  let compatible (memory : Bool) := image.programs.zipIdx.all fun item =>
    decide (ProgramColumnsCompatible src image.order (image.header.phoff.val+item.2*56)
      fields (loadColumns memory (item.1.kind.val == 1))
      (GapLoadDesired.loadDesired rw rx wi ri backing poolSize item))
  let dynamic := decide (ProgramColumnsCompatible src image.order (image.header.phoff.val+di*56)
    fields (loadColumns true true) (dynamicDesired dyn rw backing size))
  let poolEnd := decide (rx.address.val+rx.fileSize.val+poolSize ≤ 2^64)
  let placement := admitted src before .runpath path rx rw relro dyn ri wi li di sym got ss ps
  let header := keepsBytes src image.order fields 0 64
  let all := placement && header && compatible true && dynamic && poolEnd
  let reader : Except String (Nat × Nat × Nat) := do
    let target ← constructReusing src before .runpath path
    let (order,h) ← runtimeHeader target
    let programs ← readPrograms target order h
    let [selected] := programs.filter (fun p => p.kind.val == 2) | throw "target DYNAMIC selection"
    let dynamicExtent ← mapExtent target programs selected.address.val selected.fileSize.val
    let rows ← readDynamic target order programs
    let poolExtent ← mapExtent target programs (rx.address.val+rx.fileSize.val) poolSize
    return (rows.length,dynamicExtent.offset,poolExtent.offset)
  return s!"all={all};placement={placement};header={header};mapping={compatible false};memory={compatible true};dynamic={dynamic};poolEnd={poolEnd};D={size};backing={backing};reader={reprStr reader}"

def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "INPUT TEXT")
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match probe src ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error e => throw (IO.userError e)
  else throw (IO.userError "NUL")
